import OMAStatements.S_mo_485404
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Reduction mo-485404.R1 of Explicit global bounds for the Bessel functions $J_n(z)$
-- Credit: @yuka30240
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_485404_R1

open OMA.S_mo_485404

private noncomputable def term (m k : ℕ) (z : ℂ) : ℂ :=
  (-1:ℂ)^k * (z/2)^(2*k+m) / ((k.factorial:ℂ)*(k+m).factorial)
private noncomputable def maj (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R^(2*k+m) / k.factorial

private theorem summMaj (m : ℕ) (R : ℝ) : Summable (maj m R) := by
  unfold maj
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R^2)).mul_right (R^m)

private theorem termBound (m k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖term m k z‖ ≤ maj m R k := by
  have hd : 1 ≤ ((k+m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+m)
  have hR : ‖z‖/2 ≤ R := by linarith [norm_nonneg z]
  have hR₀ : 0 ≤ R := (norm_nonneg z).trans hz
  simp only [term, maj, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_ofNat, Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
    (le_mul_of_one_le_right (by positivity) hd)

private theorem summTerm (m : ℕ) (z : ℂ) : Summable (fun k => term m k z) :=
  Summable.of_norm_bounded (summMaj m ‖z‖) (fun k => termBound m k le_rfl)

private theorem rawDeriv (m k : ℕ) (z : ℂ) : HasDerivAt (term m k)
    ((-1:ℂ)^k * ((2*k+m : ℕ):ℂ) * (z/2)^(2*k+m-1) * (1/2) /
      ((k.factorial:ℂ)*(k+m).factorial)) z := by
  have h := (((((hasDerivAt_id z).div_const (2:ℂ)).pow (2*k+m)).const_mul ((-1:ℂ)^k)).div_const
    ((k.factorial:ℂ)*(k+m).factorial))
  convert h using 1 <;> try rfl
  simp only [id_eq]; ring

private theorem dTermZero (k : ℕ) (z : ℂ) : HasDerivAt (term 0 (k+1)) (-term 1 k z) z := by
  convert rawDeriv 0 (k+1) z using 1
  simp only [term, Nat.add_zero]
  rw [show 2*(k+1)-1=2*k+1 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]; ring

private theorem dTermStart (m : ℕ) (z : ℂ) : HasDerivAt (term (m+1) 0)
    ((1/2:ℂ)*term m 0 z) z := by
  convert rawDeriv (m+1) 0 z using 1
  simp [term, Nat.factorial_succ]; field_simp

private theorem dTermNext (m k : ℕ) (z : ℂ) : HasDerivAt (term (m+1) (k+1))
    ((1/2:ℂ)*(term m (k+1) z - term (m+2) k z)) z := by
  convert rawDeriv (m+1) (k+1) z using 1
  simp only [term]
  rw [show 2*(k+1)+(m+1)-1=2*k+m+2 by omega,
    show 2*(k+1)+m=2*k+m+2 by omega, show 2*k+(m+2)=2*k+m+2 by omega,
    show k+1+m=k+m+1 by omega, show k+1+(m+1)=k+m+2 by omega,
    show k+(m+2)=k+m+2 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]; ring

private theorem splitTerm (m : ℕ) : besselJNat m = fun z =>
    term m 0 z + ∑' k, term m (k+1) z :=
  funext fun z => (summTerm m z).tsum_eq_zero_add

private theorem deriveTail (m : ℕ) (z : ℂ) (D : ℕ → ℂ → ℂ)
    (hd : ∀ k y, HasDerivAt (term m (k+1)) (D k y) y)
    (u : ℕ → ℝ) (hu : Summable u) (hb : ∀ k y, ‖y‖ ≤ ‖z‖+1 → ‖D k y‖ ≤ u k) :
    HasDerivAt (fun y => ∑' k, term m (k+1) y) (∑' k, D k z) z := by
  have hz : z ∈ Metric.ball (0:ℂ) (‖z‖+1) := by simp
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := z) hu Metric.isOpen_ball
    (convex_ball (0:ℂ) (‖z‖+1)).isPreconnected (fun k y _ => hd k y) _ hz
    ((summable_nat_add_iff 1).2 (summTerm m z)) hz
  intro k y hy
  exact hb k y (le_of_lt (by simpa [Metric.mem_ball] using hy))

private theorem derivZero (z : ℂ) : HasDerivAt (besselJNat 0) (-besselJNat 1 z) z := by
  have ht := deriveTail 0 z (fun k y => -term 1 k y) dTermZero
    (maj 1 (‖z‖+1)) (summMaj _ _) (fun k y hy => by simpa using termBound 1 k hy)
  have hs : HasDerivAt (term 0 0) 0 z := by
    unfold term; simpa using hasDerivAt_const z (1:ℂ)
  rw [splitTerm]
  apply (hs.add ht).congr_deriv
  simp [besselJNat, term, tsum_neg]

private theorem derivNext (m : ℕ) (z : ℂ) : HasDerivAt (besselJNat (m+1))
    ((1/2:ℂ) * (besselJNat m z - besselJNat (m+2) z)) z := by
  let R := ‖z‖+1
  have u := ((summable_nat_add_iff 1).2 (summMaj m R)).add (summMaj (m+2) R)
  have ht := deriveTail (m+1) z (fun k y => (1/2:ℂ)*(term m (k+1) y - term (m+2) k y))
    (dTermNext m) _ u (fun k y hy => by
      rw [norm_mul]; norm_num
      have h₁ := termBound m (k+1) hy
      have h₂ := termBound (m+2) k hy
      change _ ≤ maj m R (k+1) + maj (m+2) R k
      dsimp [R]
      linarith [norm_sub_le (term m (k+1) y) (term (m+2) k y), norm_nonneg (term m (k+1) y),
        norm_nonneg (term (m+2) k y)])
  rw [splitTerm (m+1)]
  apply ((dTermStart m z).add ht).congr_deriv
  rw [tsum_mul_left, ((summable_nat_add_iff 1).2 (summTerm m z)).tsum_sub (summTerm (m+2) z)]
  rw [congrFun (splitTerm m) z]
  change (1 / 2 : ℂ) * term m 0 z + (1 / 2) * (_ - besselJNat (m+2) z) = _
  ring

private theorem witnessValue : (83/144 : ℝ) ≤ ‖besselJNat 1 2‖ := by
  let a (k : ℕ) : ℝ := 1 / ((k.factorial:ℝ)*(k+1).factorial)
  have ha : Antitone a := by
    intro i j hij
    dsimp [a]; gcongr
  have hs : Summable a := by
    apply Summable.of_norm_bounded (Real.summable_pow_div_factorial 1)
    intro k
    simp only [a, one_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ((k.factorial:ℝ)*(k+1).factorial))]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+1))
  have h := ha.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 2
  have hl : (83/144:ℝ) ≤ ∑' k, (-1:ℝ)^k*a k := by
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, a, Nat.factorial]
  have eq : besselJNat 1 2 = (((∑' k, (-1:ℝ)^k*a k):ℝ):ℂ) := by
    rw [Complex.ofReal_tsum]; unfold besselJNat; congr 1; funext k; simp [a, div_eq_mul_inv]
  rw [eq, Complex.norm_real, Real.norm_eq_abs]
  exact hl.trans (le_abs_self _)


private theorem step (f g : ℂ → ℂ) (d : ℕ) (z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    iteratedDeriv d (fun w => (1/2:ℂ) * (f w - g w)) z =
      (1/2:ℂ) * (iteratedDeriv d f z - iteratedDeriv d g z) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
    (hf.contDiff.contDiffAt) (hg.contDiff.contDiffAt)]

/-- The first-derivative envelope at positive orders. -/
private def BaseH1 : Prop := ∀ n : ℕ, ∀ z : ℂ, z ≠ 0 →
  ‖deriv (besselJNat (n+1)) z‖ ≤ envelope z

/-- The one second derivative not obtained from two positive first-derivative orders. -/
private def BaseH2 : Prop := ∀ z : ℂ, z ≠ 0 → ‖iteratedDeriv 2 (besselJNat 1) z‖ ≤ envelope z


private theorem fromSeeds : BaseH1 → BaseH2 → type_of% @OMA.S_mo_485404.main := by
  intro first second
  have rzero := derivZero
  have rsucc := derivNext
  have lower := witnessValue
  have diff (n : ℕ) : Differentiable ℂ (besselJNat n) := by
    cases n with
    | zero => exact fun z => (rzero z).differentiableAt
    | succ n => exact fun z => (rsucc n z).differentiableAt
  have rz : deriv (besselJNat 0) = fun z => -besselJNat 1 z := funext fun z => (rzero z).deriv
  have rs (n : ℕ) : deriv (besselJNat (n+1)) = fun z =>
      (1/2:ℂ) * (besselJNat n z - besselJNat (n+2) z) := funext fun z => (rsucc n z).deriv
  have avg {a b : ℂ} {e : ℝ} (ha : ‖a‖ ≤ e) (hb : ‖b‖ ≤ e) :
      ‖(1/2:ℂ)*(a-b)‖ ≤ e := by
    rw [norm_mul]; norm_num
    linarith [norm_sub_le a b]
  have zero_step (d : ℕ) (z : ℂ) : ‖iteratedDeriv (d+1) (besselJNat 0) z‖ =
      ‖iteratedDeriv d (besselJNat 1) z‖ := by simp [iteratedDeriv_succ', rz]
  have next_step (n d : ℕ) (z : ℂ) (h₁ : ‖iteratedDeriv d (besselJNat n) z‖ ≤ envelope z)
      (h₂ : ‖iteratedDeriv d (besselJNat (n+2)) z‖ ≤ envelope z) :
      ‖iteratedDeriv (d+1) (besselJNat (n+1)) z‖ ≤ envelope z := by
    rw [iteratedDeriv_succ', rs, step _ _ _ _ (diff _) (diff _)]
    exact avg h₁ h₂
  have first' (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
      ‖iteratedDeriv 1 (besselJNat (n+1)) z‖ ≤ envelope z := by simpa using first n z hz
  have higher (d n : ℕ) (z : ℂ) (hz : z ≠ 0) :
      ‖iteratedDeriv (d+2) (besselJNat n) z‖ ≤ envelope z := by
    induction d generalizing n with
    | zero =>
      cases n with
      | zero => rw [show 0+2=1+1 by rfl, zero_step]; exact first' 0 z hz
      | succ n =>
        cases n with
        | zero => exact second z hz
        | succ n => exact next_step (n+1) 1 z (first' n z hz) (first' (n+2) z hz)
    | succ d ih =>
      cases n with
      | zero => rw [show d+1+2=d+2+1 by omega, zero_step]; exact ih 1
      | succ n => exact next_step n (d+2) z (ih n) (ih (n+2))
  have parity (n : ℤ) (d : ℕ) (z : ℂ) :
      ‖iteratedDeriv d (besselJ n) z‖ = ‖iteratedDeriv d (besselJNat n.natAbs) z‖ := by
    unfold besselJ; rw [iteratedDeriv_const_mul_field, norm_mul]; split <;> simp
  constructor
  · intro n d hd hn z hz
    rw [parity]
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero =>
        have : n.natAbs ≠ 0 := by simpa using hn.resolve_right (by simp)
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [hm]; exact first' m z hz
      | succ d => exact higher d n.natAbs z hz
  · refine ⟨2, by norm_num, ?_⟩
    rw [parity]; simp only [Int.natAbs_zero, iteratedDeriv_one, rz, norm_neg]
    refine lt_of_lt_of_le ?_ lower
    simp only [envelope, Complex.norm_ofNat, Complex.im_ofNat, Real.cosh_zero, mul_one]
    apply (Real.sqrt_lt' (by norm_num)).2
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Real.pi_gt_d2]


open Set Filter Topology Complex
open scoped ComplexConjugate

private def Exterior (z : ℂ) : Prop := 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ ‖z‖
private def Edge (z : ℂ) : Prop := z.re = 0 ∨ z.im = 0 ∨ ‖z‖ = 1

private theorem maxTrunc {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ)
    (hb : ∀ z, Exterior z → Edge z ∨ ‖z‖ = R → ‖f z‖ ≤ 1)
    (z : ℂ) (hz : Exterior z) (hR : ‖z‖ ≤ R) : ‖f z‖ ≤ 1 := by
  let D : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  let U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ 1 < ‖z‖ ∧ ‖z‖ < R}
  have hD : IsClosed D := (isClosed_le continuous_const continuous_re).inter <|
    (isClosed_le continuous_const continuous_im).inter <|
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter <|
    (isOpen_lt continuous_const continuous_im).inter <|
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have incl : U ⊆ D := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := D)
    (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R) |>.subset (fun w hw => by
      simpa [Metric.mem_closedBall] using hw.2.2.2)) hf.diffContOnCl _ (subset_closure ⟨hz.1,hz.2.1,hz.2.2,hR⟩)
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hD.closure_eq ▸ frontier_subset_closure hw
  apply hb w ⟨h₁,h₂,h₃⟩
  by_contra! h
  apply hw.2
  apply interior_maximal incl hU
  exact ⟨lt_of_le_of_ne h₁ (Ne.symm (fun a => h.1 (Or.inl a))),
    lt_of_le_of_ne h₂ (Ne.symm (fun a => h.1 (Or.inr (Or.inl a)))),
    lt_of_le_of_ne h₃ (Ne.symm (fun a => h.1 (Or.inr (Or.inr a)))),lt_of_le_of_ne h₄ h.2⟩

/-- Polynomial-growth maximum principle on the exterior quadrant. -/
private theorem quadrantMax {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z, Exterior z → Edge z → ‖f z‖ ≤ 1)
    (hp : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z, Exterior z → ‖f z‖ ≤ C*‖z‖^n)
    (z : ℂ) (hz : Exterior z) : ‖f z‖ ≤ 1 := by
  obtain ⟨C,n,hC,hn⟩ := hp
  let damp (e : ℝ) (w : ℂ) := Complex.exp (-((e:ℂ)*(1-Complex.I)*w))
  have hd (e : ℝ) : Differentiable ℂ (fun w => f w * damp e w) := hf.mul (by dsimp [damp]; fun_prop)
  have hnorm (e : ℝ) (w : ℂ) : ‖damp e w‖ = Real.exp (-e*(w.re+w.im)) := by
    dsimp [damp]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re,Complex.mul_im];ring
  have hall (e : ℝ) (he : 0 < e) : ‖f z‖ * Real.exp (-e*(z.re+z.im)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ => C*(x^n * Real.exp (-e*x))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) e he).const_mul C
    obtain ⟨r,hr⟩ := eventually_atTop.1 (ht.eventually_le_const zero_lt_one)
    let R := max r ‖z‖
    rw [← hnorm, ← norm_mul]
    apply maxTrunc (hd e) R _ z hz (le_max_right _ _)
    intro w hw hedge
    rw [norm_mul, hnorm]
    have hsum : ‖w‖ ≤ w.re + w.im := by
      simpa [abs_of_nonneg hw.1, abs_of_nonneg hw.2.1] using Complex.norm_le_abs_re_add_abs_im w
    rcases hedge with he' | he'
    · exact mul_le_one₀ (hb _ hw he') (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg w]))
    · calc
        _ ≤ (C*‖w‖^n)*Real.exp (-e*‖w‖) := mul_le_mul (hn _ hw)
          (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
        _ = C*(R^n*Real.exp (-e*R)) := by rw [he']; ring
        _ ≤ 1 := hr R (le_max_left _ _)
  have hlim : Continuous (fun e : ℝ => ‖f z‖ * Real.exp (-e*(z.re+z.im))) := by fun_prop
  have hh := le_of_tendsto (hlim.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0))
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall (fun e => hall e)))
  simpa using hh

private theorem normCosUpper (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos,norm_div, Complex.norm_ofNat,Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [Complex.norm_exp,Complex.mul_re,add_comm] using
    norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))

private theorem expImLower (z : ℂ) : Real.exp |z.im| ≤ 2*‖Complex.cos z‖+1 := by
  have hn : ‖Complex.exp (z*I) + Complex.exp (-z*I)‖ = 2*‖Complex.cos z‖ := by
    rw [Complex.cos,norm_div,Complex.norm_ofNat]; ring
  have h₃ := norm_sub_le (Complex.exp (z*I) + Complex.exp (-z*I)) (Complex.exp (z*I))
  have h₄ := norm_sub_le (Complex.exp (z*I) + Complex.exp (-z*I)) (Complex.exp (-z*I))
  rw [hn] at h₃ h₄
  simp [Complex.norm_exp,Complex.mul_re] at h₃ h₄
  rcases le_total 0 z.im with hz|hz
  · rw [abs_of_nonneg hz]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)]
  · rw [abs_of_nonpos hz]; linarith [Real.exp_le_one_iff.mpr hz]

private noncomputable def wave (m : ℕ) (z : ℂ) := Complex.exp ((m:ℂ)*z*I)
private theorem waveNorm (m : ℕ) (z : ℂ) : ‖wave m z‖ = Real.exp (-(m:ℝ)*z.im) := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
private theorem waveDouble (m : ℕ) (z : ℂ) : wave (2*m) z = (wave m z)^2 := by
  simp only [wave, Nat.cast_mul, Nat.cast_ofNat]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private noncomputable def W (b : ℂ → ℂ) (z : ℂ) := (Real.pi:ℂ)*z*(b z)^2-1
private noncomputable def amplified (b : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0,z => W b z * wave 2 z
  | k+1,z => 2*(amplified b k z)^2-wave (2*(2^(k+1))) z

private theorem amplifiedDiff {b : ℂ → ℂ} (hb : Differentiable ℂ b) (k : ℕ) :
    Differentiable ℂ (amplified b k) := by
  induction k with
  | zero => dsimp [amplified,W,wave]; fun_prop
  | succ k ih => dsimp [amplified,wave]; fun_prop

private theorem amplifiedCos {b : ℂ → ℂ} {z s : ℂ} (hs : W b z = Complex.cos s) (k : ℕ) :
    amplified b k z = Complex.cos ((2:ℂ)^k*s)*wave (2*(2^k)) z := by
  induction k with
  | zero => simp [amplified,hs]
  | succ k ih =>
    have ww : wave (2*2^(k+1)) z = (wave (2*2^k) z)^2 := by
      rw [show (2:ℕ)*2^(k+1)=2*(2*2^k) by ring]; exact waveDouble _ _
    rw [amplified,ih,ww,
      show (2:ℂ)^(k+1)*s=2*((2:ℂ)^k*s) by ring,Complex.cos_two_mul]
    ring

/-- Squaring the normalized seed removes the branch at the origin. This is the
Joukowski ellipse: W=cos(s), |Im(s)|≤2y, equivalently sqrt(pi*z/2)*b in K_y. -/
private def OnEllipse (b : ℂ → ℂ) (z : ℂ) := ∃ s : ℂ, W b z = Complex.cos s ∧ |s.im| ≤ 2*z.im

private theorem cosFoci (s : ℂ) : ‖Complex.cos s+1‖+‖Complex.cos s-1‖ = 2*Real.cosh s.im := by
  let a := Complex.exp (s*I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have c : Complex.cos s = (a+a⁻¹)/2 := by simp [Complex.cos,a,neg_mul,Complex.exp_neg]
  have h₁ : (a+a⁻¹)/2+1 = (a+1)^2/(2*a) := by field_simp;ring
  have h₂ : (a+a⁻¹)/2-1 = (a-1)^2/(2*a) := by field_simp;ring
  rw [c,h₁,h₂,norm_div,norm_div,norm_pow,norm_pow,←add_div,parallelogram_law_with_norm ℝ,norm_one,norm_mul,Complex.norm_ofNat]
  have aa : ‖a‖ = Real.exp (-s.im) := by simp [a,Complex.norm_exp,Complex.mul_re]
  rw [aa,Real.cosh_eq,Real.exp_neg];field_simp;ring

/-- The sum of distances to the foci after replacing the normalized value F by
2F²−1. This algebraic form has no square-root branch or zero semiaxis. -/
private def Focal (b : ℂ → ℂ) (z : ℂ) : Prop :=
  Real.pi*‖z‖*‖b z‖^2 + ‖(Real.pi:ℂ)*z*(b z)^2-2‖ ≤ 2*Real.cosh (2*z.im)

private theorem ellipseOfFocal {b : ℂ → ℂ} {z : ℂ} (hy : 0≤z.im) (h : Focal b z) : OnEllipse b z := by
  obtain ⟨s,hs⟩ := Complex.cos_surjective (W b z)
  have a : ‖W b z+1‖ = Real.pi*‖z‖*‖b z‖^2 := by rw [W,sub_add_cancel,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have e : W b z - 1 = (Real.pi:ℂ)*z*(b z)^2-2 := by unfold W;ring
  have f := cosFoci s
  rw [hs,a,e] at f
  refine ⟨s,hs.symm,?_⟩
  have hh : Real.cosh s.im ≤ Real.cosh (2*z.im) := by unfold Focal at h;linarith
  simpa [abs_of_nonneg (by linarith : 0≤2*z.im)] using Real.cosh_le_cosh.mp hh

private theorem amplifiedOnEdge {b : ℂ → ℂ} {z : ℂ} (h : OnEllipse b z) (k : ℕ) :
    ‖amplified b k z‖ ≤ 1 := by
  obtain ⟨s,hs,hsi⟩ := h
  rw [amplifiedCos hs,norm_mul,waveNorm]
  have him : (((2:ℂ)^k * s).im) = (2:ℝ)^k*s.im := by
    rw [show (2:ℂ)^k=(((2:ℝ)^k:ℝ):ℂ) by push_cast; rfl]; simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have hcos := normCosUpper ((2:ℂ)^k*s)
  rw [him,← Real.cosh_abs] at hcos
  have he : Real.cosh |(2:ℝ)^k*s.im| ≤ Real.exp |(2:ℝ)^k*s.im| := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (neg_le_self (abs_nonneg ((2:ℝ)^k*s.im)))]
  calc
    _ ≤ Real.exp |(2:ℝ)^k*s.im| * Real.exp (-(2*(2^k):ℕ)*z.im) := by gcongr; exact hcos.trans he
    _ ≤ 1 := by rw [←Real.exp_add,Real.exp_le_one_iff,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^k)]; push_cast; nlinarith [mul_nonneg (show 0≤(2:ℝ)^k by positivity) (sub_nonneg.mpr hsi)]

private theorem amplifiedGrowth {b : ℂ → ℂ}
    (rough : ∀ z, Exterior z → ‖b z‖ ≤ Real.exp z.im) (k : ℕ) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z, Exterior z → ‖amplified b k z‖ ≤ C*‖z‖^n := by
  induction k with
  | zero =>
    refine ⟨Real.pi+1,1,by positivity,?_⟩
    intro z hz
    have e : ‖wave 2 z‖ ≤ 1 := by rw [waveNorm,Real.exp_le_one_iff]; push_cast; linarith [hz.2.1]
    have be : ‖b z‖^2*‖wave 2 z‖ ≤ 1 := by
      calc _ ≤ (Real.exp z.im)^2*‖wave 2 z‖ := by gcongr; exact rough _ hz
           _ = 1 := by rw [waveNorm,←Real.exp_nat_mul,←Real.exp_add]; norm_num
    have aw : ‖W b z‖ ≤ Real.pi*‖z‖*‖b z‖^2 + 1 := by
      calc _ ≤ ‖(Real.pi:ℂ)*z*(b z)^2‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
           _ = _ := by rw [norm_mul,norm_mul,norm_pow,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    calc
      ‖amplified b 0 z‖ = ‖W b z‖*‖wave 2 z‖ := norm_mul _ _
      _ ≤ (Real.pi*‖z‖*‖b z‖^2+1)*‖wave 2 z‖ := by gcongr
      _ = Real.pi*‖z‖*(‖b z‖^2*‖wave 2 z‖)+‖wave 2 z‖ := by ring
      _ ≤ (Real.pi+1)*‖z‖^1 := by nlinarith [mul_nonneg (show 0≤Real.pi*‖z‖ by positivity) (sub_nonneg.mpr be),hz.2.2]
  | succ k ih =>
    obtain ⟨C,n,hC,hh⟩ := ih
    refine ⟨2*C^2+1,2*n,by positivity,?_⟩
    intro z hz
    have ew : ‖wave (2*2^(k+1)) z‖ ≤ 1 := by
      rw [waveNorm,Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hz.2.1
    calc
      _ ≤ 2*‖amplified b k z‖^2 + ‖wave (2*2^(k+1)) z‖ := by
        calc _ ≤ ‖(2:ℂ)*(amplified b k z)^2‖+‖wave (2*2^(k+1)) z‖ := norm_sub_le _ _
             _ = _ := by rw [norm_mul,norm_pow,Complex.norm_ofNat]
      _ ≤ 2*(C*‖z‖^n)^2+‖z‖^(2*n) := by
        gcongr; exact hh _ hz; exact ew.trans (one_le_pow₀ hz.2.2)
      _ = _ := by ring

private theorem quadrantEllipse {b : ℂ → ℂ} (hb : Differentiable ℂ b)
    (rough : ∀ z, Exterior z → ‖b z‖ ≤ Real.exp z.im)
    (boundary : ∀ z, Exterior z → Edge z → OnEllipse b z)
    (z : ℂ) (hz : Exterior z) : OnEllipse b z := by
  obtain ⟨s,h⟩ := Complex.cos_surjective (W b z)
  refine ⟨s,h.symm,?_⟩
  by_contra! bad
  have pos : 0 < |s.im|-2*z.im := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.log 3 / (|s.im|-2*z.im)) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ pos] at hk
  have ha := quadrantMax (amplifiedDiff hb k) (fun w hw he => amplifiedOnEdge (boundary w hw he) k)
    (amplifiedGrowth rough k) z hz
  rw [amplifiedCos h.symm,norm_mul,waveNorm] at ha
  let M := (2:ℝ)^k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have eq₁ : (-(↑(2*2^k:ℕ):ℝ)*z.im) = -(2*M*z.im) := by dsimp [M];push_cast;ring
  rw [eq₁, Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at ha
  have hr := expImLower ((2:ℂ)^k*s)
  have him : (((2:ℂ)^k*s).im) = M*s.im := by
    rw [show (2:ℂ)^k=(M:ℂ) by dsimp [M];push_cast;rfl];simp [Complex.mul_im]
  rw [him,abs_mul,abs_of_nonneg hM] at hr
  have e : 1 ≤ Real.exp (2*M*z.im) := Real.one_le_exp_iff.mpr (by nlinarith [hz.2.1,mul_nonneg hM hz.2.1])
  have hq : Real.exp (M*|s.im|) ≤ Real.exp (Real.log 3+2*M*z.im) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)];linarith
  have := Real.exp_le_exp.mp hq
  dsimp [M] at this
  nlinarith

private theorem ellipseEnvelope {b : ℂ → ℂ} {z : ℂ} (hz : Exterior z) (h : OnEllipse b z) :
    ‖b z‖ ≤ Real.sqrt (2/(Real.pi*‖z‖))*Real.cosh z.im := by
  obtain ⟨s,hs,hsi⟩ := h
  have hcos := normCosUpper s
  rw [←Real.cosh_abs] at hcos
  have hc : ‖cos s‖ ≤ Real.cosh (2*z.im) := hcos.trans (Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg (show 0≤2*z.im by linarith [hz.2.1])] using hsi))
  have eq : ‖W b z + 1‖ = Real.pi*‖z‖*‖b z‖^2 := by rw [W,sub_add_cancel,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hh := norm_add_le (W b z) 1
  rw [eq,hs,norm_one] at hh
  rw [Real.cosh_two_mul] at hc
  have den : 0 < Real.pi*‖z‖ := mul_pos Real.pi_pos (by linarith [hz.2.2])
  have hh' : ‖b z‖^2 ≤ (2/(Real.pi*‖z‖))*(Real.cosh z.im)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ den]; nlinarith [Real.cosh_sq_sub_sinh_sq z.im]
  have hsqrt := Real.sq_sqrt (show 0≤2/(Real.pi*‖z‖) by positivity)
  have bound : ‖b z‖^2 ≤ (Real.sqrt (2/(Real.pi*‖z‖))*Real.cosh z.im)^2 := by
    rwa [mul_pow,hsqrt]
  exact le_of_sq_le_sq bound (by positivity)


/-- Seed zero is the order-one second derivative. Seed n+1 is the
first derivative at order n+1, written using only values. -/
private noncomputable def seed : ℕ → ℂ → ℂ
  | 0,z => (besselJNat 3 z - 3*besselJNat 1 z)/4
  | n+1,z => (besselJNat n z - besselJNat (n+2) z)/2

private theorem natDiff (m : ℕ) : Differentiable ℂ (besselJNat m) := by
  cases m with
  | zero => exact fun z => (derivZero z).differentiableAt
  | succ m => exact fun z => (derivNext m z).differentiableAt

private theorem seedDiff (j : ℕ) : Differentiable ℂ (seed j) := by
  cases j with
  | zero => exact ((natDiff 3).sub ((natDiff 1).const_mul 3)).div_const 4
  | succ n => exact ((natDiff n).sub (natDiff (n+2))).div_const 2

private theorem natNeg (m : ℕ) (z : ℂ) : besselJNat m (-z) = (-1:ℂ)^m*besselJNat m z := by
  unfold besselJNat; rw [←tsum_mul_left]; congr 1; funext k
  rw [show -z/2=(-1:ℂ)*(z/2) by ring,mul_pow,pow_add (-1:ℂ),pow_mul (-1:ℂ)]
  norm_num;ring

private theorem natConj (m : ℕ) (z : ℂ) : besselJNat m (conj z) = conj (besselJNat m z) := by
  unfold besselJNat;rw [Complex.conj_tsum];congr 1;funext k;simp [map_ofNat]

private theorem seedNeg (j : ℕ) (z : ℂ) : ‖seed j (-z)‖ = ‖seed j z‖ := by
  cases j with
  | zero => simp [seed,natNeg];rw [show (-1:ℂ)^3*besselJNat 3 z + 3*besselJNat 1 z = -(besselJNat 3 z-3*besselJNat 1 z) by ring,norm_neg]
  | succ n =>
    simp only [seed,natNeg,pow_add (-1:ℂ) n 2];norm_num
    rw [←mul_sub, norm_mul];simp

private theorem seedConj (j : ℕ) (z : ℂ) : seed j (conj z) = conj (seed j z) := by
  cases j <;> simp [seed,natConj,map_ofNat]

private theorem seedCoef (m : ℕ) (z : ℂ) :
    ‖besselJNat m z‖ ≤ Real.exp ‖z‖ := by
  let r := ‖z‖/2
  have hr : 0≤r := by dsimp [r]; positivity
  have sm := (Real.summable_pow_div_factorial r).mul_right (Real.exp r)
  change ‖∑' k, term m k z‖ ≤ _
  calc
    _ ≤ ∑' k, ‖term m k z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr (summTerm _ _))
    _ ≤ ∑' k : ℕ, (r^k/k.factorial)*Real.exp r := by
      apply (summable_norm_iff.mpr (summTerm _ _)).tsum_le_tsum _ sm
      intro k
      simp only [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
      change r^(2*k+m)/_ ≤ _
      rw [show 2*k+m=k+(k+m) by omega,pow_add,mul_div_mul_comm]
      gcongr; exact Real.pow_div_factorial_le_exp r hr _
    _ = _ := by
      have eh : (∑' k:ℕ,r^k/k.factorial) = Real.exp r := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      rw [tsum_mul_right,eh,←Real.exp_add];congr 1;dsimp [r];ring

private theorem natSmall (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat m z‖ ≤ (4/3:ℝ)*(1/2)^m/m.factorial := by
  let a : ℝ := (1/2)^m/m.factorial
  have sm := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_right a
  change ‖∑' k, term m k z‖ ≤ _
  calc
    _ ≤ ∑' k, ‖term m k z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr (summTerm _ _))
    _ ≤ ∑' k : ℕ,(1/4:ℝ)^k*a := by
      apply (summable_norm_iff.mpr (summTerm _ _)).tsum_le_tsum _ sm
      intro k
      simp only [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
      calc _ ≤ (1/2:ℝ)^(2*k+m)/m.factorial := by
             apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
             have h₁ : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
             have h₂ : (m.factorial:ℝ) ≤ (k+m).factorial := by exact_mod_cast Nat.factorial_le (by omega : m≤k+m)
             nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤((k+m).factorial:ℝ) by positivity)]
           _ = _ := by dsimp [a];rw [pow_add,pow_mul];norm_num;ring
    _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];dsimp [a];ring

private theorem seedSmall (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖seed j z‖ ≤ 3/4 := by
  have h0 (n : ℕ) : ‖besselJNat n z‖ ≤ 4/3 := by
    refine (natSmall n hz).trans ?_
    have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ (by positivity)];nlinarith [pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=n)]
  have h2 (n : ℕ) : ‖besselJNat (n+2) z‖ ≤ 1/6 := by
    refine (natSmall (n+2) hz).trans ?_
    have hf : 2 ≤ ((n+2).factorial:ℝ) := by exact_mod_cast (show 2≤(n+2).factorial from Nat.factorial_le (by omega : 2≤n+2))
    rw [div_le_iff₀ (by positivity),pow_add];nlinarith [pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=n)]
  cases j with
  | zero =>
    have h1 := natSmall 1 hz;norm_num at h1
    have hh := norm_sub_le (besselJNat 3 z) (3*besselJNat 1 z)
    rw [norm_mul,Complex.norm_ofNat] at hh
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [h2 1]
  | succ n =>
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat n z) (besselJNat (n+2) z),h0 n,h2 n]

private theorem seedExp (j : ℕ) (z : ℂ) : ‖seed j z‖ ≤ Real.exp ‖z‖ := by
  cases j with
  | zero =>
    have hh := norm_sub_le (besselJNat 3 z) (3*besselJNat 1 z)
    rw [norm_mul,Complex.norm_ofNat] at hh
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [seedCoef 1 z,seedCoef 3 z]
  | succ n =>
    simp only [seed,norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat n z) (besselJNat (n+2) z),seedCoef n z,seedCoef (n+2) z]

private theorem diskEnv (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0) : ‖seed j z‖ ≤ envelope z := by
  have d : 0 < Real.pi * ‖z‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr hne)
  have hs : 3/4 ≤ Real.sqrt (2/(Real.pi*‖z‖)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    rw [le_div_iff₀ d];nlinarith [mul_nonneg (sub_nonneg.mpr hz) Real.pi_pos.le,Real.pi_lt_d2]
  exact (seedSmall j hz).trans (hs.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _)))

private theorem seedRough (j : ℕ) (boundary : ∀ z, Exterior z → Edge z → OnEllipse (seed j) z)
    (z : ℂ) (hz : Exterior z) : ‖seed j z‖ ≤ Real.exp z.im := by
  let f := fun z => seed j z * wave 1 z
  have df : Differentiable ℂ f := (seedDiff j).mul (by unfold wave;fun_prop)
  have fn (w : ℂ) : ‖f w‖ = ‖seed j w‖ * Real.exp (-w.im) := by simp [f,waveNorm]
  have sublinear (w : ℂ) : ‖f w‖ ≤ Real.exp (2*‖w‖) := by
    rw [fn, two_mul,Real.exp_add]
    exact mul_le_mul (seedExp _ _) (Real.exp_le_exp.mpr <| (neg_le_abs _).trans (Complex.abs_im_le_norm _)) (by positivity) (by positivity)
  have ax (w : ℂ) (x : 0≤w.re) (y : 0≤w.im) (hg : Edge w) : ‖f w‖ ≤ 1 := by
    rw [fn,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    rcases le_total ‖w‖ 1 with small|big
    · exact (seedSmall _ small).trans ((by norm_num : (3/4:ℝ)≤1).trans (Real.one_le_exp_iff.mpr y))
    · have hw : Exterior w := ⟨x,y,big⟩
      have he := ellipseEnvelope hw (boundary w hw hg)
      have hs : Real.sqrt (2/(Real.pi*‖w‖)) ≤ 1 := by
        apply (Real.sqrt_le_iff).2 ⟨zero_le_one,?_⟩
        rw [div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]
        nlinarith [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr big)]
      have hc : Real.cosh w.im ≤ Real.exp w.im := by rw [Real.cosh_eq];linarith [Real.exp_le_exp.mpr (neg_le_self y)]
      exact he.trans ((mul_le_of_le_one_left (Real.cosh_pos _).le hs).trans hc)
  have hp : ‖f z‖ ≤ 1 := by
    apply PhragmenLindelof.quadrant_I df.diffContOnCl _
      (fun x hx => ax _ (by simpa) (by simp) (Or.inr (Or.inl (by simp))))
      (fun x hx => ax _ (by simp) (by simpa) (Or.inl (by simp))) hz.1 hz.2.1
    refine ⟨1,by norm_num,2,Asymptotics.isBigO_of_le _ (fun w => ?_)⟩
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using sublinear w
  rw [fn,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hp
  exact hp

private theorem realEllipse (j : ℕ) (x : ℝ) (hx : 1≤x)
    (h : Real.pi*x*‖seed j x‖^2 ≤ 2) : OnEllipse (seed j) (x:ℂ) := by
  have hi : (seed j x).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using (seedConj j (x:ℂ)).symm)
  let v := (seed j x).re
  have eq : seed j x = (v:ℂ) := Complex.ext (by rfl) (by simpa using hi)
  rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  let t := Real.pi*x*v^2-1
  have hl : -1 ≤ t := by dsimp [t];nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith : 0≤x)) (sq_nonneg v)]
  have hu : t ≤ 1 := by dsimp [t];linarith
  refine ⟨(Real.arccos t:ℂ),?_,by simp⟩
  rw [←Complex.ofReal_cos,Real.cos_arccos hl hu,W,eq];dsimp [t];push_cast;rfl

private theorem seedBound (j : ℕ) (boundary : ∀ z, Exterior z → Edge z → OnEllipse (seed j) z)
    (z : ℂ) (hne : z ≠ 0) : ‖seed j z‖ ≤ envelope z := by
  have Q (w : ℂ) (x : 0≤w.re) (y : 0≤w.im) (hn : w ≠ 0) : ‖seed j w‖ ≤ envelope w := by
    rcases le_total ‖w‖ 1 with hs|hb
    · exact diskEnv j hs hn
    · have hw : Exterior w := ⟨x,y,hb⟩
      exact ellipseEnvelope hw (quadrantEllipse (seedDiff j) (seedRough j boundary) boundary w hw)
  have right (w : ℂ) (x : 0≤w.re) (hn : w≠0) : ‖seed j w‖ ≤ envelope w := by
    rcases le_total 0 w.im with y|y
    · exact Q w x y hn
    · simpa [seedConj,envelope] using Q (conj w) (by simpa using x) (by simpa using y) (by simpa using hn)
  rcases le_total 0 z.re with x|x
  · exact right _ x hne
  · simpa [seedNeg,envelope] using right (-z) (by simpa using x) (neg_ne_zero.mpr hne)

private noncomputable def iTerm (m k : ℕ) (y : ℝ) := (y/2)^(2*k+m)/((k.factorial:ℝ)*(k+m).factorial)
private noncomputable def iVal (m : ℕ) (y : ℝ) := ∑' k, iTerm m k y

private theorem termImag (m k : ℕ) (y : ℝ) : term m k ((y:ℂ)*I) = Complex.I^m*(iTerm m k y:ℂ) := by
  simp only [term,iTerm]; push_cast
  rw [show (y:ℂ)*I/2=(y/2)*I by ring,mul_pow,pow_add I,pow_mul I,Complex.I_sq]
  rw [show (-1:ℂ)^k*((y/2)^(2*k+m)*((-1)^k*Complex.I^m)) = ((-1:ℂ)*(-1))^k*((y/2)^(2*k+m)*Complex.I^m) by rw [mul_pow];ring]
  norm_num;ring

private theorem natImag (m : ℕ) (y : ℝ) : besselJNat m ((y:ℂ)*I) = Complex.I^m*(iVal m y:ℂ) := by
  change (∑' k,term m k ((y:ℂ)*I)) = _
  simp only [termImag,iVal,Complex.ofReal_tsum,tsum_mul_left]

private theorem iPos (m : ℕ) {y : ℝ} (hy : 0≤y) : 0≤ iVal m y := by unfold iVal;apply tsum_nonneg;intro k;unfold iTerm;positivity

private theorem sumI (m : ℕ) (y : ℝ) : Summable (fun k => iTerm m k y) := by
  apply Summable.of_norm_bounded (summable_norm_iff.mpr (summTerm m ((y:ℂ)*I)))
  intro k;rw [termImag,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real]

private theorem iStep (m : ℕ) {y : ℝ} (hy : 0≤y) : iVal (m+2) y ≤ iVal m y := by
  unfold iVal;rw [(sumI m y).tsum_eq_zero_add]
  apply le_add_of_nonneg_of_le (by dsimp [iTerm];positivity)
  apply (sumI _ _).tsum_le_tsum _ ((summable_nat_add_iff 1).2 (sumI m y))
  intro k
  unfold iTerm
  rw [show 2*(k+1)+m=2*k+(m+2) by omega]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [show k+(m+2)=(k+1+m)+1 by omega,Nat.factorial_succ (k+1+m),Nat.factorial_succ k]
  push_cast;nlinarith [mul_nonneg (by positivity : 0≤(m:ℝ)) (show 0≤(k.factorial:ℝ)*(k+1+m).factorial by positivity)]

private noncomputable def iSeed : ℕ → ℝ → ℝ
  | 0,y => (iVal 3 y+3*iVal 1 y)/4
  | n+1,y => (iVal n y+iVal (n+2) y)/2

private theorem seedImag (j : ℕ) (y : ℝ) : ∃ m : ℕ, seed j ((y:ℂ)*I) = Complex.I^m*(iSeed j y:ℂ) := by
  cases j with
  | zero => refine ⟨3,?_⟩; simp only [iSeed,seed,natImag];push_cast;rw [show Complex.I^3=-I by rw [pow_succ,Complex.I_sq];ring];ring
  | succ n => refine ⟨n,?_⟩; simp only [iSeed,seed,natImag,pow_add I n 2,Complex.I_sq];push_cast;ring

private theorem iSeedBounds (j : ℕ) {y : ℝ} (hy : 0≤y) :
    0≤ iSeed j y ∧ iSeed j y ≤ max (iVal 1 y) (iSeed 1 y) := by
  have npos (m : ℕ) := iPos m hy
  cases j with
  | zero => constructor
            · dsimp [iSeed];linarith [npos 1,npos 3]
            · apply le_trans _ (le_max_left _ _);dsimp [iSeed];linarith [iStep 1 hy]
  | succ n =>
    constructor
    · dsimp [iSeed];linarith [npos n,npos (n+2)]
    · induction n using Nat.twoStepInduction with
      | zero => apply le_max_right
      | one => apply le_trans _ (le_max_left _ _);dsimp [iSeed];linarith [iStep 1 hy]
      | more n ih _ => apply le_trans _ ih;dsimp [iSeed];linarith [iStep n hy,iStep (n+2) hy]

/-- Only the modified order-one value and its first derivative are needed on the
imaginary axis. Both are given here by the original series at an imaginary argument. -/
private noncomputable def imagMajorant (y : ℝ) : ℝ :=
  max ‖besselJNat 1 ((y:ℂ)*I)‖ ‖seed 1 ((y:ℂ)*I)‖

private theorem majorantEq {y : ℝ} (hy : 0≤y) : imagMajorant y = max (iVal 1 y) (iSeed 1 y) := by
  obtain ⟨m,hm⟩ := seedImag 1 y
  simp only [imagMajorant,natImag,hm,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (iPos 1 hy),abs_of_nonneg (iSeedBounds 1 hy).1]

private theorem imagEllipse (j : ℕ) (y : ℝ) (hy : 1≤y)
    (h : Real.pi*y*(imagMajorant y)^2*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2) :
    OnEllipse (seed j) ((y:ℂ)*I) := by
  have y0 : 0≤y := by linarith
  obtain ⟨m,hm⟩ := seedImag j y
  let p := Real.pi*y*(iSeed j y)^2
  have p0 : 0≤p := by dsimp [p]; positivity
  have hb := iSeedBounds j y0
  rw [←majorantEq y0] at hb
  have hh : p*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2 := by
    refine le_trans ?_ h;dsimp [p];gcongr;exact hb.1;exact hb.2
  let v := (Real.pi:ℂ)*((y:ℂ)*I)*(seed j ((y:ℂ)*I))^2
  have vi : v.re = 0 := by
    have ih : (Complex.I^m)^2 = (((-1:ℝ)^m:ℝ):ℂ) := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,Complex.I_sq];push_cast;rfl
    dsimp [v];rw [hm,mul_pow,ih]
    simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im];ring
  have vn : ‖v‖ = p := by simp [v,p,hm,norm_pow,abs_of_nonneg y0,abs_of_nonneg hb.1,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = p^2+4 := by
    rw [←vn,Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply,vi];ring
  have cs := Real.cosh_sq_sub_sinh_sq (2*y)
  have cp := Real.cosh_pos (2*y)
  have hpc : p ≤ Real.cosh (2*y) := by
    by_contra! hh';nlinarith [mul_pos (sub_pos.mpr hh') cp]
  have tt : ‖v-2‖ ≤ 2*Real.cosh (2*y)-p := by
    apply le_of_sq_le_sq _ (by linarith);nlinarith
  apply ellipseOfFocal (by simpa using y0)
  change Real.pi*‖(y:ℂ)*I‖*‖seed j ((y:ℂ)*I)‖^2 + ‖v-2‖ ≤ _
  simpa [p,hm,norm_mul,norm_pow,abs_of_nonneg y0,abs_of_nonneg hb.1] using (show p+‖v-2‖ ≤ 2*Real.cosh (2*y) by linarith)


private theorem natSmallShift (k m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat (k+m) z‖ ≤ (4/3:ℝ)*(1/2)^m/m.factorial := by
  apply (natSmall (k+m) hz).trans
  rw [pow_add]
  apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega : m≤k+m))
  have h := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=k)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤(1/2:ℝ)^m by positivity)]

private theorem seedSmallHigh (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖seed (n+2) z‖ ≤ 3/8 ∧ ‖deriv (seed (n+2)) z‖ ≤ 7/16 := by
  have a0 := natSmallShift n 0 hz;have a1 := natSmallShift n 1 hz;have a2 := natSmallShift n 2 hz
  have a3 := natSmallShift n 3 hz;have a4 := natSmallShift n 4 hz
  norm_num [Nat.factorial] at a0 a1 a2 a3 a4
  constructor
  · change ‖(besselJNat (n+1) z - besselJNat (n+3) z)/2‖ ≤ _
    rw [norm_div,Complex.norm_ofNat];linarith [norm_sub_le (besselJNat (n+1) z) (besselJNat (n+3) z)]
  · have hd : HasDerivAt (seed (n+2)) ((1/2:ℂ)*(besselJNat n z-besselJNat (n+2) z)/2 - (1/2:ℂ)*(besselJNat (n+2) z-besselJNat (n+4) z)/2) z := by
      apply (((derivNext n z).sub (derivNext (n+2) z)).div_const 2).congr_deriv;ring
    rw [hd.deriv]
    have h1 := norm_sub_le (besselJNat n z) (besselJNat (n+2) z)
    have h2 := norm_sub_le (besselJNat (n+2) z) (besselJNat (n+4) z)
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_div,norm_mul,norm_mul]; norm_num;linarith

private theorem normSubConj (w : ℂ) : ‖w-conj w‖ = 2*|w.im| := by
  have hh : w-conj w = (2:ℂ)*(w.im:ℂ)*I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im];ring
  rw [hh,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]

private theorem seedImHigh (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : |(seed (n+2) z).im| ≤ (7/16)*|z.im| := by
  have h := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := seed (n+2)) (fun w _ => seedDiff _ w)
    (fun w hw => (seedSmallHigh n (by simpa [Metric.mem_closedBall] using hw)).2)
    (x := conj z) (y := z) (by simpa [Metric.mem_closedBall]) (by simpa [Metric.mem_closedBall])
  rw [seedConj,normSubConj,normSubConj] at h;linarith

private theorem focalHigh (n : ℕ) (z : ℂ) (hx : 0≤z.re) (hy : 0≤z.im) (hu : ‖z‖=1) : Focal (seed (n+2)) z := by
  let b := seed (n+2) z
  let c : ℝ := 3/8
  let d : ℝ := 7/16
  let v := (Real.pi:ℂ)*z*b^2
  have br : ‖b‖ ≤ c := (seedSmallHigh n hu.le).1
  have bim : |b.im| ≤ d*z.im := by simpa [b,d,abs_of_nonneg hy] using seedImHigh n hu.le
  have bre : |b.re| ≤ c := (Complex.abs_re_le_norm _).trans br
  have cc : 0≤c := by norm_num [c]
  have dd : 0≤d := by norm_num [d]
  have hrc : b.re^2 ≤ c^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bre 2
  have hic : b.im^2 ≤ (d*z.im)^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bim 2
  have bnc := pow_le_pow_left₀ (norm_nonneg b) br 2
  have zu : z.re^2+z.im^2=1 := by have ht := Complex.sq_norm z; rw [hu] at ht; simpa [Complex.normSq_apply,sq] using ht.symm
  have x1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have x2 : 1-z.re ≤ z.im^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr x1)]
  have t1 : (1-z.re)*b.re^2 ≤ z.im^2*c^2 := mul_le_mul x2 hrc (sq_nonneg _) (sq_nonneg _)
  have t2 : (1+z.re)*b.im^2 ≤ 2*(d*z.im)^2 := mul_le_mul (by linarith) hic (sq_nonneg _) (by norm_num)
  have t3 : b.re*b.im ≤ c*(d*z.im) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul bre bim (abs_nonneg _) cc)
  let K := c^2+2*d^2+2*c*d
  have k0 : 0≤K := by dsimp [K];positivity
  have dif : ‖b‖^2-(z*b^2).re ≤ K*z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_re,Complex.mul_im]
    dsimp [K];nlinarith [mul_nonneg hy (sub_nonneg.mpr t3)]
  let C := Real.cosh (2*z.im)
  let S := Real.sinh (2*z.im)
  have sc : C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq _
  have c1 : 1 ≤ C := Real.one_le_cosh _
  have sh : 2*z.im ≤ S := Real.self_le_sinh_iff.mpr (by linarith)
  have s4 : z.im^2 ≤ S^2/4 := by nlinarith [mul_nonneg (by linarith : 0≤S-2*z.im) (by linarith : 0≤S+2*z.im)]
  have c2 : C-1≤S^2/2 := by nlinarith [sq_nonneg (C-1)]
  have t4 := mul_le_mul bnc c2 (sub_nonneg.mpr c1) (sq_nonneg c)
  have t5 := mul_le_mul_of_nonneg_left s4 k0
  have coeff : Real.pi*(c^2/2+K/4)≤1 := by dsimp [K,c,d];linarith [Real.pi_lt_d2]
  have key : Real.pi*(‖b‖^2*C-(z*b^2).re) ≤ S^2 := by
    calc _ ≤ Real.pi*((c^2/2+K/4)*S^2) := by
           apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
           calc _ = ‖b‖^2*(C-1)+(‖b‖^2-(z*b^2).re) := by ring
                _ ≤ _ := (add_le_add t4 (dif.trans t5)).trans_eq (by ring)
         _ ≤ S^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr coeff) (sq_nonneg S)]
  have vr : v.re = Real.pi*(z*b^2).re := by dsimp [v];rw [mul_assoc];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have vn : ‖v‖ = Real.pi*‖b‖^2 := by dsimp [v]; rw [norm_mul,norm_mul,hu,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = ‖v‖^2-4*v.re+4 := by rw [Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply];ring
  have pc : ‖v‖≤1 := by rw [vn];dsimp [c] at bnc;nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bnc),Real.pi_lt_d2]
  have tt : ‖v-2‖ ≤ 2*C-‖v‖ := by
    apply le_of_sq_le_sq _ (by linarith);rw [vv,vr,vn];nlinarith only [key,sc]
  unfold Focal;rw [hu,mul_one];change _+‖v-2‖≤2*C;rw [vn] at tt;linarith

private noncomputable def absTerm (m k : ℕ) : ℝ := (1/2:ℝ)^(2*k+m)/(k.factorial*(k+m).factorial)
private theorem boundTermSmall (m k : ℕ) {z:ℂ} (hz : ‖z‖ ≤ 1) : ‖term m k z‖ ≤ absTerm m k := by
  simp only [term,absTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ofNat,Complex.norm_natCast]
  gcongr

private theorem besselRem (m N : ℕ) {z:ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselJNat m z-∑ k ∈ Finset.range N,term m k z‖ ≤
    absTerm m N / (1-1/(4*((N:ℝ)+1)*(N+m+1))) := by
  let q : ℝ := 1/(4*((N:ℝ)+1)*(N+m+1))
  have qp : 0 ≤ q := by dsimp [q];positivity
  have ql : q < 1 := by dsimp [q];rw [div_lt_one (by positivity)];nlinarith only [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (N:ℝ)]
  have hrec (k : ℕ) : absTerm m (k+1) = absTerm m k * (1/(4*((k:ℝ)+1)*(k+m+1))) := by
    unfold absTerm;rw [show 2*(k+1)+m=2*k+m+2 by omega,show k+1+m=k+m+1 by omega,pow_add, Nat.factorial_succ,Nat.factorial_succ (k+m)];push_cast;field_simp;ring
  have hseq (k : ℕ) : absTerm m (k+N) ≤ q^k*absTerm m N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+N=(k+N)+1 by omega,hrec,pow_succ]
      calc _ ≤ (q^k*absTerm m N)*q := by
               apply mul_le_mul ih _ (by positivity) (by dsimp [absTerm];positivity)
               dsimp [q];gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
           _ = _ := by ring
  have sm := (summable_geometric_of_lt_one qp ql).mul_right (absTerm m N)
  have eq : besselJNat m z = (∑ k ∈ Finset.range N, term m k z) + ∑' k, term m (k+N) z :=
    ((summTerm m z).sum_add_tsum_nat_add N).symm
  rw [eq,add_sub_cancel_left]
  calc _ ≤ ∑' k, ‖term m (k+N) z‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr ((summable_nat_add_iff N).2 (summTerm m z)))
       _ ≤ ∑' k, q^k * absTerm m N := by apply (summable_norm_iff.mpr ((summable_nat_add_iff N).2 (summTerm m z))).tsum_le_tsum _ sm; intro k;exact (boundTermSmall _ _ hz).trans (hseq k)
       _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one qp ql];dsimp [q];ring

private noncomputable def P0 (z : ℂ) := -(3/8:ℂ)*z+(5/96:ℂ)*z^3
private noncomputable def P1 (z : ℂ) := (1/2:ℂ)-(3/16:ℂ)*z^2
private theorem approxSeeds {z : ℂ} (hz : ‖z‖≤1) :
    ‖seed 0 z-P0 z‖ ≤ 1/400 ∧ ‖seed 1 z-P1 z‖ ≤ 1/72 ∧
    ‖deriv (fun w => seed 0 w-P0 w) z‖ ≤ 1/80 ∧
    ‖deriv (fun w => seed 1 w-P1 w) z‖ ≤ 1/18 := by
  let r0 := besselJNat 0 z-((1:ℂ)-z^2/4)
  let r1 := besselJNat 1 z-(z/2-z^3/16)
  let r2 := besselJNat 2 z-z^2/8
  let r3 := besselJNat 3 z-z^3/48
  have h0 : ‖r0‖ ≤ 9/560 := by
    convert besselRem 0 2 hz using 1 <;> norm_num [r0,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h1 : ‖r1‖ ≤ 1/376 := by
    convert besselRem 1 2 hz using 1 <;> norm_num [r1,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h2 : ‖r2‖ ≤ 1/93 := by
    convert besselRem 2 1 hz using 1 <;> norm_num [r2,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h3 : ‖r3‖ ≤ 5/3744 := by
    convert besselRem 3 1 hz using 1 <;> norm_num [r3,Finset.sum_range_succ,term,absTerm,Nat.factorial] <;>ring
  have h4 := natSmall 4 hz;norm_num [Nat.factorial] at h4
  have e0 : seed 0 z-P0 z=(r3-3*r1)/4 := by dsimp [seed,P0,r1,r3];ring
  have e1 : seed 1 z-P1 z=(r0-r2)/2 := by dsimp [seed,P1,r0,r2];ring
  have b0 : ‖seed 0 z-P0 z‖ ≤ 1/400 := by
    have ht := norm_sub_le r3 (3*r1);rw [norm_mul,Complex.norm_ofNat] at ht
    rw [e0,norm_div,Complex.norm_ofNat];linarith
  have b1 : ‖seed 1 z-P1 z‖ ≤ 1/72 := by
    rw [e1,norm_div,Complex.norm_ofNat];linarith [norm_sub_le r0 r2]
  refine ⟨b0,b1,?_,?_⟩
  · have hd : HasDerivAt (fun w => seed 0 w-P0 w) ((4*r2-3*r0-besselJNat 4 z)/8) z := by
      have hp : HasDerivAt P0 (-(3/8:ℂ)+(5/32:ℂ)*z^2) z := by
        apply (((hasDerivAt_id z).const_mul (-(3/8:ℂ))).add (((hasDerivAt_id z).pow 3).const_mul (5/96:ℂ))).congr_deriv;simp;ring
      apply (((((derivNext 2 z).sub ((derivNext 0 z).const_mul 3)).div_const 4).sub hp)).congr_deriv
      dsimp [r0,r2];ring
    rw [hd.deriv,norm_div,Complex.norm_ofNat]
    have a := norm_sub_le (4*r2-3*r0) (besselJNat 4 z);have b := norm_sub_le (4*r2) (3*r0)
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at b;linarith
  · have hd : HasDerivAt (fun w => seed 1 w-P1 w) (seed 0 z-P0 z + (5/96:ℂ)*z^3) z := by
      have hp : HasDerivAt P1 (-(3/8:ℂ)*z) z := by
        apply ((hasDerivAt_const z (1/2:ℂ)).sub (((hasDerivAt_id z).pow 2).const_mul (3/16:ℂ))).congr_deriv;simp;ring
      apply (((((derivZero z).sub (derivNext 1 z)).div_const 2).sub hp)).congr_deriv
      dsimp [P0,seed];ring
    rw [hd.deriv];apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow];norm_num;nlinarith [pow_le_one₀ (norm_nonneg z) hz (n:=3)]

private def axisLin (z b : ℂ) : ℝ := z.im*b.re+(1+z.re)*b.im

private theorem focalOfLin {b : ℂ → ℂ} {z : ℂ} (hu : ‖z‖=1) (hx : 1/3≤z.re) (hy : 0≤z.im)
    {c k : ℝ} (hc : ‖b z‖ ≤ c) (hk : |axisLin z (b z)| ≤ k*z.im)
    (coef : Real.pi*(c^2/2+3*k^2/16) ≤ 1) (small : Real.pi*c^2≤2) : Focal b z := by
  let C := Real.cosh (2*z.im);let S := Real.sinh (2*z.im)
  let v := (Real.pi:ℂ)*z*(b z)^2
  have cs : C^2-S^2=1 := Real.cosh_sq_sub_sinh_sq _
  have c1 : 1 ≤ C := Real.one_le_cosh _
  have sh : 2*z.im ≤ S := Real.self_le_sinh_iff.mpr (by linarith)
  have s4 : z.im^2 ≤ S^2/4 := by nlinarith [mul_nonneg (by linarith : 0≤S-2*z.im) (by linarith : 0≤S+2*z.im)]
  have c2 : C-1≤S^2/2 := by nlinarith [sq_nonneg (C-1)]
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have id : (1+z.re)*(‖b z‖^2-(z*(b z)^2).re)=(axisLin z (b z))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_re,Complex.mul_im];unfold axisLin
    linear_combination -(b z).re^2 * zu
  have k2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at k2
  have dif : ‖b z‖^2-(z*(b z)^2).re ≤ 3*k^2*z.im^2/4 := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0<1+z.re)).mp
    rw [id]; nlinarith [mul_nonneg (by linarith : 0≤3*z.re-1) (sq_nonneg (k*z.im))]
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have t := mul_le_mul hb2 c2 (sub_nonneg.mpr c1) (sq_nonneg c)
  have tt := mul_le_mul_of_nonneg_left s4 (by positivity : 0≤3*k^2/4)
  have key : Real.pi*(‖b z‖^2*C-(z*(b z)^2).re) ≤ S^2 := by
    calc _ ≤ Real.pi*((c^2/2+3*k^2/16)*S^2) := by
           apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le;nlinarith only [t,tt,dif]
         _ ≤ S^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr coef) (sq_nonneg S)]
  have vr : v.re = Real.pi*(z*(b z)^2).re := by dsimp [v];rw [mul_assoc];simp [Complex.mul_re]
  have vn : ‖v‖ = Real.pi*‖b z‖^2 := by dsimp [v];rw [norm_mul,norm_mul,hu,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have vv : ‖v-2‖^2 = ‖v‖^2-4*v.re+4 := by rw [Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply];ring
  have pc : ‖v‖≤2 := by rw [vn]; exact (mul_le_mul_of_nonneg_left hb2 Real.pi_pos.le).trans small
  have vt : ‖v-2‖ ≤ 2*C-‖v‖ := by
    apply le_of_sq_le_sq _ (by linarith);rw [vv,vr,vn];nlinarith only [key,cs]
  unfold Focal;rw [hu,mul_one];change _+‖v-2‖≤2*C;rw [vn] at vt;linarith

private theorem focalSmallRe (j : ℕ) (z : ℂ) (hu : ‖z‖=1) (hx : 0≤z.re) (hx' : z.re≤1/3) (hy : 0≤z.im) : Focal (seed j) z := by
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have y2 : 8/9 ≤ z.im^2 := by nlinarith [mul_nonneg (by linarith : 0≤1/3-z.re) (by linarith : 0≤1/3+z.re)]
  have sh := Real.self_le_sinh_iff.mpr hy
  have cs := Real.cosh_sq_sub_sinh_sq z.im
  have bn := pow_le_pow_left₀ (norm_nonneg _) (seedSmall j hu.le) 2
  have pc : Real.pi*‖seed j z‖^2 ≤ 2*z.im^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr bn) Real.pi_pos.le, Real.pi_lt_d2]
  have h := norm_sub_le ((Real.pi:ℂ)*z*(seed j z)^2) 2
  rw [norm_mul,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_pow,Complex.norm_ofNat] at h
  unfold Focal;rw [hu,mul_one,Real.cosh_two_mul];nlinarith [mul_nonneg (sub_nonneg.mpr sh) (by linarith : 0≤Real.sinh z.im+z.im)]

private theorem residualLin {f : ℂ → ℂ} (df : Differentiable ℂ f) (sym : ∀ w, f (conj w)=conj (f w))
    {a d : ℝ} (hf : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ a) (hd : ∀ w, ‖w‖≤1 → ‖deriv f w‖ ≤ d)
    (z : ℂ) (hz : ‖z‖=1) (hx : 0≤z.re) (hy : 0≤z.im) : |axisLin z (f z)| ≤ (a+2*d)*z.im := by
  have h := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ) (f:=f)
    (fun w _ => df w) (fun w hw => hd w (by simpa [Metric.mem_closedBall] using hw))
    (x:=conj z) (y:=z) (by simpa [Metric.mem_closedBall] using hz.le) (by simpa [Metric.mem_closedBall] using hz.le)
  rw [sym,normSubConj,normSubConj,abs_of_nonneg hy] at h
  have re := (Complex.abs_re_le_norm (f z)).trans (hf z hz.le)
  have rx := (Complex.abs_re_le_norm z).trans_eq hz
  rw [abs_of_nonneg hx] at rx
  unfold axisLin
  calc _ ≤ |z.im*(f z).re|+|(1+z.re)*(f z).im| := abs_add_le _ _
       _ ≤ z.im*a+2*(d*z.im) := by rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0≤1+z.re)];gcongr <;> linarith
       _ = _ := by ring

private theorem focalLow (j : ℕ) (hj : j≤1) (z : ℂ) (hx : 0≤z.re) (hy : 0≤z.im) (hu : ‖z‖=1) : Focal (seed j) z := by
  rcases le_total z.re (1/3) with hs|hs
  · exact focalSmallRe _ _ hu hx hs hy
  have zu : z.re^2+z.im^2=1 := by have h:=Complex.sq_norm z;rw [hu] at h;simpa [Complex.normSq_apply,sq] using h.symm
  have x1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have x2 : z.re^2 ≤ 1 := by linarith [sq_nonneg z.im]
  have x3 : z.re^3 ≤ z.re := by nlinarith [mul_nonneg hx (sub_nonneg.mpr x2)]
  have hh := approxSeeds hu.le
  have axAdd (t w : ℂ) : axisLin z t = axisLin z w + axisLin z (t-w) := by simp [axisLin]; ring
  interval_cases j
  · apply focalOfLin hu hs hy (c:=7/16) (k:=33/32)
    · have h := norm_add_le (-(3/8:ℂ)*z) ((5/96:ℂ)*z^3)
      rw [norm_mul,norm_mul,norm_pow,hu] at h;norm_num at h
      have t := norm_sub_norm_le (seed 0 z) (P0 z)
      have hp : ‖P0 z‖≤41/96 := by simpa [P0,neg_mul] using h
      linarith [hh.1]
    · have hr := residualLin (f:=fun w => seed 0 w-P0 w) (a:=1/400) (d:=1/80)
        ((seedDiff 0).sub (by unfold P0;fun_prop)) (fun w=>by simp [P0,seedConj,map_ofNat])
        (fun _ hw=>(approxSeeds hw).1) (fun _ hw=>(approxSeeds hw).2.2.1) z hu hx hy
      have eq : axisLin z (P0 z) = z.im*((40*z.re^3+20*z.re^2-92*z.re-41)/96) := by
        norm_num [axisLin,P0,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
        linear_combination -(5/96)*z.im*(4*z.re+1)*zu
      have bp : |(40*z.re^3+20*z.re^2-92*z.re-41)/96| ≤ 1 := by
        rw [abs_le];constructor
        · nlinarith [mul_nonneg (sq_nonneg (z.re-3/4)) (by linarith : 0≤z.re+3/2),sq_nonneg (z.re-49/80)]
        · nlinarith
      rw [axAdd _ (P0 z),eq];apply (abs_add_le _ _).trans;rw [abs_mul,abs_of_nonneg hy]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr bp),hr,hy]
    · linarith [Real.pi_lt_d2]
    · linarith [Real.pi_lt_d2]
  · apply focalOfLin hu hs hy (c:=45/64) (k:=29/48)
    · have h := norm_sub_le (1/2:ℂ) ((3/16:ℂ)*z^2)
      rw [norm_mul,norm_pow,hu] at h;norm_num at h
      have t := norm_sub_norm_le (seed 1 z) (P1 z);change ‖P1 z‖≤ _ at h
      linarith [hh.2.1]
    · have hr := residualLin (f:=fun w => seed 1 w-P1 w) (a:=1/72) (d:=1/18)
        ((seedDiff 1).sub (by unfold P1;fun_prop)) (fun w=>by simp [P1,seedConj,map_ofNat])
        (fun _ hw=>(approxSeeds hw).2.1) (fun _ hw=>(approxSeeds hw).2.2.2) z hu hx hy
      have eq : axisLin z (P1 z) = z.im*((11-6*z.re-12*z.re^2)/16) := by
        norm_num [axisLin,P1,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
        linear_combination (3/16)*z.im*zu
      have bp : |(11-6*z.re-12*z.re^2)/16| ≤ 23/48 := by
        rw [abs_le];constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0≤z.re+1/3)]
      rw [axAdd _ (P1 z),eq];apply (abs_add_le _ _).trans;rw [abs_mul,abs_of_nonneg hy]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr bp),hr,hy]
    · linarith [Real.pi_lt_d2]
    · linarith [Real.pi_lt_d2]
/-- The normalized seed on the positive real exterior ray has modulus at most one. -/
def H1 : Prop := ∀ (j : ℕ) (x : ℝ), 1 ≤ x → Real.pi*x*(match j with
    | 0 => ‖(besselJNat 3 x - 3*besselJNat 1 x)/4‖
    | n+1 => ‖(besselJNat n x - besselJNat (n+2) x)/2‖)^2 ≤ 2

/-- One real-variable inequality for the maximum of just two modified Bessel profiles. -/
def H2 : Prop := ∀ y : ℝ, 1 ≤ y →
  let z : ℂ := (y:ℂ)*Complex.I
  Real.pi*y*(max ‖besselJNat 1 z‖ ‖(besselJNat 0 z-besselJNat 2 z)/2‖)^2*Real.cosh (2*y) ≤ (Real.sinh (2*y))^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_485404.main := by
  intro h₁ h₂
  have boundary (j : ℕ) (w : ℂ) (hw : Exterior w) (edge : Edge w) : OnEllipse (seed j) w := by
    obtain ⟨x,y,r⟩ := hw
    rcases edge with hi|hr|hu
    · have ew : w = (w.im:ℂ)*I := by rw [←w.re_add_im];simp [hi]
      have yy : 1≤w.im := by
        rw [ew] at r
        simpa [abs_of_nonneg y] using r
      simpa only [←ew] using imagEllipse j w.im yy (h₂ w.im yy)
    · have ew : w = (w.re:ℂ) := Complex.ext (by simp) (by simpa using hr)
      have xx : 1≤w.re := by
        rw [ew] at r
        simpa [abs_of_nonneg x] using r
      simpa only [←ew] using realEllipse j w.re xx (by
        cases j with
        | zero => exact h₁ 0 w.re xx
        | succ n => exact h₁ (n+1) w.re xx)
    · apply ellipseOfFocal y
      rcases j with _|_|n
      · exact focalLow 0 (by decide) w x y hu
      · exact focalLow 1 (by decide) w x y hu
      · exact focalHigh n w x y hu
  apply fromSeeds
  · intro n z hz
    rw [(derivNext n z).deriv]
    simpa [seed,div_eq_mul_inv,mul_comm] using seedBound (n+1) (boundary _) z hz
  · intro z hz
    have e : deriv (besselJNat 1) = fun w => (1/2:ℂ)*(besselJNat 0 w-besselJNat 2 w) := funext fun w => (derivNext 0 w).deriv
    have hd : HasDerivAt (fun w => (1/2:ℂ)*(besselJNat 0 w-besselJNat 2 w)) (seed 0 z) z := by
      apply (((derivZero z).sub (derivNext 1 z)).const_mul (1/2:ℂ)).congr_deriv
      dsimp [seed];ring
    rw [show 2=1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one,e,hd.deriv]
    exact seedBound 0 (boundary 0) z hz

end OMA.R_mo_485404_R1


namespace Child0

open OMA.S_mo_485404 Filter Topology MeasureTheory

namespace OMA_mo_485404_H1

/-! ### Section 1: Real Bessel functions `J m x`, derivatives, recurrence, and ODE -/

noncomputable def termR (m k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial)

noncomputable def majR (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R ^ (2 * k + m) / (k.factorial : ℝ)

noncomputable def J (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, termR m k x

private lemma summMajR (m : ℕ) (R : ℝ) : Summable (majR m R) := by
  unfold majR
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R ^ 2)).mul_right (R ^ m)

private lemma termRBound (m k : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    |termR m k x| ≤ majR m R k := by
  have hd : (1 : ℝ) ≤ ((k + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + m)
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx
  have hR : |x| / 2 ≤ R := by linarith [abs_nonneg x]
  unfold termR majR
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * (k + m).factorial)]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
    (le_mul_of_one_le_right (by positivity) hd)

private lemma summTermR (m : ℕ) (x : ℝ) : Summable (fun k => termR m k x) :=
  Summable.of_norm_bounded (summMajR m |x|) (fun k => by simpa [Real.norm_eq_abs] using termRBound m k le_rfl)

lemma besselJNat_ofReal (m : ℕ) (x : ℝ) :
    besselJNat m (x : ℂ) = (J m x : ℂ) := by
  unfold besselJNat J termR
  rw [Complex.ofReal_tsum]
  congr 1
  ext k
  push_cast
  rfl

private lemma rawDerivR (m k : ℕ) (x : ℝ) :
    HasDerivAt (termR m k)
      ((-1 : ℝ) ^ k * ((2 * k + m : ℕ) : ℝ) * (x / 2) ^ (2 * k + m - 1) * (1 / 2) /
        ((k.factorial : ℝ) * (k + m).factorial)) x := by
  have h := (((((hasDerivAt_id x).div_const (2 : ℝ)).pow (2 * k + m)).const_mul ((-1 : ℝ) ^ k)).div_const
    ((k.factorial : ℝ) * (k + m).factorial))
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

private lemma dTermRZero (k : ℕ) (x : ℝ) :
    HasDerivAt (termR 0 (k + 1)) (-termR 1 k x) x := by
  convert rawDerivR 0 (k + 1) x using 1
  simp only [termR, Nat.add_zero]
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]
  ring

private lemma dTermRStart (m : ℕ) (x : ℝ) :
    HasDerivAt (termR (m + 1) 0) ((1 / 2 : ℝ) * termR m 0 x) x := by
  convert rawDerivR (m + 1) 0 x using 1
  simp [termR, Nat.factorial_succ]
  field_simp

private lemma dTermRNext (m k : ℕ) (x : ℝ) :
    HasDerivAt (termR (m + 1) (k + 1))
      ((1 / 2 : ℝ) * (termR m (k + 1) x - termR (m + 2) k x)) x := by
  convert rawDerivR (m + 1) (k + 1) x using 1
  simp only [termR]
  rw [show 2 * (k + 1) + (m + 1) - 1 = 2 * k + m + 2 by omega,
    show 2 * (k + 1) + m = 2 * k + m + 2 by omega,
    show 2 * k + (m + 2) = 2 * k + m + 2 by omega,
    show k + 1 + m = k + m + 1 by omega,
    show k + 1 + (m + 1) = k + m + 2 by omega,
    show k + (m + 2) = k + m + 2 by omega]
  field_simp [Nat.factorial_ne_zero]
  simp [Nat.factorial_succ, pow_succ]
  ring

private lemma splitTermR (m : ℕ) :
    J m = fun x => termR m 0 x + ∑' k, termR m (k + 1) x :=
  funext fun x => (summTermR m x).tsum_eq_zero_add

private lemma deriveTailR (m : ℕ) (x : ℝ) (D : ℕ → ℝ → ℝ)
    (hd : ∀ k y, HasDerivAt (termR m (k + 1)) (D k y) y)
    (u : ℕ → ℝ) (hu : Summable u) (hb : ∀ k y, |y| ≤ |x| + 1 → |D k y| ≤ u k) :
    HasDerivAt (fun y => ∑' k, termR m (k + 1) y) (∑' k, D k x) x := by
  have hx : x ∈ Metric.ball (0 : ℝ) (|x| + 1) := by simp
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := x) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) (|x| + 1)).isPreconnected (fun k y _ => hd k y) _ hx
    ((summable_nat_add_iff 1).2 (summTermR m x)) hx
  intro k y hy
  simpa [Real.norm_eq_abs] using hb k y (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy))

lemma hasDerivAt_J_zero (x : ℝ) : HasDerivAt (J 0) (-J 1 x) x := by
  have ht := deriveTailR 0 x (fun k y => -termR 1 k y) dTermRZero
    (majR 1 (|x| + 1)) (summMajR _ _) (fun k y hy => by simpa using termRBound 1 k hy)
  have hs : HasDerivAt (termR 0 0) 0 x := by
    unfold termR; simpa using hasDerivAt_const x (1 : ℝ)
  rw [splitTermR]
  apply (hs.add ht).congr_deriv
  simp [J, termR, tsum_neg]

lemma hasDerivAt_J_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (J (m + 1)) ((J m x - J (m + 2) x) / 2) x := by
  let R := |x| + 1
  have u := ((summable_nat_add_iff 1).2 (summMajR m R)).add (summMajR (m + 2) R)
  have ht := deriveTailR (m + 1) x (fun k y => (1 / 2 : ℝ) * (termR m (k + 1) y - termR (m + 2) k y))
    (dTermRNext m) _ u (fun k y hy => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h₁ := termRBound m (k + 1) hy
      have h₂ := termRBound (m + 2) k hy
      change _ ≤ majR m R (k + 1) + majR (m + 2) R k
      dsimp [R]
      linarith [abs_sub (termR m (k + 1) y) (termR (m + 2) k y), abs_nonneg (termR m (k + 1) y),
        abs_nonneg (termR (m + 2) k y)])
  rw [splitTermR (m + 1)]
  apply ((dTermRStart m x).add ht).congr_deriv
  rw [tsum_mul_left, ((summable_nat_add_iff 1).2 (summTermR m x)).tsum_sub (summTermR (m + 2) x)]
  rw [congrFun (splitTermR m) x]
  change (1 / 2 : ℝ) * termR m 0 x + (1 / 2) * (_ - J (m + 2) x) = _
  ring

noncomputable def Jp (m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => -J 1 x
  | n + 1 => (J n x - J (n + 2) x) / 2

lemma hasDerivAt_J (m : ℕ) (x : ℝ) : HasDerivAt (J m) (Jp m x) x := by
  cases m with
  | zero => exact hasDerivAt_J_zero x
  | succ n => exact hasDerivAt_J_succ n x

/-- Three-term recurrence: `J_{m}(x) + J_{m+2}(x) = (2(m+1)/x) J_{m+1}(x)` in cleared form. -/
lemma bessel_recurrence (m : ℕ) (x : ℝ) :
    x * (J m x + J (m + 2) x) = 2 * ((m + 1 : ℕ) : ℝ) * J (m + 1) x := by
  have h0 : x * termR m 0 x = 2 * ((m + 1 : ℕ) : ℝ) * termR (m + 1) 0 x := by
    simp only [termR, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add,
      pow_zero, mul_zero, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero]
  have hstep (k : ℕ) :
      x * (termR m (k + 1) x + termR (m + 2) k x) =
        2 * ((m + 1 : ℕ) : ℝ) * termR (m + 1) (k + 1) x := by
    simp only [termR]
    rw [show 2 * (k + 1) + m = 2 * k + m + 2 by omega,
      show 2 * k + (m + 2) = 2 * k + m + 2 by omega,
      show 2 * (k + 1) + (m + 1) = 2 * k + m + 3 by omega,
      show k + 1 + m = k + m + 1 by omega,
      show k + (m + 2) = k + m + 2 by omega,
      show k + 1 + (m + 1) = k + m + 2 by omega]
    field_simp [Nat.factorial_ne_zero]
    simp [Nat.factorial_succ, pow_succ]
    ring
  have hsum : ∑' k, x * (termR m (k + 1) x + termR (m + 2) k x) =
      ∑' k, 2 * ((m + 1 : ℕ) : ℝ) * termR (m + 1) (k + 1) x :=
    tsum_congr hstep
  rw [tsum_mul_left, tsum_mul_left,
    ((summable_nat_add_iff 1).2 (summTermR m x)).tsum_add (summTermR (m + 2) x)] at hsum
  rw [congrFun (splitTermR m) x, congrFun (splitTermR (m + 1)) x]
  change x * (termR m 0 x + ∑' k, termR m (k + 1) x + ∑' k, termR (m + 2) k x) =
    2 * ((m + 1 : ℕ) : ℝ) * (termR (m + 1) 0 x + ∑' k, termR (m + 1) (k + 1) x)
  linarith

lemma hasDerivAt_Jp_zero (x : ℝ) : HasDerivAt (Jp 0) (-(J 0 x - J 2 x) / 2) x := by
  have h : Jp 0 = fun y => -J 1 y := rfl
  rw [h]
  exact (hasDerivAt_J_succ 0 x).neg.congr_deriv (by ring)

lemma hasDerivAt_Jp_one (x : ℝ) : HasDerivAt (Jp 1) ((J 3 x - 3 * J 1 x) / 4) x := by
  have h : Jp 1 = fun y => (J 0 y - J 2 y) / 2 := rfl
  rw [h]
  exact (((hasDerivAt_J_zero x).sub (hasDerivAt_J_succ 1 x)).div_const 2).congr_deriv (by ring)

lemma hasDerivAt_Jp_succ_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (Jp (n + 2)) (((J n x - J (n + 2) x) / 2 - (J (n + 2) x - J (n + 4) x) / 2) / 2) x := by
  have h : Jp (n + 2) = fun y => (J (n + 1) y - J (n + 3) y) / 2 := rfl
  rw [h]
  exact ((hasDerivAt_J_succ n x).sub (hasDerivAt_J_succ (n + 2) x)).div_const 2

/-- Bessel's ODE in cleared form: `x^2 J_m''(x) + x J_m'(x) + (x^2 - m^2) J_m(x) = 0`. -/
lemma hasDerivAt_Jp_ode (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Jp m) (-Jp m x / x - (1 - (m : ℝ) ^ 2 / x ^ 2) * J m x) x := by
  cases m with
  | zero =>
    convert hasDerivAt_Jp_zero x using 1
    have hrec := bessel_recurrence 0 x
    simp only [Jp, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, one_mul,
      Nat.zero_add, Nat.cast_one] at hrec ⊢
    field_simp [hx]
    nlinarith [hrec]
  | succ m =>
    cases m with
    | zero =>
      refine (hasDerivAt_Jp_one x).congr_deriv ?_
      have h0 := bessel_recurrence 0 x
      have h1 := bessel_recurrence 1 x
      simp only [Jp, Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat] at h0 h1 ⊢
      field_simp [hx]
      linear_combination 2 * x * h1 + 4 * h0
    | succ n =>
      refine (hasDerivAt_Jp_succ_succ n x).congr_deriv ?_
      have h1 := bessel_recurrence n x
      have h2 := bessel_recurrence (n + 1) x
      have h3 := bessel_recurrence (n + 2) x
      simp only [Jp] at h1 h2 h3 ⊢
      have h1' : x * (J n x + J (n + 2) x) = 2 * ((n : ℝ) + 1) * J (n + 1) x := by
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have h2' : x * (J (n + 1) x + J (n + 3) x) = 2 * ((n : ℝ) + 2) * J (n + 2) x := by
        convert h2 using 2; push_cast; ring
      have h3' : x * (J (n + 2) x + J (n + 4) x) = 2 * ((n : ℝ) + 3) * J (n + 3) x := by
        convert h3 using 2; push_cast; ring
      change ((J n x - J (n + 2) x) / 2 - (J (n + 2) x - J (n + 4) x) / 2) / 2 =
        -((J (n + 1) x - J (n + 3) x) / 2) / x - (1 - ((n + 2 : ℕ) : ℝ) ^ 2 / x ^ 2) * J (n + 2) x
      push_cast
      field_simp [hx]
      linear_combination x * h1' + x * h3' + 2 * ((n : ℝ) + 2) * h2'

/-! ### Section 3: Sonin–Pólya `E_2`, WKB `E_wkb`, and Sturm comparison -/

/-- Sonin–Pólya energy `E_2(x)` for `u(x) = √x J_ν(x)`. -/
noncomputable def E2 (ν : ℕ) (x : ℝ) : ℝ :=
  x * (Jp ν x) ^ 2 + J ν x * Jp ν x + (x - ((ν : ℝ) ^ 2 - 1 / 2) / x) * (J ν x) ^ 2

lemma hasDerivAt_E2 (ν : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (E2 ν) ((2 * ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2) * (J ν x) ^ 2) x := by
  have hJ := hasDerivAt_J ν x
  have hJp := hasDerivAt_Jp_ode ν hx
  have h1 : HasDerivAt (fun t => t * (Jp ν t) ^ 2)
      (1 * (Jp ν x) ^ 2 + x * (2 * (Jp ν x) ^ (2 - 1) * (-Jp ν x / x - (1 - (ν : ℝ) ^ 2 / x ^ 2) * J ν x))) x :=
    (hasDerivAt_id x).mul (hJp.pow 2)
  have h2 : HasDerivAt (fun t => J ν t * Jp ν t)
      (Jp ν x * Jp ν x + J ν x * (-Jp ν x / x - (1 - (ν : ℝ) ^ 2 / x ^ 2) * J ν x)) x :=
    hJ.mul hJp
  have hcoef : HasDerivAt (fun t => t - ((ν : ℝ) ^ 2 - 1 / 2) / t)
      (1 + ((ν : ℝ) ^ 2 - 1 / 2) / x ^ 2) x := by
    have hinv : HasDerivAt (fun t => ((ν : ℝ) ^ 2 - 1 / 2) / t) (-(((ν : ℝ) ^ 2 - 1 / 2) / x ^ 2)) x := by
      have := (hasDerivAt_inv hx).const_mul ((ν : ℝ) ^ 2 - 1 / 2)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv]) |>.congr_deriv ?_
      ring
    exact ((hasDerivAt_id x).sub hinv).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t => (t - ((ν : ℝ) ^ 2 - 1 / 2) / t) * (J ν t) ^ 2)
      ((1 + ((ν : ℝ) ^ 2 - 1 / 2) / x ^ 2) * (J ν x) ^ 2 +
        (x - ((ν : ℝ) ^ 2 - 1 / 2) / x) * (2 * (J ν x) ^ (2 - 1) * Jp ν x)) x :=
    hcoef.mul (hJ.pow 2)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Nat.reduceSub, pow_one, one_mul]
  field_simp [hx]
  ring

lemma E2_mono {ν : ℕ} (hν : 1 ≤ ν) : MonotoneOn (E2 ν) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_E2 ν (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    exact (hasDerivAt_E2 ν hx'.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_E2 ν hx'.ne').deriv]
    have hνr : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    have hnum : (0 : ℝ) ≤ 2 * ((ν : ℝ) ^ 2 - 1 / 4) := by nlinarith
    positivity

/-- The `j = 0` (`J_1''`) algebraic miracle: `x (J_1''(x))^2 ≤ E2 1 x` for all `x ≥ 1.1`. -/
lemma j0_le_E2 {x : ℝ} (hx : (11 / 10 : ℝ) ≤ x) :
    x * ((J 3 x - 3 * J 1 x) / 4) ^ 2 ≤ E2 1 x := by
  have hx0 : x ≠ 0 := by linarith
  have hode : (J 3 x - 3 * J 1 x) / 4 = -Jp 1 x / x - (1 - 1 / x ^ 2) * J 1 x := by
    have h1 := (hasDerivAt_Jp_one x).unique (hasDerivAt_Jp_ode 1 hx0)
    simpa using h1
  rw [hode]
  unfold E2
  simp only [Nat.cast_one, one_pow]
  set y := J 1 x
  set yp := Jp 1 x
  have hxm_eq : x - 1 / x = (x ^ 2 - 1) / x := by field_simp [hx0]
  have hx2m1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hdiff :
      (x * yp ^ 2 + y * yp + (x - (1 - 1 / 2) / x) * y ^ 2) -
        x * (-yp / x - (1 - 1 / x ^ 2) * y) ^ 2 =
      ((x - 1 / x) * yp + (-1 / 2 + 1 / x ^ 2) * y) ^ 2 / (x - 1 / x) +
        (5 / 4 - 3 / (2 * x ^ 2)) * y ^ 2 / (x - 1 / x) := by
    rw [hxm_eq]
    field_simp [hx0, hx2m1]
    ring
  have hxm_pos : 0 < x - 1 / x := by
    have : 1 / x < x := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdisc : 0 ≤ 5 / 4 - 3 / (2 * x ^ 2) := by
    have hx2 : (6 / 5 : ℝ) ≤ x ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have hnn : 0 ≤ ((x - 1 / x) * yp + (-1 / 2 + 1 / x ^ 2) * y) ^ 2 / (x - 1 / x) +
      (5 / 4 - 3 / (2 * x ^ 2)) * y ^ 2 / (x - 1 / x) := by positivity
  linarith

/-- WKB potential `Q(x) = 1 - x^2 (3 x^2 + 4 ν^2) / (4 (x^2 - ν^2)^3)`. -/
noncomputable def Qwkb (ν : ℕ) (x : ℝ) : ℝ :=
  1 - x ^ 2 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3)

/-- WKB Sonin–Pólya energy `E_wkb(x)` for `w(x) = x J_ν'(x)` on `x > ν`. -/
noncomputable def Ewkb (ν : ℕ) (x : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2)
  let w := x * Jp ν x
  Qwkb ν x * w ^ 2 / r + r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * w) ^ 2

lemma hasDerivAt_Ewkb (ν : ℕ) {x : ℝ} (hx : (ν : ℝ) < x) :
    HasDerivAt (Ewkb ν)
      ((x * (3 * x ^ 4 + 14 * x ^ 2 * (ν : ℝ) ^ 2 + 4 * (ν : ℝ) ^ 4) /
        (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 4)) * (x * Jp ν x) ^ 2 / Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2)) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg ν) hx
  have hsub_pos : 0 < x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have hr_sq : Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2) ^ 2 = x ^ 2 - (ν : ℝ) ^ 2 :=
    Real.sq_sqrt hsub_pos.le
  have hsub : HasDerivAt (fun t => t ^ 2 - (ν : ℝ) ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const ((ν : ℝ) ^ 2))
  have hr : HasDerivAt (fun t => Real.sqrt (t ^ 2 - (ν : ℝ) ^ 2))
      (x / Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2)) x := by
    refine ((Real.hasDerivAt_sqrt hsub_pos.ne').comp x hsub).congr_deriv ?_
    field_simp [hr_pos.ne']
  have hJ := hasDerivAt_J ν x
  have hJp := hasDerivAt_Jp_ode ν hx0.ne'
  have hw : HasDerivAt (fun t => t * Jp ν t) (-(x ^ 2 - (ν : ℝ) ^ 2) / x * J ν x) x := by
    refine ((hasDerivAt_id x).mul hJp).congr_deriv ?_
    simp only [id_eq]
    field_simp [hx0.ne']
    ring
  have hQ : HasDerivAt (Qwkb ν)
      (x * (3 * x ^ 4 + 14 * x ^ 2 * (ν : ℝ) ^ 2 + 4 * (ν : ℝ) ^ 4) /
        (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 4)) x := by
    unfold Qwkb
    have hnum : HasDerivAt (fun t => t ^ 2 * (3 * t ^ 2 + 4 * (ν : ℝ) ^ 2))
        (12 * x ^ 3 + 8 * (ν : ℝ) ^ 2 * x) x := by
      have h1 := hasDerivAt_pow 2 x
      have h2 := ((hasDerivAt_pow 2 x).const_mul 3).add_const (4 * (ν : ℝ) ^ 2)
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t => 4 * (t ^ 2 - (ν : ℝ) ^ 2) ^ 3)
        (24 * x * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) x := by
      refine ((hsub.pow 3).const_mul 4).congr_deriv ?_
      ring
    have hdiv := hnum.div hden (by positivity : 4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3 ≠ 0)
    refine ((hasDerivAt_const x (1 : ℝ)).sub hdiv).congr_deriv ?_
    field_simp [hsub_pos.ne']
    ring
  have hfrac : HasDerivAt (fun t => t ^ 2 / (2 * (t ^ 2 - (ν : ℝ) ^ 2) ^ 2))
      ((-x * (x ^ 2 + (ν : ℝ) ^ 2)) / (x ^ 2 - (ν : ℝ) ^ 2) ^ 3) x := by
    have hden : HasDerivAt (fun t => 2 * (t ^ 2 - (ν : ℝ) ^ 2) ^ 2)
        (8 * x * (x ^ 2 - (ν : ℝ) ^ 2)) x := by
      refine ((hsub.pow 2).const_mul 2).congr_deriv ?_
      ring
    have hdiv := (hasDerivAt_pow 2 x).div hden (by positivity : 2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    field_simp [hsub_pos.ne']
    ring
  have hterm1 := (hQ.mul (hw.pow 2)).div hr hr_pos.ne'
  have hterm2 := hr.mul ((hJ.add (hfrac.mul hw)).pow 2)
  refine (hterm1.add hterm2).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Qwkb, Nat.reduceSub, pow_one]
  set r := Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2)
  have hsub_eq : x ^ 2 - (ν : ℝ) ^ 2 = r ^ 2 := hr_sq.symm
  rw [hsub_eq]
  field_simp [hr_pos.ne', hx0.ne']
  ring

lemma Ewkb_mono (ν : ℕ) : MonotoneOn (Ewkb ν) (Set.Ioi (ν : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (ν : ℝ)) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_Ewkb ν hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : (ν : ℝ) < x := by simpa [interior_Ioi] using hx
    exact (hasDerivAt_Ewkb ν hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (ν : ℝ) < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_Ewkb ν hx').deriv]
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg ν) hx'
    have hsub : 0 < x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith
    positivity

/-! ### Section 2: Integral representations of `J 0`, `J 1` and asymptotic energy bound `L ≤ 2/π` -/

private lemma integral_cos_pow_two_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) =
      Real.pi * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (k + 1)) =
        ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun θ => Real.cos θ ^ (2 * k + 1))
        (u' := fun θ => -((2 * k + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * k) * Real.sin θ)
        (v := Real.sin) (v' := Real.cos)
        (a := 0) (b := Real.pi)
        (fun θ _ => by
          have h := ((Real.hasDerivAt_cos θ).pow (2 * k + 1))
          refine h.congr_deriv ?_
          simp only [Nat.add_sub_cancel]
          ring)
        (fun θ _ => Real.hasDerivAt_sin θ)
        ((by fun_prop : Continuous fun θ => -((2 * k + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * k) * Real.sin θ).intervalIntegrable _ _)
        ((by fun_prop : Continuous Real.cos).intervalIntegrable _ _)
      simp only [Real.sin_pi, mul_zero, Real.sin_zero, sub_self] at hibp
      have heq1 : (fun θ => Real.cos θ ^ (2 * k + 1) * Real.cos θ) =
          fun θ => Real.cos θ ^ (2 * (k + 1)) := by
        ext θ; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; ring
      have heq2 : (fun θ => -((2 * k + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * k) * Real.sin θ * Real.sin θ) =
          fun θ => -((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * (k + 1))) := by
        ext θ
        have hsc : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ; nlinarith
        rw [mul_assoc, hsc, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        ring
      rw [heq1, heq2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun θ => Real.cos θ ^ (2 * k)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ => Real.cos θ ^ (2 * (k + 1))).intervalIntegrable _ _)] at hibp
      push_cast at hibp
      have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hden]
      linarith
    rw [hstep, ih]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    simp only [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    ring

lemma J0_integral (x : ℝ) :
    J 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) := by
  have htsum : ∀ θ : ℝ, Real.cos (x * Real.cos θ) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
    fun θ => Real.cos_eq_tsum (x * Real.cos θ)
  simp_rw [htsum]
  have hint : ∀ k : ℕ, IntegrableOn
      (fun θ => (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ))
      (Set.Ioc 0 Real.pi) volume := fun k =>
    (by fun_prop : Continuous fun θ => (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)).integrableOn_Ioc
  have hbound : Summable (fun k : ℕ => |x| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |x|).comp_injective (i := fun k : ℕ => 2 * k)
      (fun a b h => by dsimp at h; omega)
  have hnorm : Summable (fun k : ℕ =>
      ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hbound.mul_left Real.pi)
    have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
        ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖ ≤
          |x| ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      intro θ _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
    calc ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖
        ≤ ∫ _θ in Set.Ioc (0 : ℝ) Real.pi, |x| ^ (2 * k) / ((2 * k).factorial : ℝ) :=
          setIntegral_mono_on (hint k).norm (integrableOn_const (by simp)) measurableSet_Ioc hle
      _ = Real.pi * (|x| ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          simp [Real.pi_pos.le]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have htsum_ne : ∑' k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi,
      ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖ₑ ≠ ⊤ := by
    refine ne_of_lt ?_
    have hsum_eq : ∑' k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi,
        ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖ₑ =
        ENNReal.ofReal (∑' k : ℕ, ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
          ‖(-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hnorm]
      congr 1; ext k
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hint k)]
    rw [hsum_eq]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum (fun k => (hint k).aestronglyMeasurable) htsum_ne]
  rw [← tsum_mul_left]
  unfold J termR
  congr 1; ext k
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hpull : (fun θ : ℝ => (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      fun θ => ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) * Real.cos θ ^ (2 * k) := by
    ext θ; rw [mul_pow]; ring
  rw [hpull, intervalIntegral.integral_const_mul, integral_cos_pow_two_mul k]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Nat.add_zero]
  rw [div_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
  field_simp [hpi, Nat.factorial_ne_zero]

lemma J1_integral (x : ℝ) :
    J 1 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ) := by
  have hderiv : HasDerivAt (fun y => (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.cos θ))
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, -(Real.cos θ * Real.sin (x * Real.cos θ))) x := by
    apply HasDerivAt.const_mul
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := Real.pi)
      (F := fun y θ => Real.cos (y * Real.cos θ))
      (F' := fun y θ => -(Real.cos θ * Real.sin (y * Real.cos θ)))
      (bound := fun _ => (1 : ℝ))
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (by fun_prop : Continuous fun θ => Real.cos (y * Real.cos θ)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun θ => Real.cos (x * Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => -(Real.cos θ * Real.sin (x * Real.cos θ))).aestronglyMeasurable)
      (ae_of_all _ fun θ _ y _ => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one θ) (abs_nonneg _) (Real.abs_sin_le_one _))
      intervalIntegrable_const
      (ae_of_all _ fun θ _ y _ => by
        have h1 : HasDerivAt (fun t => t * Real.cos θ) (Real.cos θ) y := by
          simpa using (hasDerivAt_id y).mul_const (Real.cos θ)
        refine ((Real.hasDerivAt_cos (y * Real.cos θ)).comp y h1).congr_deriv ?_
        ring)
    exact h.2
  have heq : (fun y => (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.cos θ)) = J 0 :=
    funext fun y => (J0_integral y).symm
  rw [heq] at hderiv
  have huniq := (hasDerivAt_J_zero x).unique hderiv
  rw [intervalIntegral.integral_neg] at huniq
  linarith

lemma E0_antitone : AntitoneOn (E2 0) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_E2 0 (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    exact (hasDerivAt_E2 0 hx'.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_E2 0 hx'.ne').deriv]
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have : 2 * (0 - 1 / 4 : ℝ) / x ^ 2 ≤ 0 := by
      have : (0 : ℝ) < x ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)

lemma E0_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ E2 0 x := by
  unfold E2
  simp only [Jp, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, neg_div, sub_neg_eq_add]
  have h1 : (J 1 x) ^ 2 + (J 0 x) ^ 2 ≥ 2 * (J 0 x * J 1 x) := by nlinarith [sq_nonneg (J 0 x - J 1 x)]
  have h2 : (0 : ℝ) ≤ (1 / 2) / x * (J 0 x) ^ 2 := by positivity
  nlinarith [sq_nonneg (J 0 x), sq_nonneg (J 1 x)]

lemma exists_energy_limit_zero :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L) := by
  have hanti : Antitone (fun n : ℕ => E2 0 ((n : ℝ) + 1)) := by
    intro a b hab
    exact E0_antitone (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
      (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hbdd : BddBelow (Set.range fun n : ℕ => E2 0 ((n : ℝ) + 1)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact E0_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  set L := ⨅ n : ℕ, E2 0 ((n : ℝ) + 1)
  have hL0 : 0 ≤ L := Real.iInf_nonneg fun n => E0_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq : Tendsto (fun n : ℕ => E2 0 ((n : ℝ) + 1)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hE0 : Tendsto (E2 0) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    refine ⟨(N : ℝ) + 1, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hle1 : E2 0 x ≤ E2 0 ((N : ℝ) + 1) :=
      E0_antitone (show (0 : ℝ) < (N : ℝ) + 1 by positivity) hx_pos hx
    have hle2 : L ≤ E2 0 x := by
      have hmem : ∀ n : ℕ, x ≤ (n : ℝ) + 1 → E2 0 ((n : ℝ) + 1) ≤ E2 0 x := fun n hn =>
        E0_antitone hx_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hn
      obtain ⟨M, hM⟩ := exists_nat_gt x
      exact (ciInf_le hbdd M).trans (hmem M (by linarith))
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd N))] at hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle2)]
    linarith
  have hbdd_sum : ∀ x : ℝ, 2 ≤ x → x * ((J 0 x) ^ 2 + (J 1 x) ^ 2) ≤ 2 * E2 0 2 := by
    intro x hx
    have hle := E0_antitone (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < x by linarith) hx
    have hlow : (x / 2) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) ≤ E2 0 x := by
      unfold E2
      simp only [Jp, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, neg_div, sub_neg_eq_add]
      have h1 : -((J 0 x) ^ 2 + (J 1 x) ^ 2) / 2 ≤ J 0 x * (-J 1 x) := by
        nlinarith [sq_nonneg (J 0 x - J 1 x)]
      have h2 : (0 : ℝ) ≤ (1 / 2) / x * (J 0 x) ^ 2 := by positivity
      nlinarith [sq_nonneg (J 0 x), sq_nonneg (J 1 x)]
    linarith
  have hdiff : Tendsto (fun x => E2 0 x - x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => (2 * E2 0 2) / x) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hE2pos : 0 ≤ E2 0 2 := E0_nonneg (by norm_num)
      have hsum := hbdd_sum x hx
      have heq : E2 0 x - x * ((J 0 x) ^ 2 + (J 1 x) ^ 2) =
          -J 0 x * J 1 x + (1 / (2 * x)) * (J 0 x) ^ 2 := by
        unfold E2; simp only [Jp]; ring
      rw [Real.norm_eq_abs, heq]
      have h1 : |-J 0 x * J 1 x| ≤ ((J 0 x) ^ 2 + (J 1 x) ^ 2) / 2 := by
        rw [abs_mul, abs_neg]
        nlinarith [sq_nonneg (|J 0 x| - |J 1 x|), sq_abs (J 0 x), sq_abs (J 1 x)]
      have h2 : |(1 / (2 * x)) * (J 0 x) ^ 2| ≤ ((J 0 x) ^ 2 + (J 1 x) ^ 2) / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have : 1 / (2 * x) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith [sq_nonneg (J 0 x), sq_nonneg (J 1 x)]
      have h3 : ((J 0 x) ^ 2 + (J 1 x) ^ 2) ≤ (2 * E2 0 2) / x := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc |-J 0 x * J 1 x + (1 / (2 * x)) * (J 0 x) ^ 2|
          ≤ |-J 0 x * J 1 x| + |(1 / (2 * x)) * (J 0 x) ^ 2| := abs_add_le _ _
        _ ≤ (J 0 x) ^ 2 + (J 1 x) ^ 2 := by linarith
        _ ≤ (2 * E2 0 2) / x := h3
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨L, hL0, ?_⟩
  have hsub := hE0.sub hdiff
  simpa using hsub

lemma integral_exp_neg_mul_cos (a b : ℝ) (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.cos (b * x) = a / (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun x => Real.exp (-a * x) * (-a * Real.cos (b * x) + b * Real.sin (b * x)) / (a ^ 2 + b ^ 2)
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.exp (-a * x) * Real.cos (b * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
      have := ((hasDerivAt_id x).const_mul (-a)).exp
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    have h2 : HasDerivAt (fun t => -a * Real.cos (b * t) + b * Real.sin (b * t))
        (a * b * Real.sin (b * x) + b ^ 2 * Real.cos (b * x)) x := by
      have hc := (Real.hasDerivAt_cos (b * x)).comp x ((hasDerivAt_id x).const_mul b)
      have hs := (Real.hasDerivAt_sin (b * x)).comp x ((hasDerivAt_id x).const_mul b)
      refine ((hc.const_mul (-a)).add (hs.const_mul b)).congr_deriv ?_
      ring
    refine ((h1.mul h2).div_const (a ^ 2 + b ^ 2)).congr_deriv ?_
    field_simp [hden.ne']
    ring
  have hint : IntegrableOn (fun x => Real.exp (-a * x) * Real.cos (b * x)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0).mono'
      (by fun_prop : Continuous fun x => Real.exp (-a * x) * Real.cos (b * x)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => Real.exp (-a * x) * ((|a| + |b|) / (a ^ 2 + b ^ 2))) ?_ ?_
    · filter_upwards with x
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden, mul_div_assoc]
      gcongr
      calc |-a * Real.cos (b * x) + b * Real.sin (b * x)|
          ≤ |-a * Real.cos (b * x)| + |b * Real.sin (b * x)| := abs_add_le _ _
        _ = |a| * |Real.cos (b * x)| + |b| * |Real.sin (b * x)| := by simp [abs_mul]
        _ ≤ |a| * 1 + |b| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = |a| + |b| := by ring
    · have h0 : Tendsto (fun x => Real.exp (-a * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -a < 0 by linarith))
      simpa using h0.mul_const ((|a| + |b|) / (a ^ 2 + b ^ 2))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := fun x => Real.exp (-a * x) * Real.cos (b * x))
    (a := 0) (m := 0)
    (by fun_prop : Continuous F).continuousWithinAt hderiv hint hlim
  rw [hval]
  dsimp [F]
  simp [Real.exp_zero, Real.cos_zero, Real.sin_zero]
  ring

lemma energy_tendsto_succ {m : ℕ} {L : ℝ}
    (h : Tendsto (fun x => x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2)) atTop (𝓝 L)) :
    Tendsto (fun x => x * ((J (m + 1) x) ^ 2 + (J (m + 2) x) ^ 2)) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun x =>
      x * ((J (m + 1) x) ^ 2 + (J (m + 2) x) ^ 2) - x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2))
      atTop (𝓝 0) := by
    have hbdd : ∀ᶠ x in atTop, x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) ≤ L + 1 :=
      h.eventually (ge_mem_nhds (by linarith))
    set c : ℝ := 2 * ((m + 1 : ℕ) : ℝ)
    refine squeeze_zero_norm' (a := fun x => (c ^ 2 / x + 2 * c) * (L + 1) / x) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hx0 : x ≠ 0 := by linarith
      have hrec : J (m + 2) x = c / x * J (m + 1) x - J m x := by
        have := bessel_recurrence m x
        dsimp [c]
        field_simp [hx0]
        linarith
      have halg : x * ((J (m + 1) x) ^ 2 + (J (m + 2) x) ^ 2) - x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) =
          (c ^ 2 / x) * (J (m + 1) x) ^ 2 - 2 * c * J m x * J (m + 1) x := by
        rw [hrec]; field_simp [hx0]; ring
      rw [Real.norm_eq_abs, halg]
      have hc0 : 0 ≤ c := by positivity
      have h1 : |(c ^ 2 / x) * (J (m + 1) x) ^ 2| ≤ (c ^ 2 / x) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
        nlinarith [sq_nonneg (J m x)]
      have h2 : |2 * c * J m x * J (m + 1) x| ≤ c * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hc0]
        have : 2 * |J m x| * |J (m + 1) x| ≤ (J m x) ^ 2 + (J (m + 1) x) ^ 2 := by
          nlinarith [sq_nonneg (|J m x| - |J (m + 1) x|), sq_abs (J m x), sq_abs (J (m + 1) x)]
        nlinarith
      have h3 : ((J m x) ^ 2 + (J (m + 1) x) ^ 2) ≤ (L + 1) / x := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc |(c ^ 2 / x) * (J (m + 1) x) ^ 2 - 2 * c * J m x * J (m + 1) x|
          ≤ |(c ^ 2 / x) * (J (m + 1) x) ^ 2| + |2 * c * J m x * J (m + 1) x| := abs_sub _ _
        _ ≤ (c ^ 2 / x + 2 * c) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
            have : 0 ≤ c * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by positivity
            linarith
        _ ≤ (c ^ 2 / x + 2 * c) * ((L + 1) / x) := by gcongr
        _ = (c ^ 2 / x + 2 * c) * (L + 1) / x := by ring
    · have h1 : Tendsto (fun x : ℝ => c ^ 2 / x + 2 * c) atTop (𝓝 (0 + 2 * c)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      have h2 : Tendsto (fun x : ℝ => (L + 1) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 := h1.mul h2
      simp only [mul_zero] at h3
      refine h3.congr fun x => by ring
  simpa using h.add hdiff

lemma energy_tendsto_all {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L)) (m : ℕ) :
    Tendsto (fun x => x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2)) atTop (𝓝 L) := by
  induction m with
  | zero => exact h0
  | succ m ih => exact energy_tendsto_succ ih

lemma E2_tendsto_limit {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L)) (ν : ℕ) (hν : 1 ≤ ν) :
    Tendsto (E2 ν) atTop (𝓝 L) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hm := energy_tendsto_all h0 m
  have hbdd : ∀ᶠ x in atTop, x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) ≤ L + 1 :=
    hm.eventually (ge_mem_nhds (by linarith))
  have hdiff : Tendsto (fun x => E2 (m + 1) x - x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2)) atTop (𝓝 0) := by
    set k : ℝ := ((m + 1 : ℕ) : ℝ)
    set C : ℝ := 2 * k ^ 2 + 2 * k + 1
    refine squeeze_zero_norm' (a := fun x => C * (L + 1) / x) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hx0 : x ≠ 0 := by linarith
      have hJp : Jp (m + 1) x = J m x - k / x * J (m + 1) x := by
        have hrec := bessel_recurrence m x
        dsimp [Jp, k]
        field_simp [hx0]
        linarith
      have halg : E2 (m + 1) x - x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) =
          (1 - 2 * k) * J m x * J (m + 1) x + (1 / (2 * x) - k / x) * (J (m + 1) x) ^ 2 := by
        unfold E2
        rw [hJp]
        dsimp [k]
        field_simp [hx0]
        ring
      rw [Real.norm_eq_abs, halg]
      have hk0 : 0 ≤ k := by positivity
      have h1 : |(1 - 2 * k) * J m x * J (m + 1) x| ≤ (2 * k + 1) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        have habs : |1 - 2 * k| ≤ 2 * k + 1 := by
          rw [abs_le]; constructor <;> linarith
        have hsq : |J m x| * |J (m + 1) x| ≤ (J m x) ^ 2 + (J (m + 1) x) ^ 2 := by
          nlinarith [sq_nonneg (|J m x| - |J (m + 1) x|), sq_abs (J m x), sq_abs (J (m + 1) x)]
        calc |(1 - 2 * k) * J m x * J (m + 1) x|
            = |1 - 2 * k| * (|J m x| * |J (m + 1) x|) := by simp [abs_mul, mul_assoc]
          _ ≤ (2 * k + 1) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by gcongr
      have h2 : |(1 / (2 * x) - k / x) * (J (m + 1) x) ^ 2| ≤
          (2 * k ^ 2) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        have hk1 : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_pos m
        have habs : |1 / (2 * x) - k / x| ≤ 2 * k ^ 2 := by
          rw [abs_le]
          have h1x : 1 / (2 * x) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
          have h1x0 : 0 ≤ 1 / (2 * x) := by positivity
          have hkx : k / x ≤ k := div_le_self hk0 hx1
          have hkx0 : 0 ≤ k / x := by positivity
          constructor <;> nlinarith
        calc |(1 / (2 * x) - k / x) * (J (m + 1) x) ^ 2|
            = |1 / (2 * x) - k / x| * (J (m + 1) x) ^ 2 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (J (m + 1) x))]
          _ ≤ (2 * k ^ 2) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
              have hnn : (J (m + 1) x) ^ 2 ≤ (J m x) ^ 2 + (J (m + 1) x) ^ 2 := by nlinarith [sq_nonneg (J m x)]
              exact mul_le_mul habs hnn (sq_nonneg _) (by positivity)
      have h3 : (J m x) ^ 2 + (J (m + 1) x) ^ 2 ≤ (L + 1) / x := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc |(1 - 2 * k) * J m x * J (m + 1) x + (1 / (2 * x) - k / x) * (J (m + 1) x) ^ 2|
          ≤ |(1 - 2 * k) * J m x * J (m + 1) x| + |(1 / (2 * x) - k / x) * (J (m + 1) x) ^ 2| := abs_add_le _ _
        _ ≤ C * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by dsimp [C]; linarith
        _ ≤ C * ((L + 1) / x) := by gcongr
        _ = C * (L + 1) / x := by ring
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
  simpa using hm.add hdiff

lemma E2_le_of_limit {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L))
    {ν : ℕ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) : E2 ν x ≤ L :=
  ge_of_tendsto (E2_tendsto_limit h0 ν hν)
    (eventually_ge_atTop x |>.mono fun _ hy => E2_mono hν hx (lt_of_lt_of_le hx hy) hy)

private lemma energy_Jp_tendsto {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L)) (ν : ℕ) (hν : 1 ≤ ν) :
    Tendsto (fun x => x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) atTop (𝓝 L) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hm := energy_tendsto_all h0 m
  have hbdd : ∀ᶠ x in atTop, x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) ≤ L + 1 :=
    hm.eventually (ge_mem_nhds (by linarith))
  set k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hdiff : Tendsto (fun x => x * ((J (m + 1) x) ^ 2 + (Jp (m + 1) x) ^ 2) -
      x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => (k ^ 2 + 2 * k) * (L + 1) / x) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hx0 : x ≠ 0 := by linarith
      have hJp : Jp (m + 1) x = J m x - k / x * J (m + 1) x := by
        have hrec := bessel_recurrence m x
        dsimp [Jp, k]; field_simp [hx0]; linarith
      have halg : x * ((J (m + 1) x) ^ 2 + (Jp (m + 1) x) ^ 2) -
          x * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) =
          (k ^ 2 / x) * (J (m + 1) x) ^ 2 - 2 * k * J m x * J (m + 1) x := by
        rw [hJp]; field_simp [hx0]; ring
      rw [Real.norm_eq_abs, halg]
      have hk0 : 0 ≤ k := by positivity
      have h1 : |(k ^ 2 / x) * (J (m + 1) x) ^ 2| ≤ k ^ 2 * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have : k ^ 2 / x ≤ k ^ 2 := div_le_self (by positivity) hx1
        nlinarith [sq_nonneg (J m x), sq_nonneg (J (m + 1) x)]
      have h2 : |2 * k * J m x * J (m + 1) x| ≤ 2 * k * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hk0]
        have : |J m x| * |J (m + 1) x| ≤ (J m x) ^ 2 + (J (m + 1) x) ^ 2 := by
          nlinarith [sq_nonneg (|J m x| - |J (m + 1) x|), sq_abs (J m x), sq_abs (J (m + 1) x)]
        nlinarith
      have h3 : (J m x) ^ 2 + (J (m + 1) x) ^ 2 ≤ (L + 1) / x := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc |(k ^ 2 / x) * (J (m + 1) x) ^ 2 - 2 * k * J m x * J (m + 1) x|
          ≤ |(k ^ 2 / x) * (J (m + 1) x) ^ 2| + |2 * k * J m x * J (m + 1) x| := abs_sub _ _
        _ ≤ (k ^ 2 + 2 * k) * ((J m x) ^ 2 + (J (m + 1) x) ^ 2) := by linarith
        _ ≤ (k ^ 2 + 2 * k) * ((L + 1) / x) := by gcongr
        _ = (k ^ 2 + 2 * k) * (L + 1) / x := by ring
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
  simpa using hm.add hdiff

set_option maxHeartbeats 400000 in
private lemma Ewkb_sub_bound {ν : ℕ} {x L : ℝ}
    (hx : x * ((J ν x) ^ 2 + (Jp ν x) ^ 2) ≤ L + 1) (hx2 : 2 * (ν : ℝ) + 2 ≤ x) :
    |Ewkb ν x - x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)| ≤ 4 * ((ν : ℝ) ^ 2 + 6) * (L + 1) / x := by
  have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  have hx0 : 0 < x := by linarith
  have hsub : x ^ 2 / 2 ≤ x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith
  have hsub_pos : 0 < x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hx0]
  set r := Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsub_pos
  have hr_le : r ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hr_ge : x / 2 ≤ r := by
    rw [Real.le_sqrt (by linarith) hsub_pos.le]; nlinarith
  have hr_diff : x - r ≤ (ν : ℝ) ^ 2 / x := by
    have : (x - r) * (x + r) = (ν : ℝ) ^ 2 := by
      have : r ^ 2 = x ^ 2 - (ν : ℝ) ^ 2 := Real.sq_sqrt hsub_pos.le
      nlinarith
    rw [le_div_iff₀ hx0]; nlinarith
  have hQ_diff : |Qwkb ν x - 1| ≤ 8 / x ^ 2 := by
    unfold Qwkb
    rw [show 1 - x ^ 2 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3) - 1 =
      -(x ^ 2 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * x ^ 2 + 4 * (ν : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : (x ^ 2 / 2) ^ 3 ≤ (x ^ 2 - (ν : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hsub 3
    calc x ^ 2 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) * x ^ 2
        ≤ x ^ 2 * (4 * x ^ 2) * x ^ 2 := by gcongr
      _ = 8 * (4 * (x ^ 2 / 2) ^ 3) := by ring
      _ ≤ 8 * (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3) := by gcongr
  have hx_div_r : |x / r - 1| ≤ 2 * (ν : ℝ) ^ 2 / x ^ 2 := by
    rw [show x / r - 1 = (x - r) / r by field_simp [hr_pos.ne'], abs_of_nonneg (div_nonneg (by linarith) hr_pos.le)]
    calc (x - r) / r ≤ ((ν : ℝ) ^ 2 / x) / (x / 2) := div_le_div₀ (by positivity) hr_diff (by linarith) hr_ge
      _ = 2 * (ν : ℝ) ^ 2 / x ^ 2 := by field_simp [hx0.ne']
  have hterm1 : |Qwkb ν x * (x * Jp ν x) ^ 2 / r - x * (Jp ν x) ^ 2| ≤
      (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 * (x * (Jp ν x) ^ 2) := by
    have heq : Qwkb ν x * (x * Jp ν x) ^ 2 / r - x * (Jp ν x) ^ 2 =
        ((Qwkb ν x - 1) * (x / r) + (x / r - 1)) * (x * (Jp ν x) ^ 2) := by
      field_simp [hr_pos.ne', hx0.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x * (Jp ν x) ^ 2)]
    gcongr
    have hxr2 : x / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
    calc |(Qwkb ν x - 1) * (x / r) + (x / r - 1)|
        ≤ |(Qwkb ν x - 1) * (x / r)| + |x / r - 1| := abs_add_le _ _
      _ = |Qwkb ν x - 1| * (x / r) + |x / r - 1| := by
          rw [abs_mul, abs_of_pos (div_pos hx0 hr_pos)]
      _ ≤ (8 / x ^ 2) * 2 + 2 * (ν : ℝ) ^ 2 / x ^ 2 := by gcongr
      _ = (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 := by ring
  have hterm2 : |r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 - x * (J ν x) ^ 2| ≤
      ((ν : ℝ) ^ 2 + 8) / x * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) := by
    set α := x ^ 3 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2)
    have hα0 : 0 ≤ α := by positivity
    have hα_le : α ≤ 2 / x := by
      dsimp [α]
      rw [div_le_div_iff₀ (by positivity) hx0]
      have h2 : (x ^ 2 / 2) ^ 2 ≤ (x ^ 2 - (ν : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsub 2
      calc x ^ 3 * x = 2 * (2 * (x ^ 2 / 2) ^ 2) := by ring
        _ ≤ 2 * (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) := by gcongr
    have heq : r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 - x * (J ν x) ^ 2 =
        -(x - r) * (J ν x) ^ 2 + 2 * r * α * J ν x * Jp ν x + r * α ^ 2 * (Jp ν x) ^ 2 := by
      dsimp [α]; ring
    rw [heq]
    have hsum_nn : 0 ≤ (J ν x) ^ 2 + (Jp ν x) ^ 2 := by positivity
    have ha : |-(x - r) * (J ν x) ^ 2| ≤ ((ν : ℝ) ^ 2 / x) * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)]
      have : (J ν x) ^ 2 ≤ (J ν x) ^ 2 + (Jp ν x) ^ 2 := by linarith [sq_nonneg (Jp ν x)]
      exact mul_le_mul hr_diff this (sq_nonneg _) (by positivity)
    have hb : |2 * r * α * J ν x * Jp ν x| ≤ 4 * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by
      have hrα : r * α ≤ 2 := by
        calc r * α ≤ x * (2 / x) := mul_le_mul hr_le hα_le hα0 hx0.le
          _ = 2 := by field_simp [hx0.ne']
      have hsq : |J ν x| * |Jp ν x| ≤ (J ν x) ^ 2 + (Jp ν x) ^ 2 := by
        nlinarith [sq_nonneg (|J ν x| - |Jp ν x|), sq_abs (J ν x), sq_abs (Jp ν x)]
      have : |2 * r * α * J ν x * Jp ν x| = 2 * (r * α) * (|J ν x| * |Jp ν x|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hr_pos.le, abs_of_nonneg hα0]; ring
      rw [this]
      exact mul_le_mul (by linarith) hsq (by positivity) (by norm_num)
    have hc : |r * α ^ 2 * (Jp ν x) ^ 2| ≤ 4 * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      have hrα2 : r * α ^ 2 ≤ 4 := by
        have hα2 : α ≤ 2 := hα_le.trans (by rw [div_le_iff₀ hx0]; linarith)
        calc r * α ^ 2 = (r * α) * α := by ring
          _ ≤ (x * (2 / x)) * 2 := by gcongr
          _ = 4 := by field_simp [hx0.ne']; norm_num
      have hjp : (Jp ν x) ^ 2 ≤ (J ν x) ^ 2 + (Jp ν x) ^ 2 := by linarith [sq_nonneg (J ν x)]
      exact mul_le_mul hrα2 hjp (sq_nonneg _) (by norm_num)
    have htot : ((ν : ℝ) ^ 2 / x + 8) * ((J ν x) ^ 2 + (Jp ν x) ^ 2) ≤
        ((ν : ℝ) ^ 2 + 8) / x * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) := by
      have h1 : (ν : ℝ) ^ 2 / x ≤ (ν : ℝ) ^ 2 := div_le_self (by positivity) (by linarith)
      have heq' : ((ν : ℝ) ^ 2 + 8) / x * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) =
          ((ν : ℝ) ^ 2 + 8) * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by field_simp [hx0.ne']
      rw [heq']
      exact mul_le_mul_of_nonneg_right (by linarith) hsum_nn
    calc |-(x - r) * (J ν x) ^ 2 + 2 * r * α * J ν x * Jp ν x + r * α ^ 2 * (Jp ν x) ^ 2|
        ≤ |-(x - r) * (J ν x) ^ 2 + 2 * r * α * J ν x * Jp ν x| + |r * α ^ 2 * (Jp ν x) ^ 2| := abs_add_le _ _
      _ ≤ |-(x - r) * (J ν x) ^ 2| + |2 * r * α * J ν x * Jp ν x| + |r * α ^ 2 * (Jp ν x) ^ 2| := by
          linarith [abs_add_le (-(x - r) * (J ν x) ^ 2) (2 * r * α * J ν x * Jp ν x)]
      _ ≤ ((ν : ℝ) ^ 2 / x + 8) * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by linarith
      _ ≤ ((ν : ℝ) ^ 2 + 8) / x * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) := htot
  have hsplit : Ewkb ν x - x * ((J ν x) ^ 2 + (Jp ν x) ^ 2) =
      (Qwkb ν x * (x * Jp ν x) ^ 2 / r - x * (Jp ν x) ^ 2) +
      (r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 - x * (J ν x) ^ 2) := by
    unfold Ewkb; dsimp [r]; ring
  rw [hsplit]
  have hjp_le : x * (Jp ν x) ^ 2 ≤ x * ((J ν x) ^ 2 + (Jp ν x) ^ 2) := by nlinarith [sq_nonneg (J ν x)]
  have hcoef : (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 + ((ν : ℝ) ^ 2 + 8) / x ≤
      4 * ((ν : ℝ) ^ 2 + 6) / x := by
    have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
    have h1 : (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 ≤ (2 * (ν : ℝ) ^ 2 + 16) / x :=
      div_le_div_of_nonneg_left (by positivity) hx0 hx_le_x2
    have h2 : (2 * (ν : ℝ) ^ 2 + 16) / x + ((ν : ℝ) ^ 2 + 8) / x =
        (3 * (ν : ℝ) ^ 2 + 24) / x := by ring
    have h3 : (3 * (ν : ℝ) ^ 2 + 24) / x ≤ 4 * ((ν : ℝ) ^ 2 + 6) / x :=
      div_le_div_of_nonneg_right (by nlinarith) hx0.le
    linarith
  calc |(Qwkb ν x * (x * Jp ν x) ^ 2 / r - x * (Jp ν x) ^ 2) +
          (r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 - x * (J ν x) ^ 2)|
      ≤ |Qwkb ν x * (x * Jp ν x) ^ 2 / r - x * (Jp ν x) ^ 2| +
        |r * (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 - x * (J ν x) ^ 2| := abs_add_le _ _
    _ ≤ (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) +
        ((ν : ℝ) ^ 2 + 8) / x * (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) := by
        have : 0 ≤ (2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left hjp_le this]
    _ = ((2 * (ν : ℝ) ^ 2 + 16) / x ^ 2 + ((ν : ℝ) ^ 2 + 8) / x) *
        (x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) := by ring
    _ ≤ (4 * ((ν : ℝ) ^ 2 + 6) / x) * (L + 1) :=
        mul_le_mul hcoef hx (by positivity) (by positivity)
    _ = 4 * ((ν : ℝ) ^ 2 + 6) * (L + 1) / x := by ring

lemma Ewkb_tendsto_limit {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L)) (ν : ℕ) (hν : 1 ≤ ν) :
    Tendsto (Ewkb ν) atTop (𝓝 L) := by
  have hxy := energy_Jp_tendsto h0 ν hν
  have hbdd : ∀ᶠ x in atTop, x * ((J ν x) ^ 2 + (Jp ν x) ^ 2) ≤ L + 1 :=
    hxy.eventually (ge_mem_nhds (by linarith))
  have hdiff : Tendsto (fun x => Ewkb ν x - x * ((J ν x) ^ 2 + (Jp ν x) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 4 * ((ν : ℝ) ^ 2 + 6) * (L + 1) / x) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (2 * (ν : ℝ) + 2)] with x hx hx2
      simpa [Real.norm_eq_abs] using Ewkb_sub_bound hx hx2
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
  simpa using hxy.add hdiff

lemma Ewkb_le_of_limit {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L))
    {ν : ℕ} (hν : 1 ≤ ν) {x : ℝ} (hx : (ν : ℝ) < x) : Ewkb ν x ≤ L :=
  ge_of_tendsto (Ewkb_tendsto_limit h0 ν hν)
    (eventually_ge_atTop x |>.mono fun _ hy => Ewkb_mono ν hx (lt_of_lt_of_le hx hy) hy)

lemma integral_poisson_le {ε c a b : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∫ t in a..b, (2 * ε) / ((2 * ε) ^ 2 + (c * t) ^ 2) ≤ Real.pi / c := by
  by_cases hab : a ≤ b
  · have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => (1 / c) * Real.arctan (c * s / (2 * ε)))
          ((2 * ε) / ((2 * ε) ^ 2 + (c * t) ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => c * s / (2 * ε)) (c / (2 * ε)) t := by
        simpa using ((hasDerivAt_id t).const_mul c).div_const (2 * ε)
      have h2 := ((Real.hasDerivAt_arctan (c * t / (2 * ε))).comp t h1).const_mul (1 / c)
      refine h2.congr_deriv ?_
      have h2ε : 2 * ε ≠ 0 := by positivity
      have hden : (2 * ε) ^ 2 + (c * t) ^ 2 ≠ 0 := by positivity
      field_simp [hc.ne', h2ε, hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.div (by fun_prop) fun s => by positivity).intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two (c * b / (2 * ε))
    have h2 := Real.neg_pi_div_two_lt_arctan (c * a / (2 * ε))
    have hsub : Real.arctan (c * b / (2 * ε)) - Real.arctan (c * a / (2 * ε)) ≤ Real.pi := by linarith
    calc (1 / c) * Real.arctan (c * b / (2 * ε)) - (1 / c) * Real.arctan (c * a / (2 * ε))
        = (1 / c) * (Real.arctan (c * b / (2 * ε)) - Real.arctan (c * a / (2 * ε))) := by ring
      _ ≤ (1 / c) * Real.pi := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = Real.pi / c := by ring
  · rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ t in b..a, (2 * ε) / ((2 * ε) ^ 2 + (c * t) ^ 2) :=
      intervalIntegral.integral_nonneg (le_of_not_ge hab) fun _ _ => by positivity
    have hpi : 0 ≤ Real.pi / c := by positivity
    linarith

lemma laplace_bessel_eq {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) =
      (1 / Real.pi ^ 2) * ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
        2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) / ((2 * ε) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  let μX : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ × ℝ → ℝ := fun x p =>
    Real.exp (-2 * ε * x) *
      (Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) +
        Real.cos p.1 * Real.cos p.2 * Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μX.prod (μI.prod μI)) :=
    (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
  have hF_bound : ∀ x : ℝ, ∀ p : ℝ × ℝ, ‖F x p‖ ≤ 2 * Real.exp (-2 * ε * x) := by
    intro x p
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.cos p.1 * Real.cos p.2 * Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul]
      have ha : |Real.cos p.1| * |Real.cos p.2| ≤ 1 :=
        mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      have hb : |Real.sin (x * Real.cos p.1)| * |Real.sin (x * Real.cos p.2)| ≤ 1 :=
        mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
      calc |Real.cos p.1| * |Real.cos p.2| * |Real.sin (x * Real.cos p.1)| * |Real.sin (x * Real.cos p.2)|
          = (|Real.cos p.1| * |Real.cos p.2|) * (|Real.sin (x * Real.cos p.1)| * |Real.sin (x * Real.cos p.2)|) := by ring
        _ ≤ 1 * 1 := mul_le_mul ha hb (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hsum : |Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) +
        Real.cos p.1 * Real.cos p.2 * Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    nlinarith [Real.exp_pos (-2 * ε * x)]
  have hF_int : Integrable (Function.uncurry F) (μX.prod (μI.prod μI)) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => 2 * Real.exp (-2 * ε * q.1)) (μX.prod (μI.prod μI)) := by
      have hx : Integrable (fun x : ℝ => 2 * Real.exp (-2 * ε * x)) μX :=
        (integrableOn_exp_mul_Ioi (show -2 * ε < 0 by linarith) 0).const_mul 2
      have hconst : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μI.prod μI) := by
        have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
        exact integrable_const 1
      simpa using hx.mul_prod hconst
    exact hdom.mono' hF_meas (ae_of_all _ fun q => hF_bound q.1 q.2)
  have hLHS : ∀ x : ℝ, Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) =
      (1 / Real.pi ^ 2) * ∫ p : ℝ × ℝ, F x p ∂(μI.prod μI) := by
    intro x
    rw [J0_integral x, J1_integral x]
    have h0 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)) ^ 2 =
        ∫ p : ℝ × ℝ, Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) ∂(μI.prod μI) := by
      rw [sq, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_prod_mul]
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)) ^ 2 =
        ∫ p : ℝ × ℝ, (Real.cos p.1 * Real.sin (x * Real.cos p.1)) *
          (Real.cos p.2 * Real.sin (x * Real.cos p.2)) ∂(μI.prod μI) := by
      rw [sq, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_prod_mul]
    have hint0 : Integrable (fun p : ℝ × ℝ => Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2)) (μI.prod μI) := by
      have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
      exact (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have hint1 : Integrable (fun p : ℝ × ℝ => (Real.cos p.1 * Real.sin (x * Real.cos p.1)) *
        (Real.cos p.2 * Real.sin (x * Real.cos p.2))) (μI.prod μI) := by
      have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
      exact (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have ha := mul_le_one₀ (Real.abs_cos_le_one p.1) (abs_nonneg _) (Real.abs_sin_le_one (x * Real.cos p.1))
          have hb := mul_le_one₀ (Real.abs_cos_le_one p.2) (abs_nonneg _) (Real.abs_sin_le_one (x * Real.cos p.2))
          exact mul_le_one₀ ha (by positivity) hb)
    have hsum : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)) ^ 2 +
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)) ^ 2 =
        ∫ p : ℝ × ℝ, (Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) +
          Real.cos p.1 * Real.cos p.2 * Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2)) ∂(μI.prod μI) := by
      rw [h0, h1, ← integral_add hint0 hint1]
      congr 1; ext p; ring
    have hmul : ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)) ^ 2 +
        ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)) ^ 2 =
        (1 / Real.pi ^ 2) * ((∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)) ^ 2 +
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)) ^ 2) := by ring
    rw [hmul, hsum]
    dsimp [F]
    rw [integral_const_mul]
    ring
  change ∫ x, Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) ∂μX = _
  simp_rw [hLHS]
  rw [integral_const_mul, integral_integral_swap hF_int]
  congr 1
  have hinner : ∀ p : ℝ × ℝ, ∫ x, F x p ∂μX =
      ((1 + Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 - Real.cos p.2) ^ 2)) +
      ((1 - Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 + Real.cos p.2) ^ 2)) := by
    intro p
    have htrig : ∀ x : ℝ, F x p =
        ((1 + Real.cos p.1 * Real.cos p.2) / 2) * (Real.exp (-(2 * ε) * x) * Real.cos ((Real.cos p.1 - Real.cos p.2) * x)) +
        ((1 - Real.cos p.1 * Real.cos p.2) / 2) * (Real.exp (-(2 * ε) * x) * Real.cos ((Real.cos p.1 + Real.cos p.2) * x)) := by
      intro x
      dsimp [F]
      have hm : Real.cos ((Real.cos p.1 - Real.cos p.2) * x) =
          Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) +
          Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2) := by
        rw [show (Real.cos p.1 - Real.cos p.2) * x = x * Real.cos p.1 - x * Real.cos p.2 by ring]
        exact Real.cos_sub _ _
      have hp : Real.cos ((Real.cos p.1 + Real.cos p.2) * x) =
          Real.cos (x * Real.cos p.1) * Real.cos (x * Real.cos p.2) -
          Real.sin (x * Real.cos p.1) * Real.sin (x * Real.cos p.2) := by
        rw [show (Real.cos p.1 + Real.cos p.2) * x = x * Real.cos p.1 + x * Real.cos p.2 by ring]
        exact Real.cos_add _ _
      rw [hm, hp, show -(2 * ε) * x = -2 * ε * x by ring]
      ring
    have hint_cos : ∀ b : ℝ, Integrable (fun x => Real.exp (-(2 * ε) * x) * Real.cos (b * x)) μX := fun b =>
      (integrableOn_exp_mul_Ioi (show -(2 * ε) < 0 by linarith) 0).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    simp_rw [htrig]
    rw [integral_add ((hint_cos _).const_mul _) ((hint_cos _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_cos (2 * ε) _ (by linarith),
      integral_exp_neg_mul_cos (2 * ε) _ (by linarith)]
  simp_rw [hinner]
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hcont_sub : Continuous (fun p : ℝ × ℝ =>
      ((1 + Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 - Real.cos p.2) ^ 2))) :=
    (by fun_prop : Continuous _).mul (continuous_const.div (by fun_prop) fun _ => by positivity)
  have hcont_add : Continuous (fun p : ℝ × ℝ =>
      ((1 - Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 + Real.cos p.2) ^ 2))) :=
    (by fun_prop : Continuous _).mul (continuous_const.div (by fun_prop) fun _ => by positivity)
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      ((1 + Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 - Real.cos p.2) ^ 2)) +
      ((1 - Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 + Real.cos p.2) ^ 2))) (μI.prod μI) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    have h1 : IntegrableOn (fun p : ℝ × ℝ =>
        ((1 + Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 - Real.cos p.2) ^ 2)) +
        ((1 - Real.cos p.1 * Real.cos p.2) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos p.1 + Real.cos p.2) ^ 2)))
        (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc (0 : ℝ) Real.pi) (volume.prod volume) :=
      ((hcont_sub.add hcont_add).continuousOn.integrableOn_compact hcomp).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simpa only [μI, Measure.prod_restrict] using h1.integrable
  rw [integral_prod _ hint_prod]
  dsimp only [μI]
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1; ext θ₁
  have h1 : IntervalIntegrable (fun θ₂ =>
      ((1 + Real.cos θ₁ * Real.cos θ₂) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2))) volume 0 Real.pi :=
    ((by fun_prop : Continuous _).mul (continuous_const.div (by fun_prop) fun _ => by positivity)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ₂ =>
      ((1 - Real.cos θ₁ * Real.cos θ₂) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2))) volume 0 Real.pi :=
    ((by fun_prop : Continuous _).mul (continuous_const.div (by fun_prop) fun _ => by positivity)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2]
  have hsymm : ∫ θ₂ in (0 : ℝ)..Real.pi,
      ((1 - Real.cos θ₁ * Real.cos θ₂) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2)) =
      ∫ θ₂ in (0 : ℝ)..Real.pi,
      ((1 + Real.cos θ₁ * Real.cos θ₂) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ₂ => ((1 - Real.cos θ₁ * Real.cos θ₂) / 2) * (2 * ε / ((2 * ε) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2)))
      Real.pi (a := 0) (b := Real.pi)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    congr 1; ext θ₂
    rw [Real.cos_pi_sub]
    ring
  rw [hsymm, ← two_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ₂; ring

private lemma integral_sq_poisson_bound {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
      (Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + (4 / 3 + Real.pi / (2 * η)) := by
  have hsq : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h2sq : 2 * Real.sqrt ε ≤ 1 := by
    have : Real.sqrt ε ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  have hcont_inner : ∀ s : ℝ, Continuous fun t : ℝ => (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) :=
    fun s => continuous_const.div (by fun_prop) fun t => by positivity
  have hcont_outer : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)) ?_ 0 1
    exact continuous_const.div (by fun_prop) fun _ => by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_outer.intervalIntegrable 0 (Real.sqrt ε))
    (hcont_outer.intervalIntegrable (Real.sqrt ε) 1)]
  have hpart1 : ∫ s in (0 : ℝ)..Real.sqrt ε, ∫ t in (0 : ℝ)..1,
      (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤ 4 / 3 := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) (Real.sqrt ε),
        ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤ 4 / (3 * Real.sqrt ε) := by
      intro s hs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_inner s).intervalIntegrable 0 (2 * Real.sqrt ε))
        ((hcont_inner s).intervalIntegrable (2 * Real.sqrt ε) 1)]
      have h1a : ∫ t in (0 : ℝ)..(2 * Real.sqrt ε), (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
          1 / Real.sqrt ε := by
        calc ∫ t in (0 : ℝ)..(2 * Real.sqrt ε), (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
            ≤ ∫ _t in (0 : ℝ)..(2 * Real.sqrt ε), 1 / (2 * ε) := by
              refine intervalIntegral.integral_mono_on (by positivity) ((hcont_inner s).intervalIntegrable _ _)
                intervalIntegrable_const fun t _ => ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (s ^ 2 - t ^ 2)]
          _ = (2 * Real.sqrt ε) * (1 / (2 * ε)) := by simp; ring
          _ = 1 / Real.sqrt ε := by
              have : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
              field_simp [hsq_pos.ne', hε.ne']; linarith
      have h1b : ∫ t in (2 * Real.sqrt ε)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
          1 / (3 * Real.sqrt ε) := by
        have hderiv : ∀ t ∈ Set.uIcc (2 * Real.sqrt ε) 1,
            HasDerivAt (fun u => -(8 * ε) / (3 * u ^ 3)) (8 * ε / t ^ 4) t := by
          intro t ht
          have htpos : 0 < t := by
            rw [Set.uIcc_of_le h2sq] at ht; linarith [ht.1]
          have hpow : HasDerivAt (fun u : ℝ => 3 * u ^ 3) (9 * t ^ 2) t := by
            refine ((hasDerivAt_pow 3 t).const_mul 3).congr_deriv ?_; ring
          refine ((hasDerivAt_const t (-(8 * ε))).div hpow (by positivity)).congr_deriv ?_
          field_simp [htpos.ne']; ring
        have hcont4 : ContinuousOn (fun t : ℝ => 8 * ε / t ^ 4) (Set.uIcc (2 * Real.sqrt ε) 1) := by
          refine continuousOn_const.div (by fun_prop) fun t ht => ?_
          rw [Set.uIcc_of_le h2sq] at ht
          have : 0 < t := by linarith [ht.1]
          positivity
        calc ∫ t in (2 * Real.sqrt ε)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
            ≤ ∫ t in (2 * Real.sqrt ε)..1, 8 * ε / t ^ 4 := by
              refine intervalIntegral.integral_mono_on h2sq ((hcont_inner s).intervalIntegrable _ _)
                (hcont4.intervalIntegrable) fun t ht => ?_
              have htpos : 0 < t := by linarith [ht.1]
              have hs2 : s ^ 2 ≤ ε := by
                calc s ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
                  _ = ε := Real.sq_sqrt hε.le
              have ht2 : 4 * ε ≤ t ^ 2 := by
                calc 4 * ε = (2 * Real.sqrt ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]; ring
                  _ ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
              have hdiff : t ^ 2 / 2 ≤ t ^ 2 - s ^ 2 := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq' : (t ^ 2 / 2) ^ 2 ≤ (s ^ 2 - t ^ 2) ^ 2 := by
                rw [show (s ^ 2 - t ^ 2) ^ 2 = (t ^ 2 - s ^ 2) ^ 2 by ring]
                exact pow_le_pow_left₀ (by positivity) hdiff 2
              nlinarith [sq_nonneg (2 * ε)]
          _ = -(8 * ε) / (3 * 1 ^ 3) - -(8 * ε) / (3 * (2 * Real.sqrt ε) ^ 3) :=
              intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont4.intervalIntegrable
          _ ≤ 8 * ε / (3 * (2 * Real.sqrt ε) ^ 3) := by
              have : 0 ≤ 8 * ε / 3 := by positivity
              have heq' : -(8 * ε) / (3 * (1 : ℝ) ^ 3) - -(8 * ε) / (3 * (2 * Real.sqrt ε) ^ 3) =
                  8 * ε / (3 * (2 * Real.sqrt ε) ^ 3) - 8 * ε / 3 := by ring
              linarith
          _ = 1 / (3 * Real.sqrt ε) := by
              have : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
              field_simp [hsq_pos.ne', hε.ne']
              nlinarith
      have hsum_eq : 1 / Real.sqrt ε + 1 / (3 * Real.sqrt ε) = 4 / (3 * Real.sqrt ε) := by
        field_simp [hsq_pos.ne']; ring
      linarith
    calc ∫ s in (0 : ℝ)..Real.sqrt ε, ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
        ≤ ∫ _s in (0 : ℝ)..Real.sqrt ε, 4 / (3 * Real.sqrt ε) :=
          intervalIntegral.integral_mono_on hsq_pos.le (hcont_outer.intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = Real.sqrt ε * (4 / (3 * Real.sqrt ε)) := by simp; ring
      _ = 4 / 3 := by field_simp [hsq_pos.ne']
  have hpart2 : ∫ s in Real.sqrt ε..1, ∫ t in (0 : ℝ)..1,
      (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
      (Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + Real.pi / (2 * η) := by
    have hpt : ∀ s ∈ Set.Icc (Real.sqrt ε) 1,
        ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
          2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) + Real.pi / (2 * (1 - η) * s) := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hsq_pos hs.1
      have h1m : 0 < 1 - η := by linarith
      have hcut0 : 0 ≤ (1 - η) * s := by positivity
      have hcut1 : (1 - η) * s ≤ 1 := by nlinarith [hs.2]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_inner s).intervalIntegrable 0 ((1 - η) * s))
        ((hcont_inner s).intervalIntegrable ((1 - η) * s) 1)]
      have h2a : ∫ t in (0 : ℝ)..((1 - η) * s), (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
          2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) := by
        calc ∫ t in (0 : ℝ)..((1 - η) * s), (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
            ≤ ∫ _t in (0 : ℝ)..((1 - η) * s), (2 * ε) / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) := by
              refine intervalIntegral.integral_mono_on hcut0 ((hcont_inner s).intervalIntegrable _ _)
                intervalIntegrable_const fun t ht => ?_
              have ht2 : t ^ 2 ≤ ((1 - η) * s) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
              have hdiff : η * s ^ 2 ≤ s ^ 2 - t ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg η]
              gcongr
          _ = ((1 - η) * s) * ((2 * ε) / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2)) := by simp; ring
          _ ≤ s * ((2 * ε) / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2)) := by
              gcongr; nlinarith
          _ = 2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) := by ring
      have h2b : ∫ t in ((1 - η) * s)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
          Real.pi / (2 * (1 - η) * s) := by
        have hcomp : ∫ t in ((1 - η) * s)..1,
            ((2 * ε) / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2)) * (2 * t) =
            ∫ w in (((1 - η) * s) ^ 2 - s ^ 2)..(1 ^ 2 - s ^ 2), (2 * ε) / ((2 * ε) ^ 2 + w ^ 2) := by
          have := intervalIntegral.integral_comp_mul_deriv
            (f := fun t : ℝ => t ^ 2 - s ^ 2) (f' := fun t : ℝ => 2 * t)
            (g := fun w : ℝ => (2 * ε) / ((2 * ε) ^ 2 + w ^ 2))
            (a := (1 - η) * s) (b := 1)
            (fun t _ => by simpa using (hasDerivAt_pow 2 t).sub_const (s ^ 2))
            (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn
            (continuous_const.div (by fun_prop) fun _ => by positivity)
          simpa [mul_comm] using this
        have hle_int : ∫ t in ((1 - η) * s)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2) ≤
            (1 / (2 * (1 - η) * s)) * ∫ t in ((1 - η) * s)..1,
              ((2 * ε) / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2)) * (2 * t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hcut1 ((hcont_inner s).intervalIntegrable _ _)
            (((continuous_const.div (by fun_prop) fun _ => by positivity).mul (by fun_prop)).const_mul _ |>.intervalIntegrable _ _)
            fun t ht => ?_
          rw [show (s ^ 2 - t ^ 2) ^ 2 = (t ^ 2 - s ^ 2) ^ 2 by ring]
          have hcoef : 1 ≤ (1 / (2 * (1 - η) * s)) * (2 * t) := by
            rw [one_div_mul_eq_div, one_le_div (by positivity)]
            linarith [ht.1]
          calc (2 * ε) / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2)
              = 1 * ((2 * ε) / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2)) := (one_mul _).symm
            _ ≤ ((1 / (2 * (1 - η) * s)) * (2 * t)) * ((2 * ε) / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2)) := by
                exact mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = 1 / (2 * (1 - η) * s) * (2 * ε / ((2 * ε) ^ 2 + (t ^ 2 - s ^ 2) ^ 2) * (2 * t)) := by ring
        calc ∫ t in ((1 - η) * s)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
            ≤ (1 / (2 * (1 - η) * s)) * ∫ w in (((1 - η) * s) ^ 2 - s ^ 2)..(1 ^ 2 - s ^ 2),
                (2 * ε) / ((2 * ε) ^ 2 + w ^ 2) := by rw [← hcomp]; exact hle_int
          _ ≤ (1 / (2 * (1 - η) * s)) * (Real.pi / 1) := by
              gcongr
              simpa using integral_poisson_le (ε := ε) (c := 1) hε zero_lt_one
                (a := ((1 - η) * s) ^ 2 - s ^ 2) (b := 1 - s ^ 2)
          _ = Real.pi / (2 * (1 - η) * s) := by ring
      linarith
    have hint_a : IntervalIntegrable (fun s : ℝ => 2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2)) volume (Real.sqrt ε) 1 :=
      ((by fun_prop : Continuous _).div (by fun_prop) fun _ => by positivity).intervalIntegrable _ _
    have hint_b : IntervalIntegrable (fun s : ℝ => Real.pi / (2 * (1 - η) * s)) volume (Real.sqrt ε) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le hsq] at hs
      have : 0 < s := lt_of_lt_of_le hsq_pos hs.1
      have : 0 < 1 - η := by linarith
      positivity
    have hint_a_le : ∫ s in Real.sqrt ε..1, 2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) ≤
        Real.pi / (2 * η) := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s)
        (g := fun u : ℝ => (2 * ε) / ((2 * ε) ^ 2 + (η * u) ^ 2))
        (a := Real.sqrt ε) (b := 1)
        (fun s _ => by simpa using hasDerivAt_pow 2 s)
        (by fun_prop : Continuous fun s : ℝ => 2 * s).continuousOn
        (continuous_const.div (by fun_prop) fun _ => by positivity)
      have heq : ∫ s in Real.sqrt ε..1, 2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) =
          (1 / 2) * ∫ u in (Real.sqrt ε) ^ 2..(1 : ℝ) ^ 2, (2 * ε) / ((2 * ε) ^ 2 + (η * u) ^ 2) := by
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        congr 1; ext s; dsimp only [Function.comp_apply]; ring
      rw [heq]
      calc (1 / 2) * ∫ u in (Real.sqrt ε) ^ 2..(1 : ℝ) ^ 2, (2 * ε) / ((2 * ε) ^ 2 + (η * u) ^ 2)
          ≤ (1 / 2) * (Real.pi / η) := by
            gcongr; exact integral_poisson_le hε hη0
        _ = Real.pi / (2 * η) := by ring
    have hint_b_eq : ∫ s in Real.sqrt ε..1, Real.pi / (2 * (1 - η) * s) =
        (Real.pi / (4 * (1 - η))) * Real.log (1 / ε) := by
      have heq : (fun s : ℝ => Real.pi / (2 * (1 - η) * s)) =
          fun s => (Real.pi / (2 * (1 - η))) * s⁻¹ := by
        ext s; rw [← div_div, div_eq_mul_inv]
      rw [heq, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hsq_pos zero_lt_one,
        Real.log_div one_ne_zero hsq_pos.ne', Real.log_div one_ne_zero hε.ne',
        Real.log_one, Real.log_sqrt hε.le]
      have h1m : 1 - η ≠ 0 := by linarith
      field_simp [h1m]
      ring
    calc ∫ s in Real.sqrt ε..1, ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
        ≤ ∫ s in Real.sqrt ε..1, (2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2) +
            Real.pi / (2 * (1 - η) * s)) :=
          intervalIntegral.integral_mono_on hsq (hcont_outer.intervalIntegrable _ _)
            (hint_a.add hint_b) hpt
      _ = (∫ s in Real.sqrt ε..1, 2 * ε * s / ((2 * ε) ^ 2 + (η * s ^ 2) ^ 2)) +
          (∫ s in Real.sqrt ε..1, Real.pi / (2 * (1 - η) * s)) :=
          intervalIntegral.integral_add hint_a hint_b
      _ ≤ Real.pi / (2 * η) + (Real.pi / (4 * (1 - η))) * Real.log (1 / ε) := by
          linarith [hint_a_le, hint_b_eq]
      _ = (Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + Real.pi / (2 * η) := by ring
  linarith

private noncomputable def laplaceK (ε θ₁ θ₂ : ℝ) : ℝ :=
  2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) / ((2 * ε) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2)

private lemma laplaceK_cont {ε : ℝ} (hε : 0 < ε) :
    Continuous (Function.uncurry (laplaceK ε)) :=
  (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * ε * (1 + Real.cos p.1 * Real.cos p.2)).div
    (by fun_prop) fun _ => by positivity

private lemma laplaceK_inner_cont {ε : ℝ} (hε : 0 < ε) (θ₁ : ℝ) :
    Continuous (laplaceK ε θ₁) :=
  (by fun_prop : Continuous fun θ₂ : ℝ => 2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂)).div
    (by fun_prop) fun _ => by positivity

private lemma laplaceK_outer_cont {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    Continuous fun θ₁ => ∫ θ₂ in a..b, laplaceK ε θ₁ θ₂ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (laplaceK_cont hε) a b

private lemma laplaceK_fold {ε : ℝ} (hε : 0 < ε) :
    ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi, laplaceK ε θ₁ θ₂ =
      2 * ((∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
           (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂))) := by
  have hinner_fold : ∀ θ₁ : ℝ, ∫ θ₂ in (0 : ℝ)..Real.pi, laplaceK ε θ₁ θ₂ =
      (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
      (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)) := by
    intro θ₁
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((laplaceK_inner_cont hε θ₁).intervalIntegrable 0 (Real.pi / 2))
      ((laplaceK_inner_cont hε θ₁).intervalIntegrable (Real.pi / 2) Real.pi)]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (laplaceK ε θ₁) Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    exact hsub.symm
  simp_rw [hinner_fold]
  have hc1 := laplaceK_outer_cont hε 0 (Real.pi / 2)
  have hc2 : Continuous fun θ₁ => ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ₁ θ₂ => laplaceK ε θ₁ (Real.pi - θ₂))
      ((laplaceK_cont hε).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))) 0 (Real.pi / 2)
  have hadd_cont : Continuous fun θ₁ =>
      (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
      (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)) := hc1.add hc2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hadd_cont.intervalIntegrable 0 (Real.pi / 2))
    (hadd_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hsymm : ∫ θ₁ in (Real.pi / 2)..Real.pi,
      ((∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
       (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂))) =
      ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
      ((∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
       (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂))) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ₁ => (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
        (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)))
      Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub]
    congr 1; ext θ₁
    have hK_pi : ∀ a b, laplaceK ε (Real.pi - a) b = laplaceK ε a (Real.pi - b) := by
      intro a b; dsimp [laplaceK]; rw [Real.cos_pi_sub, Real.cos_pi_sub]; congr 1 <;> ring
    have hK_pi2 : ∀ a b, laplaceK ε (Real.pi - a) (Real.pi - b) = laplaceK ε a b := by
      intro a b; dsimp [laplaceK]; rw [Real.cos_pi_sub, Real.cos_pi_sub]; congr 1 <;> ring
    simp_rw [hK_pi2, hK_pi]
    ring
  rw [hsymm, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  ring

private lemma laplaceK_opp_bound {ε : ℝ} (hε : 0 < ε) :
    ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂) ≤
      Real.pi ^ 3 / 4 := by
  have hpi2 : 0 ≤ Real.pi / 2 := by positivity
  have hc_opp : Continuous fun θ₁ => ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ₁ θ₂ => laplaceK ε θ₁ (Real.pi - θ₂))
      ((laplaceK_cont hε).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))) 0 (Real.pi / 2)
  have hpt : ∀ θ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂) ≤ Real.pi ^ 2 / 2 := by
    intro θ₁ hθ₁
    have h1 : ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂) ≤
        ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), (2 * ε) / ((2 * ε) ^ 2 + ((2 / Real.pi) * (Real.pi / 2 - θ₂)) ^ 2) := by
      refine intervalIntegral.integral_mono_on hpi2
        ((laplaceK_inner_cont hε θ₁).comp (continuous_const.sub continuous_id) |>.intervalIntegrable _ _)
        ((continuous_const.div (by fun_prop) fun _ => by positivity).intervalIntegrable _ _) fun θ₂ hθ₂ => ?_
      dsimp [laplaceK]
      rw [Real.cos_pi_sub, sub_neg_eq_add]
      have hc1 : 0 ≤ Real.cos θ₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₁.1], hθ₁.2⟩
      have hc2 : 0 ≤ Real.cos θ₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₂.1], hθ₂.2⟩
      have hsin_lb : (2 / Real.pi) * (Real.pi / 2 - θ₂) ≤ Real.cos θ₂ := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.mul_le_sin (by linarith [hθ₂.2]) (by linarith [hθ₂.1])
      have hnum : 2 * ε * (1 + Real.cos θ₁ * -Real.cos θ₂) ≤ 2 * ε := by
        have : 0 ≤ Real.cos θ₁ * Real.cos θ₂ := mul_nonneg hc1 hc2
        nlinarith
      have hden : (2 * ε) ^ 2 + ((2 / Real.pi) * (Real.pi / 2 - θ₂)) ^ 2 ≤
          (2 * ε) ^ 2 + (Real.cos θ₁ + Real.cos θ₂) ^ 2 := by
        have h0 : 0 ≤ (2 / Real.pi) * (Real.pi / 2 - θ₂) := mul_nonneg (by positivity) (by linarith [hθ₂.2])
        have : (2 / Real.pi) * (Real.pi / 2 - θ₂) ≤ Real.cos θ₁ + Real.cos θ₂ := by linarith
        gcongr
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t => (2 * ε) / ((2 * ε) ^ 2 + ((2 / Real.pi) * t) ^ 2)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hsub
    calc ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)
        ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), (2 * ε) / ((2 * ε) ^ 2 + ((2 / Real.pi) * t) ^ 2) := by
          rw [← hsub]; exact h1
      _ ≤ Real.pi / (2 / Real.pi) := integral_poisson_le hε (by positivity)
      _ = Real.pi ^ 2 / 2 := by field_simp [Real.pi_pos.ne']
  calc ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)
      ≤ ∫ _θ₁ in (0 : ℝ)..(Real.pi / 2), Real.pi ^ 2 / 2 :=
        intervalIntegral.integral_mono_on hpi2 (hc_opp.intervalIntegrable _ _) intervalIntegrable_const hpt
    _ = Real.pi ^ 3 / 4 := by simp; ring

private lemma laplaceK_A_bound {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 8) :
    ∫ θ₁ in δ..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤
      Real.pi ^ 3 / (2 * Real.sin (δ / 2)) := by
  have hpi2 : 0 ≤ Real.pi / 2 := by positivity
  have hsinδ2_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set c : ℝ := 2 * Real.sin (δ / 2) / Real.pi
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ θ₁ ∈ Set.Icc δ (Real.pi / 2),
      ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤ 2 * (Real.pi / c) := by
    intro θ₁ hθ₁
    have h1 : ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤
        2 * ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), (2 * ε) / ((2 * ε) ^ 2 + (c * (θ₂ - θ₁)) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpi2 ((laplaceK_inner_cont hε θ₁).intervalIntegrable _ _)
        ((continuous_const.div (by fun_prop) fun _ => by positivity).const_mul 2 |>.intervalIntegrable _ _)
        fun θ₂ hθ₂ => ?_
      dsimp [laplaceK]
      have hnum : 2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) ≤ 2 * (2 * ε) := by
        have : Real.cos θ₁ * Real.cos θ₂ ≤ 1 := by
          have := mul_le_one₀ (Real.abs_cos_le_one θ₁) (abs_nonneg _) (Real.abs_cos_le_one θ₂)
          rw [← abs_mul] at this; exact le_trans (le_abs_self _) this
        nlinarith
      have hcos_diff : c * |θ₂ - θ₁| ≤ |Real.cos θ₁ - Real.cos θ₂| := by
        rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs1 : Real.sin (δ / 2) ≤ Real.sin ((θ₁ + θ₂) / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hδ0]) (by linarith [hθ₁.2, hθ₂.2])
            (by linarith [hθ₁.1, hθ₂.1])
        have hs2 : (2 / Real.pi) * (|θ₂ - θ₁| / 2) ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
          have hle : |θ₂ - θ₁| / 2 ≤ Real.pi / 2 := by
            have : |θ₂ - θ₁| ≤ Real.pi := by
              rw [abs_sub_le_iff]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
            linarith
          have hsin := Real.mul_le_sin (by positivity) hle
          have habs_sin : Real.sin (|θ₂ - θ₁| / 2) = |Real.sin ((θ₁ - θ₂) / 2)| := by
            rcases le_total θ₁ θ₂ with h | h
            · rw [abs_of_nonneg (sub_nonneg.mpr h), show (θ₁ - θ₂) / 2 = -((θ₂ - θ₁) / 2) by ring,
                Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ₁.1, hθ₂.2]))]
            · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
                abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ₁.2, hθ₂.1]))]
          linarith
        have hs1_abs : Real.sin (δ / 2) ≤ |Real.sin ((θ₁ + θ₂) / 2)| := hs1.trans (le_abs_self _)
        have hmul := mul_le_mul hs1_abs hs2 (by positivity) (abs_nonneg _)
        calc c * |θ₂ - θ₁| = 2 * (Real.sin (δ / 2) * (2 / Real.pi * (|θ₂ - θ₁| / 2))) := by dsimp [c]; ring
          _ ≤ 2 * (|Real.sin ((θ₁ + θ₂) / 2)| * |Real.sin ((θ₁ - θ₂) / 2)|) := by linarith
          _ = 2 * |Real.sin ((θ₁ + θ₂) / 2)| * |Real.sin ((θ₁ - θ₂) / 2)| := by ring
      have hsq : (c * (θ₂ - θ₁)) ^ 2 ≤ (Real.cos θ₁ - Real.cos θ₂) ^ 2 := by
        have : |c * (θ₂ - θ₁)| ≤ |Real.cos θ₁ - Real.cos θ₂| := by
          rw [abs_mul, abs_of_pos hc_pos]; exact hcos_diff
        nlinarith [sq_abs (c * (θ₂ - θ₁)), sq_abs (Real.cos θ₁ - Real.cos θ₂), abs_nonneg (c * (θ₂ - θ₁))]
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) hnum (by positivity) (add_le_add_right hsq ((2 * ε) ^ 2))
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun t => (2 * ε) / ((2 * ε) ^ 2 + (c * t) ^ 2)) θ₁ (a := 0) (b := Real.pi / 2)
    calc ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂
        ≤ 2 * ∫ t in (0 - θ₁)..(Real.pi / 2 - θ₁), (2 * ε) / ((2 * ε) ^ 2 + (c * t) ^ 2) := by
          rw [← hcomp]; exact h1
      _ ≤ 2 * (Real.pi / c) := by gcongr; exact integral_poisson_le hε hc_pos
  calc ∫ θ₁ in δ..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂
      ≤ ∫ _θ₁ in δ..(Real.pi / 2), 2 * (Real.pi / c) :=
        intervalIntegral.integral_mono_on (by linarith) ((laplaceK_outer_cont hε 0 (Real.pi / 2)).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = (Real.pi / 2 - δ) * (2 * (Real.pi / c)) := by simp; ring
    _ ≤ (Real.pi / 2) * (2 * (Real.pi / c)) := by gcongr; linarith
    _ = Real.pi ^ 3 / (2 * Real.sin (δ / 2)) := by dsimp [c]; field_simp [hsinδ2_pos.ne', Real.pi_pos.ne']

private lemma laplaceK_B_bound {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 8) :
    ∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (2 * δ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤
      Real.pi ^ 2 / (Real.cos δ - Real.cos (2 * δ)) ^ 2 := by
  have h2δ : 2 * δ ≤ Real.pi / 2 := by linarith
  have hcos_gap : 0 < Real.cos δ - Real.cos (2 * δ) := by
    have := Real.strictAntiOn_cos (show δ ∈ Set.Icc 0 Real.pi from ⟨hδ0.le, by linarith⟩)
      (show 2 * δ ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩) (by linarith)
    linarith
  have hpt : ∀ θ₁ ∈ Set.Icc (0 : ℝ) δ,
      ∫ θ₂ in (2 * δ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤ Real.pi / (Real.cos δ - Real.cos (2 * δ)) ^ 2 := by
    intro θ₁ hθ₁
    calc ∫ θ₂ in (2 * δ)..(Real.pi / 2), laplaceK ε θ₁ θ₂
        ≤ ∫ _θ₂ in (2 * δ)..(Real.pi / 2), 1 / (Real.cos δ - Real.cos (2 * δ)) ^ 2 := by
          refine intervalIntegral.integral_mono_on h2δ ((laplaceK_inner_cont hε θ₁).intervalIntegrable _ _)
            intervalIntegrable_const fun θ₂ hθ₂ => ?_
          dsimp [laplaceK]
          have hnum : 2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) ≤ 1 := by
            have : Real.cos θ₁ * Real.cos θ₂ ≤ 1 := by
              have := mul_le_one₀ (Real.abs_cos_le_one θ₁) (abs_nonneg _) (Real.abs_cos_le_one θ₂)
              rw [← abs_mul] at this; exact le_trans (le_abs_self _) this
            nlinarith
          have hc1 : Real.cos δ ≤ Real.cos θ₁ :=
            Real.antitoneOn_cos ⟨hθ₁.1, by linarith [hθ₁.2]⟩ ⟨hδ0.le, by linarith⟩ hθ₁.2
          have hc2 : Real.cos θ₂ ≤ Real.cos (2 * δ) :=
            Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ hθ₂.1
          have hsq : (Real.cos δ - Real.cos (2 * δ)) ^ 2 ≤ (Real.cos θ₁ - Real.cos θ₂) ^ 2 :=
            pow_le_pow_left₀ hcos_gap.le (by linarith) 2
          exact div_le_div₀ (by norm_num) hnum (by positivity) (by linarith [sq_nonneg (2 * ε)])
      _ = (Real.pi / 2 - 2 * δ) * (1 / (Real.cos δ - Real.cos (2 * δ)) ^ 2) := by simp
      _ ≤ Real.pi * (1 / (Real.cos δ - Real.cos (2 * δ)) ^ 2) := by gcongr; linarith
      _ = Real.pi / (Real.cos δ - Real.cos (2 * δ)) ^ 2 := by ring
  calc ∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (2 * δ)..(Real.pi / 2), laplaceK ε θ₁ θ₂
      ≤ ∫ _θ₁ in (0 : ℝ)..δ, Real.pi / (Real.cos δ - Real.cos (2 * δ)) ^ 2 :=
        intervalIntegral.integral_mono_on hδ0.le ((laplaceK_outer_cont hε (2 * δ) (Real.pi / 2)).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = δ * (Real.pi / (Real.cos δ - Real.cos (2 * δ)) ^ 2) := by simp; ring
    _ ≤ Real.pi * (Real.pi / (Real.cos δ - Real.cos (2 * δ)) ^ 2) := by gcongr; linarith
    _ = Real.pi ^ 2 / (Real.cos δ - Real.cos (2 * δ)) ^ 2 := by ring

private lemma laplaceK_C_bound {ε δ η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 8) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂ ≤
      (4 / (Real.cos δ) ^ 2) * ((Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + (4 / 3 + Real.pi / (2 * η))) := by
  have hcosδ_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun θ => Real.sqrt 2 * Real.sin (θ / 2)
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (Real.sqrt 2 / 2 * Real.cos (θ / 2)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    refine (((Real.hasDerivAt_sin (θ / 2)).comp θ h1).const_mul (Real.sqrt 2)).congr_deriv ?_
    ring
  have hφ_sq : ∀ θ : ℝ, 1 - Real.cos θ = (φ θ) ^ 2 := by
    intro θ
    dsimp [φ]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hφ_le1 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * δ), φ θ ≤ 1 := by
    intro θ hθ
    have h1 : (φ θ) ^ 2 ≤ 1 := by
      rw [← hφ_sq θ]
      have : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      linarith
    nlinarith [sq_nonneg (φ θ - 1)]
  have hφ_nn : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * δ), 0 ≤ φ θ := fun θ hθ =>
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hφ_cos : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * δ), Real.cos δ ≤ Real.cos (θ / 2) := fun θ hθ =>
    Real.antitoneOn_cos ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨hδ0.le, by linarith⟩ (by linarith [hθ.2])
  have hinner_C : ∀ θ₁ ∈ Set.Icc (0 : ℝ) δ,
      ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂ ≤
        (2 * Real.sqrt 2 / Real.cos δ) * ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) := by
    intro θ₁ hθ₁
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := φ) (f' := fun θ => Real.sqrt 2 / 2 * Real.cos (θ / 2))
      (g := fun t => (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2))
      (a := 0) (b := 2 * δ)
      (fun θ _ => hφ_deriv θ)
      (by fun_prop : Continuous fun θ => Real.sqrt 2 / 2 * Real.cos (θ / 2)).continuousOn
      (continuous_const.div (by fun_prop) fun _ => by positivity)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hle1 : ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂ ≤
        (2 * Real.sqrt 2 / Real.cos δ) * ∫ θ₂ in (0 : ℝ)..(2 * δ),
          ((2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2)) * (Real.sqrt 2 / 2 * Real.cos (θ₂ / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) ((laplaceK_inner_cont hε θ₁).intervalIntegrable _ _)
        (((continuous_const.div (by fun_prop) fun _ => by positivity).mul (by fun_prop)).const_mul _ |>.intervalIntegrable _ _)
        fun θ₂ hθ₂ => ?_
      dsimp [laplaceK]
      have hdiff_eq : (Real.cos θ₁ - Real.cos θ₂) ^ 2 = ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2 := by
        have h1 := hφ_sq θ₁; have h2 := hφ_sq θ₂; nlinarith
      rw [hdiff_eq]
      have hnum : 1 + Real.cos θ₁ * Real.cos θ₂ ≤ 2 := by
        have := mul_le_one₀ (Real.abs_cos_le_one θ₁) (abs_nonneg _) (Real.abs_cos_le_one θ₂)
        rw [← abs_mul] at this; linarith [le_trans (le_abs_self _) this]
      have hcoef : 2 ≤ (2 * Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₂ / 2)) := by
        have hc := hφ_cos θ₂ hθ₂
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have heq : (2 * Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₂ / 2)) =
            2 * (Real.cos (θ₂ / 2) / Real.cos δ) := by
          field_simp [hcosδ_pos.ne']; nlinarith
        rw [heq]
        have : 1 ≤ Real.cos (θ₂ / 2) / Real.cos δ := (one_le_div hcosδ_pos).mpr hc
        linarith
      have hfac_nn : 0 ≤ (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2) := by positivity
      calc 2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2)
          = (1 + Real.cos θ₁ * Real.cos θ₂) * ((2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2)) := by ring
        _ ≤ 2 * ((2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right hnum hfac_nn
        _ ≤ ((2 * Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₂ / 2))) *
              ((2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - (φ θ₂) ^ 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoef hfac_nn
        _ = _ := by ring
    have hφ2δ_le : φ (2 * δ) ≤ 1 := hφ_le1 (2 * δ) ⟨by linarith, le_rfl⟩
    have hext : ∫ t in (0 : ℝ)..(φ (2 * δ)), (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) := by
      have hc : Continuous fun t : ℝ => (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) :=
        continuous_const.div (by fun_prop) fun _ => by positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (φ (2 * δ))) (hc.intervalIntegrable (φ (2 * δ)) 1)]
      have hnn : 0 ≤ ∫ t in (φ (2 * δ))..1, (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) :=
        intervalIntegral.integral_nonneg hφ2δ_le fun _ _ => by positivity
      linarith
    rw [hφ0] at hcomp
    calc ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂
        ≤ (2 * Real.sqrt 2 / Real.cos δ) * ∫ t in (0 : ℝ)..(φ (2 * δ)),
            (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) := by
          rw [← hcomp]
          simpa [mul_comm] using hle1
      _ ≤ (2 * Real.sqrt 2 / Real.cos δ) * ∫ t in (0 : ℝ)..1,
            (2 * ε) / ((2 * ε) ^ 2 + ((φ θ₁) ^ 2 - t ^ 2) ^ 2) := by gcongr
  let G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, (2 * ε) / ((2 * ε) ^ 2 + (s ^ 2 - t ^ 2) ^ 2)
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.div (by fun_prop) fun _ => by positivity) 0 1
  have hG_nn : ∀ s, 0 ≤ G s := fun s =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hcomp_outer := intervalIntegral.integral_comp_mul_deriv
    (f := φ) (f' := fun θ => Real.sqrt 2 / 2 * Real.cos (θ / 2)) (g := G) (a := 0) (b := δ)
    (fun θ _ => hφ_deriv θ)
    (by fun_prop : Continuous fun θ => Real.sqrt 2 / 2 * Real.cos (θ / 2)).continuousOn hG_cont
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφδ_le : φ δ ≤ 1 := hφ_le1 δ ⟨hδ0.le, by linarith⟩
  have houter_le : ∫ θ₁ in (0 : ℝ)..δ, G (φ θ₁) ≤ (Real.sqrt 2 / Real.cos δ) * ∫ s in (0 : ℝ)..1, G s := by
    have h1 : ∫ θ₁ in (0 : ℝ)..δ, G (φ θ₁) ≤
        (Real.sqrt 2 / Real.cos δ) * ∫ θ₁ in (0 : ℝ)..δ, G (φ θ₁) * (Real.sqrt 2 / 2 * Real.cos (θ₁ / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ0.le
        ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)
        (((hG_cont.comp (by fun_prop)).mul (by fun_prop)).const_mul _ |>.intervalIntegrable _ _)
        fun θ₁ hθ₁ => ?_
      have hcoef : 1 ≤ (Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₁ / 2)) := by
        have hc := hφ_cos θ₁ ⟨hθ₁.1, by linarith [hθ₁.2]⟩
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have heq : (Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₁ / 2)) =
            Real.cos (θ₁ / 2) / Real.cos δ := by field_simp [hcosδ_pos.ne']; nlinarith
        rw [heq]; exact (one_le_div hcosδ_pos).mpr hc
      calc G (φ θ₁) = 1 * G (φ θ₁) := (one_mul _).symm
        _ ≤ ((Real.sqrt 2 / Real.cos δ) * (Real.sqrt 2 / 2 * Real.cos (θ₁ / 2))) * G (φ θ₁) :=
            mul_le_mul_of_nonneg_right hcoef (hG_nn _)
        _ = _ := by ring
    have hext : ∫ s in (0 : ℝ)..(φ δ), G s ≤ ∫ s in (0 : ℝ)..1, G s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable 0 (φ δ)) (hG_cont.intervalIntegrable (φ δ) 1)]
      have hnn : 0 ≤ ∫ s in (φ δ)..1, G s := intervalIntegral.integral_nonneg hφδ_le fun s _ => hG_nn s
      linarith
    rw [hφ0] at hcomp_outer
    calc ∫ θ₁ in (0 : ℝ)..δ, G (φ θ₁)
        ≤ (Real.sqrt 2 / Real.cos δ) * ∫ s in (0 : ℝ)..(φ δ), G s := by
          rw [← hcomp_outer]; simpa [mul_comm] using h1
      _ ≤ (Real.sqrt 2 / Real.cos δ) * ∫ s in (0 : ℝ)..1, G s := by gcongr
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc ∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂
      ≤ ∫ θ₁ in (0 : ℝ)..δ, (2 * Real.sqrt 2 / Real.cos δ) * G (φ θ₁) :=
        intervalIntegral.integral_mono_on hδ0.le ((laplaceK_outer_cont hε 0 (2 * δ)).intervalIntegrable _ _)
          ((hG_cont.comp (by fun_prop)).const_mul _ |>.intervalIntegrable _ _) hinner_C
    _ = (2 * Real.sqrt 2 / Real.cos δ) * ∫ θ₁ in (0 : ℝ)..δ, G (φ θ₁) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt 2 / Real.cos δ) * ((Real.sqrt 2 / Real.cos δ) * ∫ s in (0 : ℝ)..1, G s) := by gcongr
    _ = (4 / (Real.cos δ) ^ 2) * ∫ s in (0 : ℝ)..1, G s := by
        field_simp [hcosδ_pos.ne']; rw [hsq2]; ring
    _ ≤ (4 / (Real.cos δ) ^ 2) * ((Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + (4 / 3 + Real.pi / (2 * η))) := by
        gcongr; exact integral_sq_poisson_bound hε hε1 hη0 hη1

private lemma laplace_upper_bound {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 8)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      (1 / Real.pi ^ 2) * ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi,
        2 * ε * (1 + Real.cos θ₁ * Real.cos θ₂) / ((2 * ε) ^ 2 + (Real.cos θ₁ - Real.cos θ₂) ^ 2) ≤
      (2 / (Real.pi * (Real.cos δ) ^ 2 * (1 - η))) * Real.log (1 / ε) + C := by
  have hcosδ_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set C_opp : ℝ := Real.pi ^ 3 / 4
  set C_A : ℝ := Real.pi ^ 3 / (2 * Real.sin (δ / 2))
  set C_B : ℝ := Real.pi ^ 2 / (Real.cos δ - Real.cos (2 * δ)) ^ 2
  set C_C : ℝ := (4 / (Real.cos δ) ^ 2) * (4 / 3 + Real.pi / (2 * η))
  refine ⟨(2 / Real.pi ^ 2) * (C_opp + C_A + C_B + C_C), fun ε hε hε1 => ?_⟩
  change (1 / Real.pi ^ 2) * ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ θ₂ in (0 : ℝ)..Real.pi, laplaceK ε θ₁ θ₂ ≤ _
  rw [laplaceK_fold hε]
  have h_opp := laplaceK_opp_bound hε
  have h_A := laplaceK_A_bound hε hδ0 hδ1
  have h_B := laplaceK_B_bound hε hε1 hδ0 hδ1
  have h_C := laplaceK_C_bound hε hε1 hδ0 hδ1 hη0 hη1
  have h_same : ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ ≤
      C_A + C_B + (4 / (Real.cos δ) ^ 2) * ((Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + (4 / 3 + Real.pi / (2 * η))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((laplaceK_outer_cont hε 0 (Real.pi / 2)).intervalIntegrable 0 δ)
      ((laplaceK_outer_cont hε 0 (Real.pi / 2)).intervalIntegrable δ (Real.pi / 2))]
    have hsplit_δ : ∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂ =
        (∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (0 : ℝ)..(2 * δ), laplaceK ε θ₁ θ₂) +
        (∫ θ₁ in (0 : ℝ)..δ, ∫ θ₂ in (2 * δ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) := by
      rw [← intervalIntegral.integral_add
        ((laplaceK_outer_cont hε 0 (2 * δ)).intervalIntegrable 0 δ)
        ((laplaceK_outer_cont hε (2 * δ) (Real.pi / 2)).intervalIntegrable 0 δ)]
      congr 1; ext θ₁
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((laplaceK_inner_cont hε θ₁).intervalIntegrable 0 (2 * δ))
        ((laplaceK_inner_cont hε θ₁).intervalIntegrable (2 * δ) (Real.pi / 2))).symm
    rw [hsplit_δ]
    linarith [h_A, h_B, h_C]
  have hcomb : (1 / Real.pi ^ 2) * (2 * ((∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ θ₂) +
      (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), laplaceK ε θ₁ (Real.pi - θ₂)))) ≤
      (1 / Real.pi ^ 2) * (2 * ((C_A + C_B + (4 / (Real.cos δ) ^ 2) *
        ((Real.pi / (4 * (1 - η))) * Real.log (1 / ε) + (4 / 3 + Real.pi / (2 * η)))) + C_opp)) := by
    gcongr
  refine hcomb.trans_eq ?_
  dsimp [C_C]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1m : 1 - η ≠ 0 := by linarith
  field_simp [hpi, hcosδ_pos.ne', h1m]
  ring

lemma energy_limit_le_two_div_pi {L : ℝ}
    (h0 : Tendsto (fun x => x * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) atTop (𝓝 L)) :
    L ≤ 2 / Real.pi := by
  by_contra hgt
  push Not at hgt
  -- Pick L' with 2/π < L' < L, then small δ, η so 2 / (π cos²δ (1-η)) < L' * exp(-δ)
  set L' := (2 / Real.pi + L) / 2
  have hL'_lt : L' < L := by dsimp [L']; linarith
  have hL'_gt : 2 / Real.pi < L' := by dsimp [L']; linarith
  have hL'_pos : 0 < L' := lt_trans (by positivity) hL'_gt
  have hratio : 2 / (Real.pi * L') < 1 := by
    rw [div_lt_one (by positivity)]
    have := (div_lt_iff₀ Real.pi_pos).mp hL'_gt
    linarith
  have hcont_at0 : ContinuousAt (fun t : ℝ => (Real.cos t) ^ 2 * (1 - t) * Real.exp (-t)) 0 := by fun_prop
  have hval0 : (Real.cos 0) ^ 2 * (1 - 0) * Real.exp (-0) = 1 := by simp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 2 / (Real.pi * L') < (Real.cos t) ^ 2 * (1 - t) * Real.exp (-t) :=
    hcont_at0.tendsto.eventually (lt_mem_nhds (by rw [hval0]; exact hratio))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnear
  set δ : ℝ := min (r / 2) (min (Real.pi / 16) (1 / 4))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδ1 : δ < Real.pi / 8 := lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]))
  have hδ_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hδ_ineq : 2 / (Real.pi * L') < (Real.cos δ) ^ 2 * (1 - δ) * Real.exp (-δ) :=
    hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hcosδ_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hgap : 2 / (Real.pi * (Real.cos δ) ^ 2 * (1 - δ)) < L' * Real.exp (-δ) := by
    have h1m : 0 < 1 - δ := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * L')).mp hδ_ineq
    nlinarith
  obtain ⟨C, hC⟩ := laplace_upper_bound hδ0 hδ1 hδ0 hδ_half
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h0.eventually (lt_mem_nhds hL'_lt))
  set X0 : ℝ := max X 1
  have hX0_pos : 0 < X0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Pick ε small enough that the log(1/ε) term dominates all constants!
  set A : ℝ := L' * Real.exp (-δ) - 2 / (Real.pi * (Real.cos δ) ^ 2 * (1 - δ))
  have hA : 0 < A := sub_pos.mpr hgap
  set B : ℝ := |C| + |L' * Real.exp (-δ) * Real.log (δ / (2 * X0))| + 1
  set ε : ℝ := min (1 / 4) (min (δ / (4 * X0)) (Real.exp (-(B / A))))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (Real.exp_pos _))
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hX0_lt : X0 ≤ δ / (2 * ε) := by
    have h1 : ε ≤ δ / (4 * X0) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : 0 < 4 * X0)).mp h1
    linarith
  have hlog_big : B / A ≤ Real.log (1 / ε) := by
    have h1 : ε ≤ Real.exp (-(B / A)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := Real.log_le_log hε0 h1
    rw [Real.log_exp] at h2
    rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
    linarith
  -- Lower bound on the Laplace integral
  have hlow : L' * Real.exp (-δ) * (Real.log (1 / ε) + Real.log (δ / (2 * X0))) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) := by
    have hint_all : IntegrableOn (fun x => Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2)) (Set.Ioi 0) volume := by
      have hbd : ∀ x : ℝ, (J 0 x) ^ 2 + (J 1 x) ^ 2 ≤ 2 := by
        intro x
        have h0' : |J 0 x| ≤ 1 := by
          rw [J0_integral x, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
          have : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)| ≤ Real.pi := by
            calc |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)|
                ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (x * Real.cos θ)| :=
                  intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
              _ ≤ ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) :=
                  intervalIntegral.integral_mono_on Real.pi_pos.le
                    ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
                    fun θ _ => Real.abs_cos_le_one _
              _ = Real.pi := by simp
          rw [one_div, inv_mul_le_iff₀ Real.pi_pos]; linarith
        have h1' : |J 1 x| ≤ 1 := by
          rw [J1_integral x, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
          have : |∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)| ≤ Real.pi := by
            calc |∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (x * Real.cos θ)|
                ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ * Real.sin (x * Real.cos θ)| :=
                  intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
              _ ≤ ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) :=
                  intervalIntegral.integral_mono_on Real.pi_pos.le
                    ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
                    fun θ _ => by
                      rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
              _ = Real.pi := by simp
          rw [one_div, inv_mul_le_iff₀ Real.pi_pos]; linarith
        have h0s : J 0 x ^ 2 ≤ 1 := by nlinarith [sq_abs (J 0 x), abs_nonneg (J 0 x)]
        have h1s : J 1 x ^ 2 ≤ 1 := by nlinarith [sq_abs (J 1 x), abs_nonneg (J 1 x)]
        linarith
      have hc0 : Continuous (J 0) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_J_zero x).continuousAt
      have hc1 : Continuous (J 1) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_J_succ 0 x).continuousAt
      refine ((integrableOn_exp_mul_Ioi (show -2 * ε < 0 by linarith) 0).const_mul 2).mono'
        (by fun_prop : Continuous fun x => Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
      nlinarith [Real.exp_pos (-2 * ε * x), hbd x]
    have hsub : Set.Ioc X0 (δ / (2 * ε)) ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_trans hX0_pos hx.1
    have hstep1 : ∫ x in Set.Ioc X0 (δ / (2 * ε)), Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) :=
      setIntegral_mono_set hint_all (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub)
    have hcont_rhs : Continuous fun x => Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) := by
      have hc0 : Continuous (J 0) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_J_zero x).continuousAt
      have hc1 : Continuous (J 1) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_J_succ 0 x).continuousAt
      fun_prop
    have hstep2 : ∫ x in X0..(δ / (2 * ε)), (L' * Real.exp (-δ)) * x⁻¹ ≤
        ∫ x in X0..(δ / (2 * ε)), Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) := by
      refine intervalIntegral.integral_mono_on hX0_lt
        (ContinuousOn.intervalIntegrable (continuousOn_const.mul
          (continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hX0_lt] at hx; exact (lt_of_lt_of_le hX0_pos hx.1).ne')))
        (hcont_rhs.intervalIntegrable _ _) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hX0_pos hx.1
      have hJ_lb : L' ≤ x * ((J 0 x) ^ 2 + (J 1 x) ^ 2) := (hX x ((le_max_left _ _).trans hx.1)).le
      have hJ_div : L' * x⁻¹ ≤ (J 0 x) ^ 2 + (J 1 x) ^ 2 := by
        rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hx_pos]; linarith
      have hexp_lb : Real.exp (-δ) ≤ Real.exp (-2 * ε * x) :=
        Real.exp_le_exp.mpr (by
          have := (le_div_iff₀ (by positivity : 0 < 2 * ε)).mp hx.2
          linarith)
      calc (L' * Real.exp (-δ)) * x⁻¹ = Real.exp (-δ) * (L' * x⁻¹) := by ring
        _ ≤ Real.exp (-2 * ε * x) * ((J 0 x) ^ 2 + (J 1 x) ^ 2) :=
            mul_le_mul hexp_lb hJ_div (by positivity) (Real.exp_pos _).le
    have hlog_eq : ∫ x in X0..(δ / (2 * ε)), (L' * Real.exp (-δ)) * x⁻¹ =
        L' * Real.exp (-δ) * (Real.log (1 / ε) + Real.log (δ / (2 * X0))) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hX0_pos (lt_of_lt_of_le hX0_pos hX0_lt)]
      congr 1
      have heq : (δ / (2 * ε)) / X0 = (1 / ε) * (δ / (2 * X0)) := by field_simp [hε0.ne', hX0_pos.ne']
      rw [heq, Real.log_mul (by positivity) (by positivity)]
    rw [hlog_eq, intervalIntegral.integral_of_le hX0_lt] at hstep2
    exact hstep2.trans hstep1
  have hup := hC ε hε0 hε1
  rw [← laplace_bessel_eq hε0] at hup
  have hcontrad : A * Real.log (1 / ε) ≤ C - L' * Real.exp (-δ) * Real.log (δ / (2 * X0)) := by
    dsimp [A]; linarith
  have hBA : B ≤ A * Real.log (1 / ε) := (div_le_iff₀ hA).mp hlog_big |> fun h => by linarith
  have hCB : C - L' * Real.exp (-δ) * Real.log (δ / (2 * X0)) < B := by
    dsimp [B]; linarith [le_abs_self C, neg_le_abs (L' * Real.exp (-δ) * Real.log (δ / (2 * X0)))]
  linarith

lemma E2_le_two_div_pi {ν : ℕ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    E2 ν x ≤ 2 / Real.pi := by
  obtain ⟨L, _, hL⟩ := exists_energy_limit_zero
  exact (E2_le_of_limit hL hν hx).trans (energy_limit_le_two_div_pi hL)

lemma Ewkb_le_two_div_pi {ν : ℕ} (hν : 1 ≤ ν) {x : ℝ} (hx : (ν : ℝ) < x) :
    Ewkb ν x ≤ 2 / Real.pi := by
  obtain ⟨L, _, hL⟩ := exists_energy_limit_zero
  exact (Ewkb_le_of_limit hL hν hx).trans (energy_limit_le_two_div_pi hL)

/-! ### Section 4: Positivity on `(0, ν]`, Sturm comparison, WKB tail, and alternating series -/

/-- Partial sum of the power series for `J m x`. -/
noncomputable def partialJ (m N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, termR m k x

private lemma termR_abs_eq (m k : ℕ) (x : ℝ) :
    termR m k x = (-1 : ℝ) ^ k * ((x / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial)) := by
  unfold termR; ring

private lemma termR_pair_nonneg (m k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hk : x ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) :
    0 ≤ (x / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial) -
        (x / 2) ^ (2 * (k + 1) + m) / (((k + 1).factorial : ℝ) * ((k + 1) + m).factorial) := by
  rw [sub_nonneg]
  have h1 : (x / 2) ^ (2 * (k + 1) + m) = (x / 2) ^ (2 * k + m) * (x ^ 2 / 4) := by
    rw [show 2 * (k + 1) + m = (2 * k + m) + 2 by omega, pow_add]; ring
  have h2 : (((k + 1).factorial : ℝ) * ((k + 1) + m).factorial) =
      ((k.factorial : ℝ) * (k + m).factorial) * (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) := by
    rw [show (k + 1) + m = (k + m) + 1 by omega, Nat.factorial_succ k, Nat.factorial_succ (k + m)]
    push_cast; ring
  rw [h1, h2]
  have hden1 : (0 : ℝ) < (k.factorial : ℝ) * (k + m).factorial := by positivity
  have hden2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden1]
  have hmul : (x ^ 2 / 4) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ) := by linarith
  have hpow : 0 ≤ (x / 2) ^ (2 * k + m) := by positivity
  have hstep : (x / 2) ^ (2 * k + m) * (x ^ 2 / 4) ≤ (x / 2) ^ (2 * k + m) * (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hmul hpow
  calc (x / 2) ^ (2 * k + m) * (x ^ 2 / 4) * ((k.factorial : ℝ) * (k + m).factorial)
      ≤ (x / 2) ^ (2 * k + m) * (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) * ((k.factorial : ℝ) * (k + m).factorial) :=
        mul_le_mul_of_nonneg_right hstep hden1.le
    _ = (x / 2) ^ (2 * k + m) * ((k.factorial : ℝ) * (k + m).factorial * (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ))) := by ring

private lemma tsum_pair_eq (f : ℕ → ℝ) (hf : Summable f) :
    ∑' n, f n = ∑' j, (f (2 * j) + f (2 * j + 1)) := by
  have hpair : Summable (fun j => f (2 * j) + f (2 * j + 1)) :=
    (hf.comp_injective (fun _ _ h => by omega)).add (hf.comp_injective (fun _ _ h => by omega))
  have h1 := (hasSum_iff_tendsto_nat_of_summable_norm hf.norm).mp hf.hasSum
  have h2 := (hasSum_iff_tendsto_nat_of_summable_norm hpair.norm).mp hpair.hasSum
  have hsub : Tendsto (fun N => ∑ n ∈ Finset.range (2 * N), f n) atTop (𝓝 (∑' n, f n)) :=
    h1.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hpair_eq : ∀ N, ∑ n ∈ Finset.range (2 * N), f n = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]; ring
  simp_rw [hpair_eq] at hsub
  exact tendsto_nhds_unique hsub h2

lemma partialJ_le_J (m K : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hK : x ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℝ) * ((2 * K + 1 + m : ℕ) : ℝ)) :
    partialJ m (2 * K) x ≤ J m x := by
  have hs := summTermR m x
  rw [J, ← hs.sum_add_tsum_nat_add (2 * K)]
  unfold partialJ
  suffices htail : 0 ≤ ∑' n, termR m (n + 2 * K) x by linarith
  rw [tsum_pair_eq _ ((summable_nat_add_iff (2 * K)).mpr hs)]
  refine tsum_nonneg fun j => ?_
  rw [termR_abs_eq m (2 * j + 2 * K) x, termR_abs_eq m (2 * j + 1 + 2 * K) x]
  have hev : (-1 : ℝ) ^ (2 * j + 2 * K) = 1 := by
    rw [show 2 * j + 2 * K = 2 * (j + K) by omega, pow_mul]; norm_num
  have hod : (-1 : ℝ) ^ (2 * j + 1 + 2 * K) = -1 := by
    rw [show 2 * j + 1 + 2 * K = 2 * (j + K) + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [hev, hod, one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hmono : x ^ 2 ≤ 4 * ((2 * j + 2 * K + 1 : ℕ) : ℝ) * ((2 * j + 2 * K + 1 + m : ℕ) : ℝ) := by
    have h1 : ((2 * K + 1 : ℕ) : ℝ) ≤ ((2 * j + 2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * j + 2 * K + 1)
    have h2 : ((2 * K + 1 + m : ℕ) : ℝ) ≤ ((2 * j + 2 * K + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * K + 1 + m ≤ 2 * j + 2 * K + 1 + m)
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 * K + 1)]
  simpa [show 2 * j + 1 + 2 * K = (2 * j + 2 * K) + 1 by omega] using
    termR_pair_nonneg m (2 * j + 2 * K) hx hmono

lemma J_le_partialJ (m K : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hK : x ^ 2 ≤ 4 * ((2 * K + 2 : ℕ) : ℝ) * ((2 * K + 2 + m : ℕ) : ℝ)) :
    J m x ≤ partialJ m (2 * K + 1) x := by
  have hs := summTermR m x
  rw [J, ← hs.sum_add_tsum_nat_add (2 * K + 1)]
  unfold partialJ
  suffices htail : ∑' n, termR m (n + (2 * K + 1)) x ≤ 0 by linarith
  rw [tsum_pair_eq _ ((summable_nat_add_iff (2 * K + 1)).mpr hs)]
  refine tsum_nonpos fun j => ?_
  rw [termR_abs_eq m (2 * j + (2 * K + 1)) x, termR_abs_eq m (2 * j + 1 + (2 * K + 1)) x]
  have hod : (-1 : ℝ) ^ (2 * j + (2 * K + 1)) = -1 := by
    rw [show 2 * j + (2 * K + 1) = 2 * (j + K) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hev : (-1 : ℝ) ^ (2 * j + 1 + (2 * K + 1)) = 1 := by
    rw [show 2 * j + 1 + (2 * K + 1) = 2 * (j + K + 1) by omega, pow_mul]; norm_num
  rw [hod, hev, neg_one_mul, one_mul]
  have hmono : x ^ 2 ≤ 4 * ((2 * j + (2 * K + 1) + 1 : ℕ) : ℝ) * ((2 * j + (2 * K + 1) + 1 + m : ℕ) : ℝ) := by
    have h1 : ((2 * K + 2 : ℕ) : ℝ) ≤ ((2 * j + (2 * K + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * K + 2 ≤ 2 * j + (2 * K + 1) + 1)
    have h2 : ((2 * K + 2 + m : ℕ) : ℝ) ≤ ((2 * j + (2 * K + 1) + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * K + 2 + m ≤ 2 * j + (2 * K + 1) + 1 + m)
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 * K + 2)]
  have hp := termR_pair_nonneg m (2 * j + (2 * K + 1)) hx hmono
  have heq : 2 * j + 1 + (2 * K + 1) = (2 * j + (2 * K + 1)) + 1 := by omega
  rw [heq]
  linarith

/-- For `ν ≥ 1`, `J ν x > 0` and `Jp ν x > 0` on `(0, ν]`. -/
lemma J_pos_and_Jp_pos_on_Ioc_nu {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (ν : ℝ), 0 < J ν x ∧ 0 < Jp ν x := by
  have hJ0 : J ν 0 = 0 := by
    unfold J termR
    convert tsum_zero with k
    rw [zero_div, zero_pow (by omega : 2 * k + ν ≠ 0), mul_zero, zero_div]
  have hsmall : ∀ x ∈ Set.Ioc (0 : ℝ) (1 : ℝ), 0 < J ν x := by
    intro x hx
    have hle : partialJ ν 2 x ≤ J ν x := by
      apply partialJ_le_J ν 1 hx.1.le
      have h1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      push_cast; nlinarith [hx.1, hx.2]
    have hpos : 0 < partialJ ν 2 x := by
      unfold partialJ
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [termR_abs_eq ν 0 x, termR_abs_eq ν 1 x]
      simp only [pow_zero, one_mul, pow_one, neg_one_mul, ← sub_eq_add_neg, Nat.mul_zero, Nat.zero_add,
        Nat.factorial_zero, Nat.cast_one, Nat.factorial_one]
      have hfact : ((1 + ν).factorial : ℝ) = ((1 + ν : ℕ) : ℝ) * (ν.factorial : ℝ) := by
        rw [show 1 + ν = ν + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hfact, show 2 * 1 + ν = ν + 2 by omega, pow_add]
      have hfac_pos : (0 : ℝ) < (ν.factorial : ℝ) := by positivity
      have hx0 : 0 < x := hx.1
      have hpow_pos : (0 : ℝ) < (x / 2) ^ ν := by positivity
      have h1ν : (2 : ℝ) ≤ ((1 + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 1 + ν)
      have hx2 : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      rw [sub_pos, div_lt_div_iff₀ (by positivity) hfac_pos]
      have hlt : (x / 2) ^ ν * (x / 2) ^ 2 < (x / 2) ^ ν * ((1 + ν : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith) hpow_pos
      calc (x / 2) ^ ν * (x / 2) ^ 2 * (ν.factorial : ℝ)
          < (x / 2) ^ ν * ((1 + ν : ℕ) : ℝ) * (ν.factorial : ℝ) := mul_lt_mul_of_pos_right hlt hfac_pos
        _ = (x / 2) ^ ν * (((1 + ν : ℕ) : ℝ) * (ν.factorial : ℝ)) := by ring
    exact lt_of_lt_of_le hpos hle
  have hJ_pos : ∀ x ∈ Set.Ioc (0 : ℝ) (ν : ℝ), 0 < J ν x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hy, hy_le⟩ := hnot
    let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) (ν : ℝ) | J ν x ≤ 0}
    have hS_ne : S.Nonempty := ⟨y, hy, hy_le⟩
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
    set x₀ := sInf S
    have hx₀_ge1 : (1 : ℝ) ≤ x₀ := by
      refine le_csInf hS_ne fun x hx => ?_
      by_contra hlt
      push Not at hlt
      exact absurd (hsmall x ⟨hx.1.1, hlt.le⟩) (not_lt.mpr hx.2)
    have hx₀_leν : x₀ ≤ (ν : ℝ) := (csInf_le hS_bdd ⟨hy, hy_le⟩).trans hy.2
    have hx₀_pos : 0 < x₀ := by linarith
    have hJ_pos_lt : ∀ x ∈ Set.Ioo (0 : ℝ) x₀, 0 < J ν x := by
      intro x hx
      by_contra hle
      push Not at hle
      have : x₀ ≤ x := csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hx₀_leν⟩, hle⟩
      linarith [hx.2]
    have hJ_x₀_le : J ν x₀ ≤ 0 := by
      have hmem : x₀ ∈ closure S := csInf_mem_closure hS_ne hS_bdd
      have hcont : Continuous (J ν) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_J ν t).continuousAt
      have hclosed : IsClosed {x : ℝ | J ν x ≤ 0} := isClosed_le hcont continuous_const
      exact hclosed.closure_subset_iff.mpr (fun x hx => hx.2) hmem
    have hg_mono : MonotoneOn (fun t => t * Jp ν t) (Set.Icc 0 x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) ?_ ?_ ?_
      · exact (continuous_id.mul (continuous_iff_continuousAt.mpr fun t => by
          rcases ν with _ | m
          · omega
          · exact ((hasDerivAt_J m t).sub (hasDerivAt_J (m + 2) t) |>.div_const 2).continuousAt)).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun s => s * Jp ν s) (((ν : ℝ) ^ 2 - t ^ 2) / t * J ν t) t := by
          have := (hasDerivAt_id t).mul (hasDerivAt_Jp_ode ν ht.1.ne')
          refine this.congr_deriv ?_
          simp only [id_eq]; field_simp [ht.1.ne']; ring
        exact h1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun s => s * Jp ν s) (((ν : ℝ) ^ 2 - t ^ 2) / t * J ν t) t := by
          have := (hasDerivAt_id t).mul (hasDerivAt_Jp_ode ν ht.1.ne')
          refine this.congr_deriv ?_
          simp only [id_eq]; field_simp [ht.1.ne']; ring
        rw [h1.deriv]
        have ht0 : 0 < t := ht.1
        have hJt : 0 < J ν t := hJ_pos_lt t ht
        have hsub : 0 ≤ (ν : ℝ) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2, hx₀_leν]
        positivity
    have hJ_mono : MonotoneOn (J ν) (Set.Icc 0 x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
        (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_J ν t).continuousAt).continuousOn
        (fun t _ => (hasDerivAt_J ν t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_J ν t).deriv]
      have hgt : 0 * Jp ν 0 ≤ t * Jp ν t := hg_mono ⟨le_rfl, hx₀_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
      rw [zero_mul] at hgt
      exact nonneg_of_mul_nonneg_right hgt ht.1
    have hgt0 : 0 < J ν (x₀ / 2) := hJ_pos_lt (x₀ / 2) ⟨by linarith, by linarith⟩
    have hle0 : J ν (x₀ / 2) ≤ J ν x₀ := hJ_mono ⟨by linarith, by linarith⟩ ⟨hx₀_pos.le, le_rfl⟩ (by linarith)
    linarith
  intro x hx
  refine ⟨hJ_pos x hx, ?_⟩
  have hg_smono : StrictMonoOn (fun t => t * Jp ν t) (Set.Icc 0 (ν : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (ν : ℝ)) ?_ fun t ht => ?_
    · exact (continuous_id.mul (continuous_iff_continuousAt.mpr fun s => by
        rcases ν with _ | m
        · omega
        · exact ((hasDerivAt_J m s).sub (hasDerivAt_J (m + 2) s) |>.div_const 2).continuousAt)).continuousOn
    · rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s => s * Jp ν s) (((ν : ℝ) ^ 2 - t ^ 2) / t * J ν t) t := by
        have := (hasDerivAt_id t).mul (hasDerivAt_Jp_ode ν ht.1.ne')
        refine this.congr_deriv ?_
        simp only [id_eq]; field_simp [ht.1.ne']; ring
      rw [h1.deriv]
      have ht0 : 0 < t := ht.1
      have hJt : 0 < J ν t := hJ_pos t ⟨ht.1, ht.2.le⟩
      have hsub : 0 < (ν : ℝ) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have hgt : 0 * Jp ν 0 < x * Jp ν x := hg_smono ⟨le_rfl, Nat.cast_nonneg ν⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rw [zero_mul] at hgt
  exact pos_of_mul_pos_right hgt hx.1.le

/-- Bound on `(0, ν]` for ALL `ν ≥ 1` via critical point identity + `E2 ≤ 2/π`. -/
lemma bound_on_Ioc_nu {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (ν : ℝ), Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  let f : ℝ → ℝ := fun t => t * (Jp ν t) ^ 2
  have hf_cont : Continuous f := by
    have hJp_cont : Continuous (Jp ν) := continuous_iff_continuousAt.mpr fun t => by
      rcases ν with _ | m
      · omega
      · exact ((hasDerivAt_J m t).sub (hasDerivAt_J (m + 2) t) |>.div_const 2).continuousAt
    exact continuous_id.mul (hJp_cont.pow 2)
  have hmax := isCompact_Icc.exists_isMaxOn (show (Set.Icc (0 : ℝ) (ν : ℝ)).Nonempty from ⟨0, le_rfl, Nat.cast_nonneg ν⟩)
    hf_cont.continuousOn
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hmax
  have hf_le : f x₀ ≤ 2 / Real.pi := by
    rcases eq_or_lt_of_le hx₀.1 with h0 | hx₀_pos
    · rw [← h0]; dsimp [f]; rw [zero_mul]; positivity
    · rcases eq_or_lt_of_le hx₀.2 with hνeq | hx₀_lt
      · -- Endpoint `x₀ = ν`: `J ν ν > 0` and `Jp ν ν > 0`, so `f ν ≤ E2 ν ν ≤ 2/π`.
        rw [hνeq]
        have hpos := J_pos_and_Jp_pos_on_Ioc_nu hν (ν : ℝ) ⟨by exact_mod_cast (by omega : 0 < ν), le_rfl⟩
        have hE := E2_le_two_div_pi hν (show (0 : ℝ) < (ν : ℝ) by exact_mod_cast (by omega : 0 < ν))
        have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
        have hle : f (ν : ℝ) ≤ E2 ν (ν : ℝ) := by
          unfold E2; dsimp [f]
          have h1 : 0 < J ν (ν : ℝ) * Jp ν (ν : ℝ) := mul_pos hpos.1 hpos.2
          have h2 : (ν : ℝ) - ((ν : ℝ) ^ 2 - 1 / 2) / (ν : ℝ) = 1 / (2 * (ν : ℝ)) := by
            field_simp [hν0.ne']; ring
          rw [h2]
          have h3 : 0 ≤ 1 / (2 * (ν : ℝ)) * (J ν (ν : ℝ)) ^ 2 := by positivity
          linarith
        exact hle.trans hE
      · -- Interior critical point `0 < x₀ < ν`: `f'(x₀) = 0` ⇒ `f(x₀) ≤ E2 ν x₀ ≤ 2/π`!
        have hf_deriv : HasDerivAt f
            (-(Jp ν x₀) ^ 2 - 2 * x₀ * (1 - (ν : ℝ) ^ 2 / x₀ ^ 2) * J ν x₀ * Jp ν x₀) x₀ := by
          have h1 := (hasDerivAt_id x₀).mul ((hasDerivAt_Jp_ode ν hx₀_pos.ne').pow 2)
          refine h1.congr_deriv ?_
          simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one, one_mul]
          field_simp [hx₀_pos.ne']; ring
        have hcrit : -(Jp ν x₀) ^ 2 - 2 * x₀ * (1 - (ν : ℝ) ^ 2 / x₀ ^ 2) * J ν x₀ * Jp ν x₀ = 0 := by
          have hloc : IsLocalMax f x₀ :=
            hx₀_max.isLocalMax (Icc_mem_nhds hx₀_pos hx₀_lt)
          have h0 := hloc.hasDerivAt_eq_zero hf_deriv
          exact h0
        have hpos := J_pos_and_Jp_pos_on_Ioc_nu hν x₀ ⟨hx₀_pos, hx₀_lt.le⟩
        have hδ : 0 < (ν : ℝ) ^ 2 - x₀ ^ 2 := by nlinarith
        have hJ_eq : J ν x₀ = x₀ / (2 * ((ν : ℝ) ^ 2 - x₀ ^ 2)) * Jp ν x₀ := by
          have h1 : 2 * ((ν : ℝ) ^ 2 - x₀ ^ 2) / x₀ * J ν x₀ * Jp ν x₀ = (Jp ν x₀) ^ 2 := by
            have : -(Jp ν x₀) ^ 2 - 2 * x₀ * (1 - (ν : ℝ) ^ 2 / x₀ ^ 2) * J ν x₀ * Jp ν x₀ =
                2 * ((ν : ℝ) ^ 2 - x₀ ^ 2) / x₀ * J ν x₀ * Jp ν x₀ - (Jp ν x₀) ^ 2 := by
              field_simp [hx₀_pos.ne']; ring
            linarith
          have h2 : 2 * ((ν : ℝ) ^ 2 - x₀ ^ 2) / x₀ * J ν x₀ = Jp ν x₀ := by
            have := mul_right_cancel₀ hpos.2.ne' (show (2 * ((ν : ℝ) ^ 2 - x₀ ^ 2) / x₀ * J ν x₀) * Jp ν x₀ =
              Jp ν x₀ * Jp ν x₀ by linarith [sq (Jp ν x₀)])
            exact this
          field_simp [hx₀_pos.ne', hδ.ne'] at h2 ⊢
          linarith
        have hE_eq : E2 ν x₀ - f x₀ =
            x₀ * (Jp ν x₀) ^ 2 * ((ν : ℝ) ^ 2 - x₀ ^ 2 + 1 / 2) / (4 * ((ν : ℝ) ^ 2 - x₀ ^ 2) ^ 2) := by
          unfold E2; dsimp [f]
          rw [hJ_eq]
          field_simp [hx₀_pos.ne', hδ.ne']
          ring
        have hdiff_nn : 0 ≤ E2 ν x₀ - f x₀ := by
          rw [hE_eq]; positivity
        exact (by linarith : f x₀ ≤ E2 ν x₀).trans (E2_le_two_div_pi hν hx₀_pos)
  intro x hx
  have hfx : f x ≤ 2 / Real.pi := (hx₀_max ⟨hx.1.le, hx.2⟩).trans hf_le
  have hpi := Real.pi_pos
  have := (le_div_iff₀ hpi).mp hfx
  dsimp [f] at this
  linarith

/-- WKB tail bound: if `(1 + u₁)^2 (3 + 7 u₁) ≤ 2 ν^2` at `x₁ > ν`, then `π x (Jp ν x)^2 ≤ 2` for all `x ≥ x₁`. -/
lemma wkb_ge_of_u_bound {ν : ℕ} (hν : 1 ≤ ν) {x x₁ : ℝ} (hνx₁ : (ν : ℝ) < x₁) (hx : x₁ ≤ x)
    (hu : (1 + (ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2)) ^ 2 *
          (3 + 7 * ((ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2))) ≤ 2 * (ν : ℝ) ^ 2) :
    Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  have hνx : (ν : ℝ) < x := lt_of_lt_of_le hνx₁ hx
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg ν) hνx
  have ht1 : 0 < x₁ ^ 2 - (ν : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ν]
  have ht : 0 < x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ν]
  have ht_le : x₁ ^ 2 - (ν : ℝ) ^ 2 ≤ x ^ 2 - (ν : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ν]
  set t := x ^ 2 - (ν : ℝ) ^ 2
  set r := Real.sqrt t
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ht
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
  have hr_lt_x : r < x := by
    have : r ^ 2 < x ^ 2 := by rw [hr_sq]; dsimp [t]; nlinarith [show (1 : ℝ) ≤ (ν : ℝ) by exact_mod_cast hν]
    nlinarith
  set u := (ν : ℝ) ^ 2 / t
  set u₁ := (ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2)
  have hu_le : u ≤ u₁ := div_le_div_of_nonneg_left (by positivity) ht1 ht_le
  have hu_nn : 0 ≤ u := by positivity
  have hu_bd : (1 + u) ^ 2 * (3 + 7 * u) ≤ 2 * (ν : ℝ) ^ 2 := by
    have h1 : (1 + u) ^ 2 ≤ (1 + u₁) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : 3 + 7 * u ≤ 3 + 7 * u₁ := by linarith
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hu
  have hQ_ge : r ≤ x * Qwkb ν x := by
    unfold Qwkb
    have halg : x ^ 4 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (2 * t ^ 3) =
        (1 + u) ^ 2 * (3 + 7 * u) / 2 := by
      have hne : x ^ 2 - (ν : ℝ) ^ 2 ≠ 0 := ht.ne'
      dsimp [u, t]
      field_simp [hne]
      ring
    have h1 : x ^ 4 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (2 * t ^ 3) ≤ (ν : ℝ) ^ 2 := by
      rw [halg]; linarith
    have h2 : x ^ 3 * (x + r) * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * t ^ 3) ≤ (ν : ℝ) ^ 2 := by
      have : x ^ 3 * (x + r) * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * t ^ 3) ≤
          x ^ 4 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (2 * t ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep : (x + r) * (2 * t ^ 3) ≤ x * (4 * t ^ 3) := by nlinarith [hr_lt_x, pow_pos ht 3]
        have hfac : 0 ≤ x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) := by positivity
        calc x ^ 3 * (x + r) * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) * (2 * t ^ 3)
            = (x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2)) * ((x + r) * (2 * t ^ 3)) := by ring
          _ ≤ (x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2)) * (x * (4 * t ^ 3)) := mul_le_mul_of_nonneg_left hstep hfac
          _ = x ^ 4 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) * (4 * t ^ 3) := by ring
      exact this.trans h1
    have h3 : (x - r) * (x + r) = (ν : ℝ) ^ 2 := by nlinarith [hr_sq]
    have h4 : x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * t ^ 3) ≤ x - r := by
      have hxr : 0 < x + r := by linarith
      have : (x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * t ^ 3)) * (x + r) ≤ (x - r) * (x + r) := by
        rw [h3]; convert h2 using 1; ring
      exact le_of_mul_le_mul_right this hxr
    dsimp [t] at h4 ⊢
    have heq : x * (1 - x ^ 2 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3)) =
        x - x ^ 3 * (3 * x ^ 2 + 4 * (ν : ℝ) ^ 2) / (4 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 3) := by ring
    linarith
  have hQ_pos : 0 < Qwkb ν x := pos_of_mul_pos_right (lt_of_lt_of_le hr_pos hQ_ge) hx0.le
  have hE := Ewkb_le_two_div_pi hν hνx
  have hE_lb : Qwkb ν x * (x * Jp ν x) ^ 2 / r ≤ Ewkb ν x := by
    unfold Ewkb
    dsimp [r, t]
    have : 0 ≤ Real.sqrt (x ^ 2 - (ν : ℝ) ^ 2) *
        (J ν x + x ^ 2 / (2 * (x ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x * Jp ν x)) ^ 2 := by positivity
    linarith
  have hxp : x * (Jp ν x) ^ 2 ≤ Qwkb ν x * (x * Jp ν x) ^ 2 / r := by
    rw [le_div_iff₀ hr_pos]
    have : r * (x * (Jp ν x) ^ 2) ≤ (x * Qwkb ν x) * (x * (Jp ν x) ^ 2) :=
      mul_le_mul_of_nonneg_right hQ_ge (by positivity)
    linarith
  have hle : x * (Jp ν x) ^ 2 ≤ 2 / Real.pi := hxp.trans (hE_lb.trans hE)
  have := (le_div_iff₀ Real.pi_pos).mp hle
  linarith

/-- General Sturm comparison: if `1 - (ν^2 - 1/4)/x^2 ≤ ω^2` on `[a, b]`, `J ν a > 0`,
`v(x) = cos(ω(x - a) + φ) > 0` on `[a, b]`, and the initial Wronskian is `≥ 0`, then `J ν x > 0` on `[a, b]`. -/
lemma sturm_J_pos {ν : ℕ} {a b ω φ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hω : 0 < ω)
    (hq : ∀ x ∈ Set.Icc a b, 1 - ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2 ≤ ω ^ 2)
    (hJa : 0 < J ν a)
    (hφ1 : -(Real.pi / 2) < φ) (hφ2 : ω * (b - a) + φ < Real.pi / 2)
    (hW0 : 0 ≤ (1 / (2 * Real.sqrt a) * J ν a + Real.sqrt a * Jp ν a) * Real.cos φ +
               Real.sqrt a * J ν a * (ω * Real.sin φ)) :
    ∀ x ∈ Set.Icc a b, 0 < J ν x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨y, hy, hy_le⟩ := hnot
  let S : Set ℝ := {x ∈ Set.Icc a b | J ν x ≤ 0}
  have hS_ne : S.Nonempty := ⟨y, hy, hy_le⟩
  have hS_bdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set x₀ := sInf S
  have ha_le : a ≤ x₀ := le_csInf hS_ne fun x hx => hx.1.1
  have hx₀_le : x₀ ≤ b := (csInf_le hS_bdd ⟨hy, hy_le⟩).trans hy.2
  have hJ_cont : Continuous (J ν) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_J ν t).continuousAt
  have hJ_x₀_le : J ν x₀ ≤ 0 :=
    (isClosed_le hJ_cont continuous_const).closure_subset_iff.mpr (fun x hx => hx.2)
      (csInf_mem_closure hS_ne hS_bdd)
  have ha_lt : a < x₀ := lt_of_le_of_ne ha_le fun heq => by rw [← heq] at hJ_x₀_le; linarith
  have hJ_pos_lt : ∀ x ∈ Set.Ico a x₀, 0 < J ν x := by
    intro x hx
    by_contra hle
    push Not at hle
    have : x₀ ≤ x := csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hx₀_le⟩, hle⟩
    linarith [hx.2]
  -- Wronskian `W(x) = u'(x) v(x) - u(x) v'(x)` where `u(x) = √x J ν x`, `v(x) = cos(ω(x-a) + φ)`
  let u : ℝ → ℝ := fun x => Real.sqrt x * J ν x
  let up : ℝ → ℝ := fun x => 1 / (2 * Real.sqrt x) * J ν x + Real.sqrt x * Jp ν x
  let v : ℝ → ℝ := fun x => Real.cos (ω * (x - a) + φ)
  let vp : ℝ → ℝ := fun x => -(ω * Real.sin (ω * (x - a) + φ))
  let W : ℝ → ℝ := fun x => up x * v x - u x * vp x
  have hu_deriv : ∀ x, 0 < x → HasDerivAt u (up x) x := by
    intro x hx
    refine ((Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_J ν x)).congr_deriv ?_
    dsimp [up]
  have hup_deriv : ∀ x, 0 < x → HasDerivAt up (-(1 - ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
    intro x hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hinv : HasDerivAt (fun t => 1 / (2 * Real.sqrt t)) (-1 / (4 * x * Real.sqrt x)) x := by
      have h1 : HasDerivAt (fun t => 2 * Real.sqrt t) (1 / Real.sqrt x) x := by
        refine ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv ?_
        field_simp [hsq_pos.ne']
      refine ((hasDerivAt_const x (1 : ℝ)).div h1 (by positivity)).congr_deriv ?_
      field_simp [hsq_pos.ne', hx.ne']
      rw [hsq]; ring
    have hterm1 := hinv.mul (hasDerivAt_J ν x)
    have hterm2 := (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_Jp_ode ν hx.ne')
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp [u]
    field_simp [hsq_pos.ne', hx.ne']
    rw [hsq]
    ring
  have hv_deriv : ∀ x, HasDerivAt v (vp x) x := by
    intro x
    have h1 : HasDerivAt (fun t => ω * (t - a) + φ) ω x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul ω).add_const φ
    refine ((Real.hasDerivAt_cos (ω * (x - a) + φ)).comp x h1).congr_deriv ?_
    dsimp [vp]; ring
  have hvp_deriv : ∀ x, HasDerivAt vp (-(ω ^ 2) * v x) x := by
    intro x
    have h1 : HasDerivAt (fun t => ω * (t - a) + φ) ω x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul ω).add_const φ
    refine ((((Real.hasDerivAt_sin (ω * (x - a) + φ)).comp x h1).const_mul ω).neg).congr_deriv ?_
    dsimp [v]; ring
  have hW_deriv : ∀ x, 0 < x → HasDerivAt W ((ω ^ 2 - (1 - ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2)) * u x * v x) x := by
    intro x hx
    refine (((hup_deriv x hx).mul (hv_deriv x)).sub ((hu_deriv x hx).mul (hvp_deriv x))).congr_deriv ?_
    ring
  have hv_pos : ∀ x ∈ Set.Icc a b, 0 < v x := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hx.1, hx.2, hφ1, hφ2, hω]
  have hW_mono : MonotoneOn W (Set.Icc a x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a x₀) ?_ ?_ ?_
    · intro x hx
      exact (hW_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hW_deriv x (lt_trans ha hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hW_deriv x (lt_trans ha hx.1)).deriv]
      have h1 : 0 ≤ ω ^ 2 - (1 - ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2) :=
        sub_nonneg.mpr (hq x ⟨hx.1.le, hx.2.le.trans hx₀_le⟩)
      have h2 : 0 ≤ u x := mul_nonneg (Real.sqrt_nonneg x) (hJ_pos_lt x ⟨hx.1.le, hx.2⟩).le
      have h3 : 0 ≤ v x := (hv_pos x ⟨hx.1.le, hx.2.le.trans hx₀_le⟩).le
      positivity
  -- `u / v` has derivative `W / v^2 ≥ 0` on `[a, x₀]`, so `u(x₀)/v(x₀) ≥ u(a)/v(a) > 0`, contradicting `J ν x₀ ≤ 0`!
  have huv_mono : MonotoneOn (fun x => u x / v x) (Set.Icc a x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a x₀) ?_ ?_ ?_
    · intro x hx
      have hxv := hv_pos x ⟨hx.1, hx.2.trans hx₀_le⟩
      exact ((hu_deriv x (lt_of_lt_of_le ha hx.1)).div (hv_deriv x) hxv.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxv := hv_pos x ⟨hx.1.le, hx.2.le.trans hx₀_le⟩
      exact ((hu_deriv x (lt_trans ha hx.1)).div (hv_deriv x) hxv.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxv := hv_pos x ⟨hx.1.le, hx.2.le.trans hx₀_le⟩
      have hdiv := (hu_deriv x (lt_trans ha hx.1)).div (hv_deriv x) hxv.ne'
      change 0 ≤ deriv (u / v) x
      rw [hdiv.deriv]
      have hWx : 0 ≤ W x := by
        have hWa : 0 ≤ W a := by dsimp [W, u, up, v, vp]; simp only [sub_self, mul_zero, zero_add]; linarith
        exact hWa.trans (hW_mono ⟨le_rfl, ha_lt.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le)
      exact div_nonneg hWx (sq_nonneg _)
  have hle := huv_mono ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩ ha_lt.le
  have hua_pos : 0 < u a / v a :=
    div_pos (mul_pos (Real.sqrt_pos.mpr ha) hJa) (hv_pos a ⟨le_rfl, hab⟩)
  have hux₀_le : u x₀ / v x₀ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg x₀) hJ_x₀_le)
      (hv_pos x₀ ⟨ha_lt.le, hx₀_le⟩).le
  linarith

/-- Specialized Sturm comparison starting at `a = ν` with `φ = 0`. -/
lemma sturm_J_pos_from_nu {ν : ℕ} (hν : 1 ≤ ν) {b ω : ℝ} (hνb : (ν : ℝ) ≤ b) (hω : 0 < ω)
    (hω_bd : 1 - ((ν : ℝ) ^ 2 - 1 / 4) / b ^ 2 ≤ ω ^ 2)
    (harg : ω * (b - (ν : ℝ)) < Real.pi / 2) :
    ∀ x ∈ Set.Icc (ν : ℝ) b, 0 < J ν x := by
  have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hpos := J_pos_and_Jp_pos_on_Ioc_nu hν (ν : ℝ) ⟨hν0, le_rfl⟩
  refine sturm_J_pos (φ := 0) hν0 hνb hω ?_ hpos.1 (by linarith [Real.pi_pos]) (by linarith) ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hν0 hx.1
    have hnum : (0 : ℝ) ≤ (ν : ℝ) ^ 2 - 1 / 4 := by
      have : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      nlinarith
    have hdiv : ((ν : ℝ) ^ 2 - 1 / 4) / b ^ 2 ≤ ((ν : ℝ) ^ 2 - 1 / 4) / x ^ 2 :=
      div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ hx0.le hx.2 2)
    linarith
  · simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero]
    have hpos1 : 0 < J ν (ν : ℝ) := hpos.1
    have hpos2 : 0 < Jp ν (ν : ℝ) := hpos.2
    positivity

/-- If `J ν > 0` on `[a, b]` (`ν ≤ a ≤ b`) and `π (b Jp ν b)^2 / a ≤ 2`, then `π x (Jp ν x)^2 ≤ 2` on `[a, b]`. -/
lemma bound_on_Icc_of_J_pos {ν : ℕ} (hν : 1 ≤ ν) {a b : ℝ} (hνa : (ν : ℝ) ≤ a) (_hab : a ≤ b)
    (hJ : ∀ x ∈ Set.Icc a b, 0 < J ν x)
    (hb : Real.pi * (b * Jp ν b) ^ 2 / a ≤ 2) :
    ∀ x ∈ Set.Icc a b, Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le hν0 hνa) hx.1
  by_cases hJp : 0 ≤ Jp ν x
  · have hJx : 0 < J ν x := hJ x hx
    have hE := E2_le_two_div_pi hν hx0
    have hle : x * (Jp ν x) ^ 2 ≤ E2 ν x := by
      unfold E2
      have h1 : 0 ≤ J ν x * Jp ν x := mul_nonneg hJx.le hJp
      have h2 : 0 ≤ x - ((ν : ℝ) ^ 2 - 1 / 2) / x := by
        rw [sub_nonneg, div_le_iff₀ hx0]
        nlinarith [hνa, hx.1]
      have h3 : 0 ≤ (x - ((ν : ℝ) ^ 2 - 1 / 2) / x) * (J ν x) ^ 2 := by positivity
      linarith
    have := (le_div_iff₀ Real.pi_pos).mp (hle.trans hE)
    linarith
  · push Not at hJp
    have hg_anti : AntitoneOn (fun t => t * Jp ν t) (Set.Icc x b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x b) ?_ ?_ ?_
      · exact (continuous_id.mul (continuous_iff_continuousAt.mpr fun t => by
          rcases ν with _ | m
          · omega
          · exact ((hasDerivAt_J m t).sub (hasDerivAt_J (m + 2) t) |>.div_const 2).continuousAt)).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hx0 ht.1
        have h1 : HasDerivAt (fun s => s * Jp ν s) (-((t ^ 2 - (ν : ℝ) ^ 2) / t * J ν t)) t := by
          have := (hasDerivAt_id t).mul (hasDerivAt_Jp_ode ν ht0.ne')
          refine this.congr_deriv ?_
          simp only [id_eq]; field_simp [ht0.ne']; ring
        exact h1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hx0 ht.1
        have h1 : HasDerivAt (fun s => s * Jp ν s) (-((t ^ 2 - (ν : ℝ) ^ 2) / t * J ν t)) t := by
          have := (hasDerivAt_id t).mul (hasDerivAt_Jp_ode ν ht0.ne')
          refine this.congr_deriv ?_
          simp only [id_eq]; field_simp [ht0.ne']; ring
        rw [h1.deriv]
        have hJt : 0 < J ν t := hJ t ⟨hx.1.trans ht.1.le, ht.2.le⟩
        have hsub : 0 ≤ t ^ 2 - (ν : ℝ) ^ 2 := by nlinarith [hνa, hx.1, ht.1]
        have : 0 ≤ (t ^ 2 - (ν : ℝ) ^ 2) / t * J ν t := by positivity
        linarith
    have hle_b : b * Jp ν b ≤ x * Jp ν x := hg_anti ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2
    have hneg : x * Jp ν x < 0 := mul_neg_of_pos_of_neg hx0 hJp
    have hsq : (x * Jp ν x) ^ 2 ≤ (b * Jp ν b) ^ 2 := by nlinarith
    have ha0 : 0 < a := lt_of_lt_of_le hν0 hνa
    calc Real.pi * x * (Jp ν x) ^ 2 = Real.pi * (x * Jp ν x) ^ 2 / x := by field_simp [hx0.ne']
      _ ≤ Real.pi * (b * Jp ν b) ^ 2 / a := by
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) ha0 hx.1
      _ ≤ 2 := hb

/-- Combining WKB at `x₁` with `bound_on_Icc_of_J_pos`: if `r₁ ≤ ν * Qwkb ν x₁`, then `π (x₁ Jp ν x₁)^2 / ν ≤ 2`. -/
lemma endpoint_bound_from_wkb {ν : ℕ} (hν : 1 ≤ ν) {x₁ : ℝ} (hνx₁ : (ν : ℝ) < x₁)
    (hQ : Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2) ≤ (ν : ℝ) * Qwkb ν x₁) :
    Real.pi * (x₁ * Jp ν x₁) ^ 2 / (ν : ℝ) ≤ 2 := by
  have hν0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have ht : 0 < x₁ ^ 2 - (ν : ℝ) ^ 2 := by nlinarith
  set r₁ := Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr ht
  have hE := Ewkb_le_two_div_pi hν hνx₁
  have hE_lb : Qwkb ν x₁ * (x₁ * Jp ν x₁) ^ 2 / r₁ ≤ Ewkb ν x₁ := by
    unfold Ewkb; dsimp [r₁]
    have : 0 ≤ Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2) *
        (J ν x₁ + x₁ ^ 2 / (2 * (x₁ ^ 2 - (ν : ℝ) ^ 2) ^ 2) * (x₁ * Jp ν x₁)) ^ 2 := by positivity
    linarith
  have hdiv : (x₁ * Jp ν x₁) ^ 2 / (ν : ℝ) ≤ Qwkb ν x₁ * (x₁ * Jp ν x₁) ^ 2 / r₁ := by
    rw [div_le_div_iff₀ hν0 hr₁]
    have := mul_le_mul_of_nonneg_right hQ (sq_nonneg (x₁ * Jp ν x₁))
    linarith
  have hle : (x₁ * Jp ν x₁) ^ 2 / (ν : ℝ) ≤ 2 / Real.pi := hdiv.trans (hE_lb.trans hE)
  have := (le_div_iff₀ Real.pi_pos).mp hle
  rw [mul_div_assoc]; linarith

/-- Bound for `j = 0` (`J_1''`) for all `x ≥ 1`. -/
lemma j0_bound {x : ℝ} (hx : 1 ≤ x) :
    Real.pi * x * ((J 3 x - 3 * J 1 x) / 4) ^ 2 ≤ 2 := by
  by_cases hx11 : (11 / 10 : ℝ) ≤ x
  · have hle := (j0_le_E2 hx11).trans (E2_le_two_div_pi le_rfl (by linarith))
    have := (le_div_iff₀ Real.pi_pos).mp hle
    linarith
  · push Not at hx11
    have hx0 : 0 ≤ x := by linarith
    have hJ1_lo : 0 ≤ J 1 x := by
      have hle : partialJ 1 2 x ≤ J 1 x := partialJ_le_J 1 1 hx0 (by push_cast; nlinarith)
      have hpos : (0 : ℝ) ≤ partialJ 1 2 x := by
        unfold partialJ
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [termR, Nat.factorial]; nlinarith [pow_nonneg hx0 2]
      exact hpos.trans hle
    have hJ1_hi : J 1 x ≤ x / 2 := by
      have hle : J 1 x ≤ partialJ 1 1 x := J_le_partialJ 1 0 hx0 (by push_cast; nlinarith)
      simpa [partialJ, termR, Nat.factorial] using hle
    have hJ3_lo : 0 ≤ J 3 x := by
      have hle : partialJ 3 2 x ≤ J 3 x := partialJ_le_J 3 1 hx0 (by push_cast; nlinarith)
      have hpos : (0 : ℝ) ≤ partialJ 3 2 x := by
        unfold partialJ
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [termR, Nat.factorial]
        have hx2 : x ^ 2 ≤ 2 := by nlinarith
        nlinarith [pow_nonneg hx0 3]
      exact hpos.trans hle
    have hJ3_hi : J 3 x ≤ (x / 2) ^ 3 / 6 := by
      have hle : J 3 x ≤ partialJ 3 1 x := J_le_partialJ 3 0 hx0 (by push_cast; nlinarith)
      have heq : partialJ 3 1 x = (x / 2) ^ 3 / 6 := by
        unfold partialJ; rw [Finset.sum_range_one]; simp [termR, Nat.factorial]
      linarith
    have habs : |(J 3 x - 3 * J 1 x) / 4| ≤ 1 / 2 := by
      rw [abs_le]
      have hx3 : (x / 2) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      constructor <;> nlinarith
    have hsq : ((J 3 x - 3 * J 1 x) / 4) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs ((J 3 x - 3 * J 1 x) / 4), abs_nonneg ((J 3 x - 3 * J 1 x) / 4)]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpix : Real.pi * x ≤ 3.15 * (11 / 10) := by nlinarith
    nlinarith

set_option maxHeartbeats 400000 in
/-- Bound for all `ν ≥ 11` and all `x ≥ 1`. -/
lemma nu_ge_11_bound {ν : ℕ} (hν : 11 ≤ ν) {x : ℝ} (hx : 1 ≤ x) :
    Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  have hν1 : 1 ≤ ν := by omega
  have hνr : (11 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  by_cases hxν : x ≤ (ν : ℝ)
  · exact bound_on_Ioc_nu hν1 x ⟨by linarith, hxν⟩
  · push Not at hxν
    set s : ℝ := (ν : ℝ) ^ ((1 : ℝ) / 3)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (by linarith) _
    have hs3 : s ^ 3 = (ν : ℝ) := by
      dsimp [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hs_ge : (222 / 100 : ℝ) ≤ s := by
      by_contra hlt; push Not at hlt
      have : s ^ 3 < (222 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hs_pos.le (by norm_num)
      rw [hs3] at this; norm_num at this; linarith
    set t₁ : ℝ := (21 / 10 : ℝ) * s ^ 4
    have ht₁_pos : 0 < t₁ := by positivity
    set x₁ : ℝ := Real.sqrt ((ν : ℝ) ^ 2 + t₁)
    have hx₁_sq : x₁ ^ 2 = (ν : ℝ) ^ 2 + t₁ := Real.sq_sqrt (by positivity)
    have hνx₁ : (ν : ℝ) < x₁ := by
      have : (ν : ℝ) ^ 2 < x₁ ^ 2 := by rw [hx₁_sq]; linarith
      nlinarith [Real.sqrt_nonneg ((ν : ℝ) ^ 2 + t₁)]
    have ht₁_eq : x₁ ^ 2 - (ν : ℝ) ^ 2 = t₁ := by linarith
    have hu_bd : (1 + (ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2)) ^ 2 *
        (3 + 7 * ((ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2))) ≤ 2 * (ν : ℝ) ^ 2 := by
      rw [ht₁_eq]
      have hu_eq : (ν : ℝ) ^ 2 / t₁ = 10 * s ^ 2 / 21 := by
        rw [← hs3]; dsimp [t₁]; field_simp [hs_pos.ne']
      rw [hu_eq, ← hs3]
      have hs2 : (492 / 100 : ℝ) ≤ s ^ 2 := by nlinarith
      have hs4 : (492 / 100 : ℝ) * s ^ 2 ≤ s ^ 4 := by nlinarith
      have hs6 : (492 / 100 : ℝ) * s ^ 4 ≤ s ^ 6 := by nlinarith
      nlinarith
    by_cases hxx₁ : x₁ ≤ x
    · exact wkb_ge_of_u_bound hν1 hνx₁ hxx₁ hu_bd
    · push Not at hxx₁
      have hQ_bd : Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2) ≤ (ν : ℝ) * Qwkb ν x₁ := by
        rw [ht₁_eq]
        have hr₁_le : Real.sqrt t₁ ≤ (145 / 100 : ℝ) * s ^ 2 := by
          have : t₁ ≤ ((145 / 100 : ℝ) * s ^ 2) ^ 2 := by dsimp [t₁]; nlinarith [pow_nonneg hs_pos.le 4]
          calc Real.sqrt t₁ ≤ Real.sqrt (((145 / 100 : ℝ) * s ^ 2) ^ 2) := Real.sqrt_le_sqrt this
            _ = (145 / 100 : ℝ) * s ^ 2 := Real.sqrt_sq (by positivity)
        have hQ_eq : (ν : ℝ) * Qwkb ν x₁ =
            s ^ 3 * (1 - (s ^ 2 + 21 / 10) * (7 * s ^ 2 + 63 / 10) / (4 * (21 / 10) ^ 3 * s ^ 4)) := by
          unfold Qwkb
          rw [ht₁_eq, hx₁_sq, ← hs3]
          dsimp [t₁]
          field_simp [hs_pos.ne']
          ring
        rw [hQ_eq]
        have hnum_le : (s ^ 2 + 21 / 10) * (7 * s ^ 2 + 63 / 10) / (4 * (21 / 10) ^ 3 * s ^ 4) ≤ 32 / 100 := by
          rw [div_le_iff₀ (by positivity)]
          have hs2 : (492 / 100 : ℝ) ≤ s ^ 2 := by nlinarith
          have hs4 : (492 / 100 : ℝ) * s ^ 2 ≤ s ^ 4 := by nlinarith
          nlinarith
        have h1 : (68 / 100 : ℝ) * s ^ 3 ≤
            s ^ 3 * (1 - (s ^ 2 + 21 / 10) * (7 * s ^ 2 + 63 / 10) / (4 * (21 / 10) ^ 3 * s ^ 4)) := by
          nlinarith [pow_pos hs_pos 3]
        have h2 : (145 / 100 : ℝ) * s ^ 2 ≤ (68 / 100 : ℝ) * s ^ 3 := by
          nlinarith [sq_nonneg s]
        linarith
      set ω := Real.sqrt (1 - ((ν : ℝ) ^ 2 - 1 / 4) / x₁ ^ 2)
      have hω_sq_pos : 0 < 1 - ((ν : ℝ) ^ 2 - 1 / 4) / x₁ ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity), hx₁_sq]; linarith
      have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω_sq_pos
      have hω_sq : ω ^ 2 = 1 - ((ν : ℝ) ^ 2 - 1 / 4) / x₁ ^ 2 := Real.sq_sqrt hω_sq_pos.le
      have harg : ω * (x₁ - (ν : ℝ)) < Real.pi / 2 := by
        have hdiff_le : x₁ - (ν : ℝ) ≤ (21 / 20 : ℝ) * s := by
          have : (x₁ - (ν : ℝ)) * (x₁ + (ν : ℝ)) = t₁ := by nlinarith [ht₁_eq]
          have hsum : 2 * s ^ 3 ≤ x₁ + (ν : ℝ) := by linarith [hs3]
          have : (x₁ - (ν : ℝ)) * (2 * s ^ 3) ≤ t₁ := by nlinarith
          dsimp [t₁] at this
          have hmul : (x₁ - (ν : ℝ)) * (2 * s ^ 3) ≤ ((21 / 20 : ℝ) * s) * (2 * s ^ 3) := by linarith
          exact le_of_mul_le_mul_right hmul (by positivity)
        have hω2_le : ω ^ 2 ≤ (21 / 10 : ℝ) / s ^ 2 + 1 / (4 * s ^ 6) := by
          rw [hω_sq]
          have h1 : 1 - ((ν : ℝ) ^ 2 - 1 / 4) / x₁ ^ 2 = (t₁ + 1 / 4) / ((ν : ℝ) ^ 2 + t₁) := by
            rw [hx₁_sq]; field_simp [show (ν : ℝ) ^ 2 + t₁ ≠ 0 by positivity]; ring
          rw [h1]
          have h2 : (t₁ + 1 / 4) / ((ν : ℝ) ^ 2 + t₁) ≤ (t₁ + 1 / 4) / (ν : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          refine h2.trans_eq ?_
          rw [← hs3]; dsimp [t₁]; field_simp [hs_pos.ne']
        have hsq_lt : (ω * (x₁ - (ν : ℝ))) ^ 2 < (157 / 100 : ℝ) ^ 2 := by
          have hs2 : (492 / 100 : ℝ) ≤ s ^ 2 := by nlinarith
          have hs4 : (24 : ℝ) ≤ s ^ 4 := by nlinarith
          have hinv4 : 1 / (4 * s ^ 4) ≤ 1 / 96 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          have hprod : ((21 / 10 : ℝ) / s ^ 2 + 1 / (4 * s ^ 6)) * ((21 / 20 : ℝ) * s) ^ 2 =
              (441 / 400 : ℝ) * (21 / 10 + 1 / (4 * s ^ 4)) := by
            field_simp [hs_pos.ne']; ring
          have hdiff_sq : (x₁ - (ν : ℝ)) ^ 2 ≤ ((21 / 20 : ℝ) * s) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdiff_le 2
          calc (ω * (x₁ - (ν : ℝ))) ^ 2 = ω ^ 2 * (x₁ - (ν : ℝ)) ^ 2 := mul_pow _ _ 2
            _ ≤ ((21 / 10 : ℝ) / s ^ 2 + 1 / (4 * s ^ 6)) * ((21 / 20 : ℝ) * s) ^ 2 :=
                mul_le_mul hω2_le hdiff_sq (sq_nonneg _) (by positivity)
            _ = (441 / 400 : ℝ) * (21 / 10 + 1 / (4 * s ^ 4)) := hprod
            _ ≤ (441 / 400 : ℝ) * (21 / 10 + 1 / 96) := by gcongr
            _ < (157 / 100 : ℝ) ^ 2 := by norm_num
        have hlt157 : ω * (x₁ - (ν : ℝ)) < 157 / 100 := by
          nlinarith [mul_nonneg hω_pos.le (show 0 ≤ x₁ - (ν : ℝ) by linarith)]
        have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
        linarith
      have hJ_pos := sturm_J_pos_from_nu hν1 hνx₁.le hω_pos hω_sq.ge harg
      exact bound_on_Icc_of_J_pos hν1 le_rfl hνx₁.le hJ_pos (endpoint_bound_from_wkb hν1 hνx₁ hQ_bd)
        x ⟨hxν.le, hxx₁.le⟩

/-! ### Section 4b: Rational partial sums and small orders `ν = 1..10` -/

def termQ (m k : ℕ) (q : ℚ) : ℚ :=
  (-1 : ℚ) ^ k * (q / 2) ^ (2 * k + m) / ((k.factorial : ℚ) * (k + m).factorial)

def partialJQ (m : ℕ) : ℕ → ℚ → ℚ
  | 0, _ => 0
  | N + 1, q => partialJQ m N q + termQ m N q

lemma partialJQ_cast (m N : ℕ) (q : ℚ) : (partialJQ m N q : ℝ) = partialJ m N (q : ℝ) := by
  induction N with
  | zero => simp [partialJQ, partialJ]
  | succ N ih =>
    simp only [partialJQ, partialJ, Finset.sum_range_succ, Rat.cast_add]
    rw [ih]; unfold partialJ termQ termR; push_cast; rfl

lemma J_ge_partialJQ (m K : ℕ) (q : ℚ) (hq : 0 ≤ q)
    (hK : q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + m : ℕ) : ℚ)) :
    (partialJQ m (2 * K) q : ℝ) ≤ J m (q : ℝ) := by
  rw [partialJQ_cast]
  exact partialJ_le_J m K (by exact_mod_cast hq) (by exact_mod_cast hK)

lemma J_le_partialJQ (m K : ℕ) (q : ℚ) (hq : 0 ≤ q)
    (hK : q ^ 2 ≤ 4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + m : ℕ) : ℚ)) :
    J m (q : ℝ) ≤ (partialJQ m (2 * K + 1) q : ℝ) := by
  rw [partialJQ_cast]
  exact J_le_partialJ m K (by exact_mod_cast hq) (by exact_mod_cast hK)

lemma Jp_bounds_of_partialJQ (m K : ℕ) (hm : 1 ≤ m) (q : ℚ) (hq : 0 ≤ q)
    (hK : q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + m : ℕ) : ℚ)) :
    (((partialJQ (m - 1) (2 * K) q - partialJQ (m + 1) (2 * K + 1) q) / 2 : ℚ) : ℝ) ≤ Jp m (q : ℝ) ∧
    Jp m (q : ℝ) ≤ (((partialJQ (m - 1) (2 * K + 1) q - partialJQ (m + 1) (2 * K) q) / 2 : ℚ) : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + n : ℕ) : ℚ) := by
    simpa [show 2 * K + (n + 1) = 2 * K + 1 + n by omega] using hK
  have h2 : q ^ 2 ≤ 4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + n : ℕ) : ℚ) := by
    have : 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + n : ℕ) : ℚ) ≤
        4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + n : ℕ) : ℚ) := by
      have ha : ((2 * K + 1 : ℕ) : ℚ) ≤ ((2 * K + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * K + 2)
      have hb : ((2 * K + 1 + n : ℕ) : ℚ) ≤ ((2 * K + 2 + n : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K + 1 + n ≤ 2 * K + 2 + n)
      nlinarith [Nat.cast_nonneg (α := ℚ) (2 * K + 1)]
    exact h1.trans this
  have h3 : q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + (n + 2) : ℕ) : ℚ) := by
    have : 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + n : ℕ) : ℚ) ≤
        4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + (n + 2) : ℕ) : ℚ) := by
      have hb : ((2 * K + 1 + n : ℕ) : ℚ) ≤ ((2 * K + 1 + (n + 2) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * K + 1 + n ≤ 2 * K + 1 + (n + 2))
      nlinarith [Nat.cast_nonneg (α := ℚ) (2 * K + 1)]
    exact h1.trans this
  have h4 : q ^ 2 ≤ 4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + (n + 2) : ℕ) : ℚ) := by
    have : 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + (n + 2) : ℕ) : ℚ) ≤
        4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + (n + 2) : ℕ) : ℚ) := by
      have ha : ((2 * K + 1 : ℕ) : ℚ) ≤ ((2 * K + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * K + 2)
      have hb : ((2 * K + 1 + (n + 2) : ℕ) : ℚ) ≤ ((2 * K + 2 + (n + 2) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * K + 1 + (n + 2) ≤ 2 * K + 2 + (n + 2))
      nlinarith [Nat.cast_nonneg (α := ℚ) (2 * K + 1)]
    exact h3.trans this
  have hloM := J_ge_partialJQ n K q hq h1
  have hhiM := J_le_partialJQ n K q hq h2
  have hloP := J_ge_partialJQ (n + 2) K q hq h3
  have hhiP := J_le_partialJQ (n + 2) K q hq h4
  simp only [Nat.add_sub_cancel, Jp, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
  constructor <;> linarith

abbrev checkJpEndpointQ (m K : ℕ) (a b : ℚ) : Prop :=
  0 < a ∧ 0 ≤ b ∧ b ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + m : ℕ) : ℚ) ∧
  (31416 / 10000 : ℚ) * (b * ((partialJQ (m - 1) (2 * K) b - partialJQ (m + 1) (2 * K + 1) b) / 2)) ^ 2 / a ≤ 2 ∧
  (31416 / 10000 : ℚ) * (b * ((partialJQ (m - 1) (2 * K + 1) b - partialJQ (m + 1) (2 * K) b) / 2)) ^ 2 / a ≤ 2

lemma endpoint_bound_of_checkJpEndpointQ {m K : ℕ} (hm : 1 ≤ m) {a b : ℚ}
    (hchk : checkJpEndpointQ m K a b) :
    Real.pi * ((b : ℝ) * Jp m (b : ℝ)) ^ 2 / (a : ℝ) ≤ 2 := by
  rcases hchk with ⟨ha, hb, hK, hbd1, hbd2⟩
  have hjp := Jp_bounds_of_partialJQ m K hm b hb hK
  set loJp : ℚ := (partialJQ (m - 1) (2 * K) b - partialJQ (m + 1) (2 * K + 1) b) / 2
  set hiJp : ℚ := (partialJQ (m - 1) (2 * K + 1) b - partialJQ (m + 1) (2 * K) b) / 2
  have hsq_le : (Jp m (b : ℝ)) ^ 2 ≤ max ((loJp : ℝ) ^ 2) ((hiJp : ℝ) ^ 2) := by
    by_cases h0 : 0 ≤ Jp m (b : ℝ)
    · have : (Jp m (b : ℝ)) ^ 2 ≤ (hiJp : ℝ) ^ 2 := by nlinarith [hjp.2]
      exact this.trans (le_max_right _ _)
    · push Not at h0
      have : (Jp m (b : ℝ)) ^ 2 ≤ (loJp : ℝ) ^ 2 := by nlinarith [hjp.1]
      exact this.trans (le_max_left _ _)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4; linarith
  have hbd1R : (31416 / 10000 : ℝ) * ((b : ℝ) * (loJp : ℝ)) ^ 2 / (a : ℝ) ≤ 2 := by
    have h0 : (((31416 / 10000 : ℚ) * (b * loJp) ^ 2 / a : ℚ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hbd1
    simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using h0
  have hbd2R : (31416 / 10000 : ℝ) * ((b : ℝ) * (hiJp : ℝ)) ^ 2 / (a : ℝ) ≤ 2 := by
    have h0 : (((31416 / 10000 : ℚ) * (b * hiJp) ^ 2 / a : ℚ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hbd2
    simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using h0
  rcases le_total ((loJp : ℝ) ^ 2) ((hiJp : ℝ) ^ 2) with hlr | hlr
  · rw [max_eq_right hlr] at hsq_le
    have hmul : ((b : ℝ) * Jp m (b : ℝ)) ^ 2 ≤ ((b : ℝ) * (hiJp : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    exact (by gcongr : Real.pi * ((b : ℝ) * Jp m (b : ℝ)) ^ 2 / (a : ℝ) ≤
      (31416 / 10000 : ℝ) * ((b : ℝ) * (hiJp : ℝ)) ^ 2 / (a : ℝ)).trans hbd2R
  · rw [max_eq_left hlr] at hsq_le
    have hmul : ((b : ℝ) * Jp m (b : ℝ)) ^ 2 ≤ ((b : ℝ) * (loJp : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    exact (by gcongr : Real.pi * ((b : ℝ) * Jp m (b : ℝ)) ^ 2 / (a : ℝ) ≤
      (31416 / 10000 : ℝ) * ((b : ℝ) * (loJp : ℝ)) ^ 2 / (a : ℝ)).trans hbd1R

lemma J_ge_of_Q (m K : ℕ) (q c : ℚ)
    (h : 0 ≤ q ∧ q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + 1 + m : ℕ) : ℚ) ∧ c ≤ partialJQ m (2 * K) q) :
    (c : ℝ) ≤ J m (q : ℝ) :=
  (by exact_mod_cast h.2.2 : (c : ℝ) ≤ (partialJQ m (2 * K) q : ℝ)).trans (J_ge_partialJQ m K q h.1 h.2.1)

lemma J_le_of_Q (m K : ℕ) (q c : ℚ)
    (h : 0 ≤ q ∧ q ^ 2 ≤ 4 * ((2 * K + 2 : ℕ) : ℚ) * ((2 * K + 2 + m : ℕ) : ℚ) ∧ partialJQ m (2 * K + 1) q ≤ c) :
    J m (q : ℝ) ≤ (c : ℝ) :=
  (J_le_partialJQ m K q h.1 h.2.1).trans (by exact_mod_cast h.2.2)

lemma Jp_ge_of_Q (m K : ℕ) (hm : 1 ≤ m) (q c : ℚ)
    (h : 0 ≤ q ∧ q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + m : ℕ) : ℚ) ∧
      c ≤ (partialJQ (m - 1) (2 * K) q - partialJQ (m + 1) (2 * K + 1) q) / 2) :
    (c : ℝ) ≤ Jp m (q : ℝ) :=
  (by exact_mod_cast h.2.2 : (c : ℝ) ≤ _).trans (Jp_bounds_of_partialJQ m K hm q h.1 h.2.1).1

lemma Jp_le_of_Q (m K : ℕ) (hm : 1 ≤ m) (q c : ℚ)
    (h : 0 ≤ q ∧ q ^ 2 ≤ 4 * ((2 * K + 1 : ℕ) : ℚ) * ((2 * K + m : ℕ) : ℚ) ∧
      (partialJQ (m - 1) (2 * K + 1) q - partialJQ (m + 1) (2 * K) q) / 2 ≤ c) :
    Jp m (q : ℝ) ≤ (c : ℝ) :=
  (Jp_bounds_of_partialJQ m K hm q h.1 h.2.1).2.trans (by exact_mod_cast h.2.2)

/-- Helper for `ν = 9, 10`: closes all `x ≥ 1` from WKB + Sturm at a rational `x₁`. -/
lemma nu_wkb_sturm_bound {ν : ℕ} (hν : 1 ≤ ν) (x₁ ω : ℝ) (hνx₁ : (ν : ℝ) < x₁) (hω : 0 < ω)
    (hu : (1 + (ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2)) ^ 2 *
          (3 + 7 * ((ν : ℝ) ^ 2 / (x₁ ^ 2 - (ν : ℝ) ^ 2))) ≤ 2 * (ν : ℝ) ^ 2)
    (hQ : x₁ ^ 2 - (ν : ℝ) ^ 2 ≤ ((ν : ℝ) * Qwkb ν x₁) ^ 2)
    (hQ_nn : 0 ≤ Qwkb ν x₁)
    (hω_bd : 1 - ((ν : ℝ) ^ 2 - 1 / 4) / x₁ ^ 2 ≤ ω ^ 2)
    (harg : ω * (x₁ - (ν : ℝ)) < 157 / 100) :
    ∀ {x : ℝ}, 1 ≤ x → Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  intro x hx
  by_cases hxν : x ≤ (ν : ℝ)
  · exact bound_on_Ioc_nu hν x ⟨by linarith, hxν⟩
  · push Not at hxν
    by_cases hxx₁ : x₁ ≤ x
    · exact wkb_ge_of_u_bound hν hνx₁ hxx₁ hu
    · push Not at hxx₁
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hJ_pos := sturm_J_pos_from_nu hν hνx₁.le hω hω_bd (by linarith)
      have hQr : Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2) ≤ (ν : ℝ) * Qwkb ν x₁ := by
        calc Real.sqrt (x₁ ^ 2 - (ν : ℝ) ^ 2) ≤ Real.sqrt (((ν : ℝ) * Qwkb ν x₁) ^ 2) := Real.sqrt_le_sqrt hQ
          _ = (ν : ℝ) * Qwkb ν x₁ := Real.sqrt_sq (by positivity)
      exact bound_on_Icc_of_J_pos hν le_rfl hνx₁.le hJ_pos (endpoint_bound_from_wkb hν hνx₁ hQr)
        x ⟨hxν.le, hxx₁.le⟩

lemma nu_9_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 9 x) ^ 2 ≤ 2 :=
  nu_wkb_sturm_bound (ν := 9) (by norm_num) (1114 / 100) (60 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by unfold Qwkb; norm_num)
    (by unfold Qwkb; norm_num) (by norm_num) (by norm_num) hx

lemma nu_10_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 10 x) ^ 2 ≤ 2 :=
  nu_wkb_sturm_bound (ν := 10) (by norm_num) (1206 / 100) (57 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by unfold Qwkb; norm_num)
    (by unfold Qwkb; norm_num) (by norm_num) (by norm_num) hx

/-- Helper for `ν = 3..8`: closes all `x ≥ 1` from WKB + Sturm + single-point `checkJpEndpointQ`. -/
lemma nu_small_bound {ν K : ℕ} (hν : 1 ≤ ν) (x₁ : ℚ) (ω : ℝ)
    (hνx₁ : (ν : ℝ) < (x₁ : ℝ)) (hω : 0 < ω)
    (hu : (1 + (ν : ℝ) ^ 2 / ((x₁ : ℝ) ^ 2 - (ν : ℝ) ^ 2)) ^ 2 *
          (3 + 7 * ((ν : ℝ) ^ 2 / ((x₁ : ℝ) ^ 2 - (ν : ℝ) ^ 2))) ≤ 2 * (ν : ℝ) ^ 2)
    (hω_bd : 1 - ((ν : ℝ) ^ 2 - 1 / 4) / (x₁ : ℝ) ^ 2 ≤ ω ^ 2)
    (harg : ω * ((x₁ : ℝ) - (ν : ℝ)) < 157 / 100)
    (hchk : checkJpEndpointQ ν K (ν : ℚ) x₁) :
    ∀ {x : ℝ}, 1 ≤ x → Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  intro x hx
  by_cases hxν : x ≤ (ν : ℝ)
  · exact bound_on_Ioc_nu hν x ⟨by linarith, hxν⟩
  · push Not at hxν
    by_cases hxx₁ : (x₁ : ℝ) ≤ x
    · exact wkb_ge_of_u_bound hν hνx₁ hxx₁ hu
    · push Not at hxx₁
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hJ_pos := sturm_J_pos_from_nu hν hνx₁.le hω hω_bd (by linarith)
      have hend := endpoint_bound_of_checkJpEndpointQ hν hchk
      simp only [Rat.cast_natCast] at hend
      exact bound_on_Icc_of_J_pos hν le_rfl hνx₁.le hJ_pos hend x ⟨hxν.le, hxx₁.le⟩

lemma nu_3_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 3 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 3) (K := 3) (by norm_num) (495 / 100) (803 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

lemma nu_4_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 4 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 4) (K := 3) (by norm_num) 6 (76 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

lemma nu_5_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 5 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 5) (K := 3) (by norm_num) 7 (71 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

lemma nu_6_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 6 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 6) (K := 4) (by norm_num) 8 (67 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

lemma nu_7_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 7 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 7) (K := 4) (by norm_num) 9 (64 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

lemma nu_8_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 8 x) ^ 2 ≤ 2 :=
  nu_small_bound (ν := 8) (K := 4) (by norm_num) 10 (61 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) hx

/-- Lyapunov functional for `ν = 2` on `x ≥ 4`. -/
noncomputable def Q2 (x : ℝ) : ℝ :=
  (x + 1 / (2 * x)) * (Jp 2 x) ^ 2 + 2 * (1 / 2 + 9 / (10 * x ^ 2)) * J 2 x * Jp 2 x +
    (x - 3 / x) * (J 2 x) ^ 2

private lemma hasDerivAt_Q2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Q2
      ((3 / (10 * x ^ 2)) * (Jp 2 x) ^ 2 - (7 / (5 * x ^ 3)) * J 2 x * Jp 2 x +
        (26 / (5 * x ^ 2) + 36 / (5 * x ^ 4)) * (J 2 x) ^ 2) x := by
  have hJ := hasDerivAt_J 2 x
  have hJp := hasDerivAt_Jp_ode 2 hx
  have hc : HasDerivAt (fun t => t + 1 / (2 * t)) (1 - 1 / (2 * x ^ 2)) x := by
    have h1 : HasDerivAt (fun t => 1 / (2 * t)) (-1 / (2 * x ^ 2)) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).const_mul 2) (by positivity)).congr_deriv ?_
      simp only [id_eq]; field_simp [hx]; ring
    exact ((hasDerivAt_id x).add h1).congr_deriv (by ring)
  have ha : HasDerivAt (fun t => 2 * (1 / 2 + 9 / (10 * t ^ 2))) (-18 / (5 * x ^ 3)) x := by
    have h1 : HasDerivAt (fun t => 9 / (10 * t ^ 2)) (-9 / (5 * x ^ 3)) x := by
      have hden : HasDerivAt (fun t => 10 * t ^ 2) (20 * x) x := by
        refine ((hasDerivAt_pow 2 x).const_mul 10).congr_deriv ?_; ring
      refine ((hasDerivAt_const x (9 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp [hx]; ring
    exact (((hasDerivAt_const x (1 / 2 : ℝ)).add h1).const_mul 2).congr_deriv (by ring)
  have hb : HasDerivAt (fun t => t - 3 / t) (1 + 3 / x ^ 2) x := by
    have h1 : HasDerivAt (fun t => 3 / t) (-3 / x ^ 2) x := by
      refine ((hasDerivAt_const x (3 : ℝ)).div (hasDerivAt_id x) hx).congr_deriv ?_
      simp only [id_eq]; field_simp [hx]; ring
    exact ((hasDerivAt_id x).sub h1).congr_deriv (by ring)
  have h1 := hc.mul (hJp.pow 2)
  have h2 := (ha.mul hJ).mul hJp
  have h3 := hb.mul (hJ.pow 2)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hx]
  ring

private lemma Q2_le_two_div_pi {x : ℝ} (hx : 0 < x) : Q2 x ≤ 2 / Real.pi := by
  have hmono : MonotoneOn Q2 (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hasDerivAt_Q2 (ne_of_gt ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_Q2 (ne_of_gt (by simpa [interior_Ioi] using ht))).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht0 : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hasDerivAt_Q2 ht0.ne').deriv]
    set u := Jp 2 t; set v := J 2 t
    have hsq : (3 / (10 * t ^ 2)) * u ^ 2 - (7 / (5 * t ^ 3)) * v * u +
        (26 / (5 * t ^ 2) + 36 / (5 * t ^ 4)) * v ^ 2 =
        (3 / (10 * t ^ 2)) * (u - (7 / (3 * t)) * v) ^ 2 +
        (26 / (5 * t ^ 2) + 167 / (30 * t ^ 4)) * v ^ 2 := by
      field_simp [ht0.ne']; ring
    rw [hsq]; positivity
  obtain ⟨L, _, hL⟩ := exists_energy_limit_zero
  have hE := E2_tendsto_limit hL 2 (by norm_num)
  have hJp := energy_Jp_tendsto hL 2 (by norm_num)
  have hbdd : ∀ᶠ t in atTop, t * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) ≤ L + 1 :=
    hJp.eventually (ge_mem_nhds (by linarith))
  have hdiff : Tendsto (fun t => Q2 t - E2 2 t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 4 * (L + 1) / t ^ 2) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (1 : ℝ)] with t ht ht1
      have ht0 : 0 < t := by linarith
      have halg : Q2 t - E2 2 t =
          1 / (2 * t) * (Jp 2 t) ^ 2 + 9 / (5 * t ^ 2) * J 2 t * Jp 2 t + 1 / (2 * t) * (J 2 t) ^ 2 := by
        unfold Q2 E2; push_cast; field_simp [ht0.ne']; ring
      rw [Real.norm_eq_abs, halg]
      have hcross : |J 2 t * Jp 2 t| ≤ (J 2 t) ^ 2 + (Jp 2 t) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|J 2 t| - |Jp 2 t|), sq_abs (J 2 t), sq_abs (Jp 2 t)]
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have h1 : |1 / (2 * t) * (Jp 2 t) ^ 2 + 9 / (5 * t ^ 2) * J 2 t * Jp 2 t + 1 / (2 * t) * (J 2 t) ^ 2| ≤
          (4 / t) * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) := by
        have ha : |1 / (2 * t) * (Jp 2 t) ^ 2| = 1 / (2 * t) * (Jp 2 t) ^ 2 := abs_of_nonneg (by positivity)
        have hb : |1 / (2 * t) * (J 2 t) ^ 2| = 1 / (2 * t) * (J 2 t) ^ 2 := abs_of_nonneg (by positivity)
        have hc : |9 / (5 * t ^ 2) * J 2 t * Jp 2 t| ≤ 9 / (5 * t) * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) := by
          rw [mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < 9 / (5 * t ^ 2))]
          have hdiv : 9 / (5 * t ^ 2) ≤ 9 / (5 * t) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          exact mul_le_mul hdiv hcross (abs_nonneg _) (by positivity)
        have htri : |1 / (2 * t) * (Jp 2 t) ^ 2 + 9 / (5 * t ^ 2) * J 2 t * Jp 2 t + 1 / (2 * t) * (J 2 t) ^ 2| ≤
            |1 / (2 * t) * (Jp 2 t) ^ 2| + |9 / (5 * t ^ 2) * J 2 t * Jp 2 t| + |1 / (2 * t) * (J 2 t) ^ 2| := by
          linarith [abs_add_le (1 / (2 * t) * (Jp 2 t) ^ 2 + 9 / (5 * t ^ 2) * J 2 t * Jp 2 t) (1 / (2 * t) * (J 2 t) ^ 2),
            abs_add_le (1 / (2 * t) * (Jp 2 t) ^ 2) (9 / (5 * t ^ 2) * J 2 t * Jp 2 t)]
        rw [ha, hb] at htri
        have hsum_nn : 0 ≤ (J 2 t) ^ 2 + (Jp 2 t) ^ 2 := by positivity
        have : 1 / (2 * t) * (Jp 2 t) ^ 2 + 9 / (5 * t) * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) + 1 / (2 * t) * (J 2 t) ^ 2 =
            23 / (10 * t) * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) := by ring
        have h23 : 23 / (10 * t) ≤ 4 / t := div_le_div_iff₀ (by positivity) ht0 |>.mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right h23 hsum_nn]
      have h2 : (4 / t) * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2) = 4 / t ^ 2 * (t * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2)) := by
        field_simp [ht0.ne']
      calc _ ≤ 4 / t ^ 2 * (t * ((J 2 t) ^ 2 + (Jp 2 t) ^ 2)) := h2 ▸ h1
        _ ≤ 4 / t ^ 2 * (L + 1) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 4 * (L + 1) / t ^ 2 := by ring
    · have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa using tendsto_const_nhds.div_atTop hpow
  have hQt : Tendsto Q2 atTop (𝓝 L) := by
    simpa using hE.add hdiff
  exact (ge_of_tendsto hQt (eventually_ge_atTop x |>.mono fun _ hy => hmono hx (lt_of_lt_of_le hx hy) hy)).trans
    (energy_limit_le_two_div_pi hL)

lemma nu_2_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 2 x) ^ 2 ≤ 2 := by
  by_cases hx2 : x ≤ 2
  · exact bound_on_Ioc_nu (by norm_num) x ⟨by linarith, hx2⟩
  · push Not at hx2
    by_cases hx4 : 4 ≤ x
    · have hx0 : 0 < x := by linarith
      have hQ_lb : x * (Jp 2 x) ^ 2 ≤ Q2 x := by
        unfold Q2
        set u := Jp 2 x; set v := J 2 x
        have hdiff : (x + 1 / (2 * x)) * u ^ 2 + 2 * (1 / 2 + 9 / (10 * x ^ 2)) * v * u +
            (x - 3 / x) * v ^ 2 - x * u ^ 2 =
            1 / (2 * x) * (u + (x + 9 / (5 * x)) * v) ^ 2 +
            (x / 2 - 24 / (5 * x) - 81 / (50 * x ^ 3)) * v ^ 2 := by
          field_simp [hx0.ne']; ring
        have hcoef : 0 ≤ x / 2 - 24 / (5 * x) - 81 / (50 * x ^ 3) := by
          have hx2' : 16 ≤ x ^ 2 := by nlinarith
          have hx4' : 256 ≤ x ^ 4 := by nlinarith
          have : x / 2 - 24 / (5 * x) - 81 / (50 * x ^ 3) =
              (25 * x ^ 4 - 240 * x ^ 2 - 81) / (50 * x ^ 3) := by field_simp [hx0.ne']; ring
          rw [this]
          exact div_nonneg (by nlinarith) (by positivity)
        have hnn : 0 ≤ 1 / (2 * x) * (u + (x + 9 / (5 * x)) * v) ^ 2 +
            (x / 2 - 24 / (5 * x) - 81 / (50 * x ^ 3)) * v ^ 2 := by positivity
        linarith
      have hle := hQ_lb.trans (Q2_le_two_div_pi hx0)
      have := (le_div_iff₀ Real.pi_pos).mp hle
      linarith
    · push Not at hx4
      have hJ_pos : ∀ t ∈ Set.Icc (2 : ℝ) 4, 0 < J 2 t := by
        intro t ht
        have hle : partialJ 2 4 t ≤ J 2 t := partialJ_le_J 2 2 (by linarith [ht.1]) (by push_cast; nlinarith [ht.1, ht.2])
        have hpos : 0 < partialJ 2 4 t := by
          unfold partialJ
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, termR, Nat.factorial]
          set z := (t / 2) ^ 2
          have hz1 : 1 ≤ z := by dsimp [z]; nlinarith [ht.1]
          have hz4 : z ≤ 4 := by dsimp [z]; nlinarith [ht.1, ht.2]
          have hpoly : (-1 : ℝ) ^ 0 * (t / 2) ^ (2 * 0 + 2) / ((1 : ℕ) * (2 : ℕ)) +
              (-1 : ℝ) ^ 1 * (t / 2) ^ (2 * 1 + 2) / ((1 : ℕ) * (6 : ℕ)) +
              (-1 : ℝ) ^ 2 * (t / 2) ^ (2 * 2 + 2) / ((2 : ℕ) * (24 : ℕ)) +
              (-1 : ℝ) ^ 3 * (t / 2) ^ (2 * 3 + 2) / ((6 : ℕ) * (120 : ℕ)) =
              z / 720 * ((4 - z) * ((z - 11 / 2) ^ 2 + 183 / 4) + 56) := by
            dsimp [z]; push_cast; ring
          rw [hpoly]
          have h1 : 0 ≤ (4 - z) * ((z - 11 / 2) ^ 2 + 183 / 4) := mul_nonneg (by linarith) (by positivity)
          positivity
        exact lt_of_lt_of_le hpos hle
      have hend : Real.pi * ((4 : ℝ) * Jp 2 4) ^ 2 / 2 ≤ 2 := by
        have := endpoint_bound_of_checkJpEndpointQ (m := 2) (K := 3) (a := 2) (b := 4) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
        simpa using this
      exact bound_on_Icc_of_J_pos (ν := 2) (by norm_num) (by norm_num) (by norm_num) hJ_pos hend
        x ⟨hx2.le, hx4.le⟩

/-- Lyapunov functional for `ν = 1` on `x ≥ 5`. -/
noncomputable def Q1 (x : ℝ) : ℝ :=
  (x + 8 / (25 * x) - 23 / (20 * x ^ 3)) * (Jp 1 x) ^ 2 +
    2 * (1 / 2 + 49 / (100 * x ^ 2)) * J 1 x * Jp 1 x +
    (x - 9 / (50 * x)) * (J 1 x) ^ 2

private lemma hasDerivAt_Q1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Q1
      ((1 / (50 * x ^ 2) + 23 / (4 * x ^ 4)) * (Jp 1 x) ^ 2 - (23 / (10 * x ^ 5)) * J 1 x * Jp 1 x +
        (1 / (5 * x ^ 2) + 49 / (50 * x ^ 4)) * (J 1 x) ^ 2) x := by
  have hJ := hasDerivAt_J 1 x
  have hJp := hasDerivAt_Jp_ode 1 hx
  have hc : HasDerivAt (fun t => t + 8 / (25 * t) - 23 / (20 * t ^ 3))
      (1 - 8 / (25 * x ^ 2) + 69 / (20 * x ^ 4)) x := by
    have h1 : HasDerivAt (fun t => 8 / (25 * t)) (-8 / (25 * x ^ 2)) x := by
      refine ((hasDerivAt_const x (8 : ℝ)).div ((hasDerivAt_id x).const_mul 25) (by positivity)).congr_deriv ?_
      simp only [id_eq]; field_simp [hx]; ring
    have h2 : HasDerivAt (fun t => 23 / (20 * t ^ 3)) (-69 / (20 * x ^ 4)) x := by
      have hden : HasDerivAt (fun t => 20 * t ^ 3) (60 * x ^ 2) x := by
        refine ((hasDerivAt_pow 3 x).const_mul 20).congr_deriv ?_; ring
      refine ((hasDerivAt_const x (23 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp [hx]; ring
    exact (((hasDerivAt_id x).add h1).sub h2).congr_deriv (by ring)
  have ha : HasDerivAt (fun t => 2 * (1 / 2 + 49 / (100 * t ^ 2))) (-49 / (25 * x ^ 3)) x := by
    have h1 : HasDerivAt (fun t => 49 / (100 * t ^ 2)) (-49 / (50 * x ^ 3)) x := by
      have hden : HasDerivAt (fun t => 100 * t ^ 2) (200 * x) x := by
        refine ((hasDerivAt_pow 2 x).const_mul 100).congr_deriv ?_; ring
      refine ((hasDerivAt_const x (49 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp [hx]; ring
    exact (((hasDerivAt_const x (1 / 2 : ℝ)).add h1).const_mul 2).congr_deriv (by ring)
  have hb : HasDerivAt (fun t => t - 9 / (50 * t)) (1 + 9 / (50 * x ^ 2)) x := by
    have h1 : HasDerivAt (fun t => 9 / (50 * t)) (-9 / (50 * x ^ 2)) x := by
      refine ((hasDerivAt_const x (9 : ℝ)).div ((hasDerivAt_id x).const_mul 50) (by positivity)).congr_deriv ?_
      simp only [id_eq]; field_simp [hx]; ring
    exact ((hasDerivAt_id x).sub h1).congr_deriv (by ring)
  have h1 := hc.mul (hJp.pow 2)
  have h2 := (ha.mul hJ).mul hJp
  have h3 := hb.mul (hJ.pow 2)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_one, one_pow]
  field_simp [hx]
  ring

private lemma Q1_le_two_div_pi {x : ℝ} (hx : 1 ≤ x) : Q1 x ≤ 2 / Real.pi := by
  have hmono : MonotoneOn Q1 (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hasDerivAt_Q1 (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_Q1 (by rw [interior_Ici] at ht; linarith [Set.mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [(hasDerivAt_Q1 ht0.ne').deriv]
    set A := 1 / (50 * t ^ 2) + 23 / (4 * t ^ 4)
    set B := -(23 / (20 * t ^ 5))
    set C := 1 / (5 * t ^ 2) + 49 / (50 * t ^ 4)
    have hA : 0 < A := by positivity
    have hdisc : 0 ≤ A * C - B ^ 2 := by
      have heq : A * C - B ^ 2 =
          (1 / 250 * t ^ 6 + 731 / 625 * t ^ 4 + 1127 / 200 * t ^ 2 - 529 / 400) / t ^ 10 := by
        dsimp [A, B, C]; field_simp [ht0.ne']; ring
      rw [heq]
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      exact div_nonneg (by nlinarith [pow_nonneg ht0.le 4, pow_nonneg ht0.le 6]) (by positivity)
    have hquad : A * (Jp 1 t) ^ 2 + 2 * B * J 1 t * Jp 1 t + C * (J 1 t) ^ 2 =
        A * (Jp 1 t + B / A * J 1 t) ^ 2 + (A * C - B ^ 2) / A * (J 1 t) ^ 2 := by
      field_simp [hA.ne']; ring
    have hgoal : (1 / (50 * t ^ 2) + 23 / (4 * t ^ 4)) * (Jp 1 t) ^ 2 -
        (23 / (10 * t ^ 5)) * J 1 t * Jp 1 t + (1 / (5 * t ^ 2) + 49 / (50 * t ^ 4)) * (J 1 t) ^ 2 =
        A * (Jp 1 t) ^ 2 + 2 * B * J 1 t * Jp 1 t + C * (J 1 t) ^ 2 := by dsimp [A, B, C]; ring
    rw [hgoal, hquad]
    positivity
  obtain ⟨L, _, hL⟩ := exists_energy_limit_zero
  have hE := E2_tendsto_limit hL 1 le_rfl
  have hJp := energy_Jp_tendsto hL 1 le_rfl
  have hbdd : ∀ᶠ t in atTop, t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) ≤ L + 1 :=
    hJp.eventually (ge_mem_nhds (by linarith))
  have hdiff : Tendsto (fun t => Q1 t - E2 1 t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 4 * (L + 1) / t ^ 2) ?_ ?_
    · filter_upwards [hbdd, eventually_ge_atTop (1 : ℝ)] with t ht ht1
      have ht0 : 0 < t := by linarith
      have halg : Q1 t - E2 1 t =
          (8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2 +
            49 / (50 * t ^ 2) * J 1 t * Jp 1 t + 8 / (25 * t) * (J 1 t) ^ 2 := by
        unfold Q1 E2; push_cast; field_simp [ht0.ne']; ring
      rw [Real.norm_eq_abs, halg]
      have hcross : |J 1 t * Jp 1 t| ≤ (J 1 t) ^ 2 + (Jp 1 t) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|J 1 t| - |Jp 1 t|), sq_abs (J 1 t), sq_abs (Jp 1 t)]
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have ht3 : t ≤ t ^ 3 := by nlinarith
      have ha : |(8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2| ≤ 2 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Jp 1 t))]
        have hcoef : |8 / (25 * t) - 23 / (20 * t ^ 3)| ≤ 2 / t := by
          have h1 : 8 / (25 * t) ≤ 2 / t := by rw [div_le_div_iff₀ (by positivity) ht0]; linarith
          have h2 : 23 / (20 * t ^ 3) ≤ 23 / (20 * t) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          have h2' : 23 / (20 * t) ≤ 2 / t := by rw [div_le_div_iff₀ (by positivity) ht0]; linarith
          rw [abs_le]; constructor <;> linarith [show (0 : ℝ) < 8 / (25 * t) by positivity, show (0 : ℝ) < 23 / (20 * t ^ 3) by positivity]
        exact mul_le_mul hcoef (by linarith [sq_nonneg (J 1 t)]) (sq_nonneg _) (by positivity)
      have hb : |49 / (50 * t ^ 2) * J 1 t * Jp 1 t| ≤ 1 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < 49 / (50 * t ^ 2))]
        have hdiv : 49 / (50 * t ^ 2) ≤ 1 / t := by
          rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
        exact mul_le_mul hdiv hcross (abs_nonneg _) (by positivity)
      have hc : |8 / (25 * t) * (J 1 t) ^ 2| ≤ 1 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have hdiv : 8 / (25 * t) ≤ 1 / t := by rw [div_le_div_iff₀ (by positivity) ht0]; linarith
        exact mul_le_mul hdiv (by linarith [sq_nonneg (Jp 1 t)]) (sq_nonneg _) (by positivity)
      have htri : |(8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2 +
            49 / (50 * t ^ 2) * J 1 t * Jp 1 t + 8 / (25 * t) * (J 1 t) ^ 2| ≤
          |(8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2| + |49 / (50 * t ^ 2) * J 1 t * Jp 1 t| +
            |8 / (25 * t) * (J 1 t) ^ 2| := by
        linarith [abs_add_le ((8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2 + 49 / (50 * t ^ 2) * J 1 t * Jp 1 t)
            (8 / (25 * t) * (J 1 t) ^ 2),
          abs_add_le ((8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2) (49 / (50 * t ^ 2) * J 1 t * Jp 1 t)]
      have h1 : |(8 / (25 * t) - 23 / (20 * t ^ 3)) * (Jp 1 t) ^ 2 +
            49 / (50 * t ^ 2) * J 1 t * Jp 1 t + 8 / (25 * t) * (J 1 t) ^ 2| ≤
          4 / t ^ 2 * (t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2)) := by
        have hsum : 2 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) + 1 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) +
            1 / t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2) = 4 / t ^ 2 * (t * ((J 1 t) ^ 2 + (Jp 1 t) ^ 2)) := by
          field_simp [ht0.ne']; ring
        linarith
      calc _ ≤ 4 / t ^ 2 * (L + 1) := h1.trans (mul_le_mul_of_nonneg_left ht (by positivity))
        _ = 4 * (L + 1) / t ^ 2 := by ring
    · exact by simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hQt : Tendsto Q1 atTop (𝓝 L) := by simpa using hE.add hdiff
  exact (ge_of_tendsto hQt (eventually_ge_atTop x |>.mono fun _ hy => hmono hx (le_trans hx hy) hy)).trans
    (energy_limit_le_two_div_pi hL)

private lemma abs_J1pp_le {x : ℝ} (hx : 37 / 10 ≤ x) :
    |(J 3 x - 3 * J 1 x) / 4| ≤ 42 / 100 := by
  have h := j0_bound (by linarith : (1 : ℝ) ≤ x)
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq : ((J 3 x - 3 * J 1 x) / 4) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 := by
    have : (3.1415 : ℝ) * (37 / 10) * ((J 3 x - 3 * J 1 x) / 4) ^ 2 ≤ 2 := by
      have : (3.1415 : ℝ) * (37 / 10) ≤ Real.pi * x := by nlinarith
      nlinarith [sq_nonneg ((J 3 x - 3 * J 1 x) / 4)]
    nlinarith
  nlinarith [sq_abs ((J 3 x - 3 * J 1 x) / 4), abs_nonneg ((J 3 x - 3 * J 1 x) / 4)]

private lemma Jp1_lip {a b : ℝ} (ha : 37 / 10 ≤ a) (hab : a ≤ b) :
    |Jp 1 b - Jp 1 a| ≤ (42 / 100 : ℝ) * (b - a) := by
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (Jp 1) ((J 3 t - 3 * J 1 t) / 4) t := fun t _ => hasDerivAt_Jp_one t
  have hbd : ∀ t ∈ Set.Ico a b, ‖(J 3 t - 3 * J 1 t) / 4‖ ≤ (42 / 100 : ℝ) := fun t ht => by
    rw [Real.norm_eq_abs]; exact abs_J1pp_le (ha.trans ht.1)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Jp 1) (f' := fun t => (J 3 t - 3 * J 1 t) / 4)
    (s := Set.Icc a b) (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact abs_J1pp_le (ha.trans ht.1))
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

private lemma J1_pos_on_Icc_1_3831 : ∀ x ∈ Set.Icc (1 : ℝ) (3831 / 1000), 0 < J 1 x := by
  -- Piece 1: `[1, 2]` via 4-term alternating series
  have h12 : ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < J 1 x := by
    intro x hx
    have hle : partialJ 1 4 x ≤ J 1 x := partialJ_le_J 1 2 (by linarith [hx.1]) (by push_cast; nlinarith [hx.1, hx.2])
    have hpos : 0 < partialJ 1 4 x := by
      unfold partialJ
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, termR, Nat.factorial]
      set z := (x / 2) ^ 2
      have hz0 : 0 < z := by dsimp [z]; nlinarith [hx.1]
      have hz1 : z ≤ 1 := by dsimp [z]; nlinarith [hx.1, hx.2]
      have hpoly : (-1 : ℝ) ^ 0 * (x / 2) ^ (2 * 0 + 1) / ((1 : ℕ) * (1 : ℕ)) +
          (-1 : ℝ) ^ 1 * (x / 2) ^ (2 * 1 + 1) / ((1 : ℕ) * (2 : ℕ)) +
          (-1 : ℝ) ^ 2 * (x / 2) ^ (2 * 2 + 1) / ((2 : ℕ) * (6 : ℕ)) +
          (-1 : ℝ) ^ 3 * (x / 2) ^ (2 * 3 + 1) / ((6 : ℕ) * (24 : ℕ)) =
          (x / 2) * ((1 - z / 2) + z ^ 2 * (12 - z) / 144) := by
        dsimp [z]; push_cast; ring
      rw [hpoly]
      have hx0 : 0 < x / 2 := by linarith [hx.1]
      have h1 : 1 / 2 ≤ 1 - z / 2 := by linarith
      have h2 : 0 ≤ z ^ 2 * (12 - z) / 144 := by nlinarith [sq_nonneg z]
      nlinarith
    exact lt_of_lt_of_le hpos hle
  -- Piece 2: `[2, 371/100]` via Sturm comparison with `ω = 975/1000`, `φ = -1/10`
  have h237 : ∀ x ∈ Set.Icc (2 : ℝ) (371 / 100), 0 < J 1 x := by
    have hJ2_lo : (576 / 1000 : ℝ) ≤ J 1 2 := by
      simpa using J_ge_of_Q 1 3 2 (576 / 1000) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
    have hJ2_hi : J 1 2 ≤ (578 / 1000 : ℝ) := by
      simpa using J_le_of_Q 1 3 2 (578 / 1000) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
    have hJp2_lo : -(65 / 1000 : ℝ) ≤ Jp 1 2 := by
      simpa using Jp_ge_of_Q 1 3 le_rfl 2 (-(65 / 1000)) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
    have hcos : (99 / 100 : ℝ) ≤ Real.cos (-(1 / 10 : ℝ)) := by
      rw [Real.cos_neg]
      have := Real.one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ))
      linarith
    have hsin : -(1 / 10 : ℝ) ≤ Real.sin (-(1 / 10 : ℝ)) := by
      rw [Real.sin_neg]
      have := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 10)
      linarith
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    refine sturm_J_pos (ν := 1) (a := 2) (b := 371 / 100) (ω := 975 / 1000) (φ := -(1 / 10))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by linarith) (by linarith) (by linarith) ?_
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : x ^ 2 ≤ (371 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
      have hdiv : (3 / 4 : ℝ) / (371 / 100 : ℝ) ^ 2 ≤ (3 / 4 : ℝ) / x ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hx2
      push_cast; linarith
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hfactor : (1 / (2 * Real.sqrt 2) * J 1 2 + Real.sqrt 2 * Jp 1 2) * Real.cos (-(1 / 10)) +
          Real.sqrt 2 * J 1 2 * ((975 / 1000) * Real.sin (-(1 / 10))) =
          Real.sqrt 2 * ((J 1 2 / 4 + Jp 1 2) * Real.cos (-(1 / 10)) +
            J 1 2 * ((975 / 1000) * Real.sin (-(1 / 10)))) := by
        field_simp [hsq2_pos.ne']; rw [hsq2]; ring
      rw [hfactor]
      have h1 : (79 / 1000 : ℝ) ≤ J 1 2 / 4 + Jp 1 2 := by linarith
      have h2 : (79 / 1000 : ℝ) * (99 / 100) ≤ (J 1 2 / 4 + Jp 1 2) * Real.cos (-(1 / 10)) := by nlinarith
      have h3 : -(578 / 1000 : ℝ) * ((975 / 1000) * (1 / 10)) ≤ J 1 2 * ((975 / 1000) * Real.sin (-(1 / 10))) := by
        nlinarith [show (0 : ℝ) ≤ J 1 2 by linarith]
      exact mul_nonneg hsq2_pos.le (by linarith)
  -- Piece 3: `[371/100, 3831/1000]` via `Jp 1 < 0` + `J 1 (3831/1000) > 0`
  have h3738 : ∀ x ∈ Set.Icc (371 / 100 : ℝ) (3831 / 1000), 0 < J 1 x := by
    have hJp371 : Jp 1 (371 / 100) ≤ -(40 / 100 : ℝ) := by
      simpa using Jp_le_of_Q 1 4 le_rfl (371 / 100) (-(40 / 100)) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
    have hJ3831 : 0 < J 1 (3831 / 1000) := by
      have h1 : (1 / 10000 : ℝ) ≤ J 1 (3831 / 1000) := by
        simpa using J_ge_of_Q 1 5 (3831 / 1000) (1 / 10000) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
      linarith
    have hanti : AntitoneOn (J 1) (Set.Icc (371 / 100) (3831 / 1000)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_J 1 t).continuousAt).continuousOn
        (fun t _ => (hasDerivAt_J 1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_J 1 t).deriv]
      have hlip := Jp1_lip (a := 371 / 100) (b := t) (by norm_num) ht.1.le
      rw [abs_le] at hlip
      linarith [ht.2]
    intro x hx
    exact lt_of_lt_of_le hJ3831 (hanti hx ⟨by norm_num, le_rfl⟩ hx.2)
  intro x hx
  by_cases h1 : x ≤ 2
  · exact h12 x ⟨hx.1, h1⟩
  · by_cases h2 : x ≤ 371 / 100
    · exact h237 x ⟨by linarith, h2⟩
    · exact h3738 x ⟨by linarith, hx.2⟩

private lemma nu1_subinterval {a b : ℚ} (ha : (1 : ℝ) ≤ (a : ℝ)) (hab : (a : ℝ) ≤ (b : ℝ))
    (hb : (b : ℝ) ≤ 3831 / 1000) (hchk : checkJpEndpointQ 1 5 a b)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    Real.pi * x * (Jp 1 x) ^ 2 ≤ 2 := by
  refine bound_on_Icc_of_J_pos (ν := 1) le_rfl (by simpa using ha) hab ?_
    (endpoint_bound_of_checkJpEndpointQ le_rfl hchk) x hx
  intro t ht
  exact J1_pos_on_Icc_1_3831 t ⟨ha.trans ht.1, ht.2.trans hb⟩

lemma nu_1_bound {x : ℝ} (hx : 1 ≤ x) : Real.pi * x * (Jp 1 x) ^ 2 ≤ 2 := by
  by_cases hx5 : 5 ≤ x
  · -- Tail `x ≥ 5` via Lyapunov `Q1`
    have hx0 : 0 < x := by linarith
    have hQ_lb : x * (Jp 1 x) ^ 2 ≤ Q1 x := by
      unfold Q1
      set u := Jp 1 x; set v := J 1 x
      set c0 := 8 / (25 * x) - 23 / (20 * x ^ 3)
      set a0 := 1 / 2 + 49 / (100 * x ^ 2)
      set b0 := x - 9 / (50 * x)
      have hc0 : 0 < c0 := by
        dsimp [c0]
        have : 8 / (25 * x) - 23 / (20 * x ^ 3) = (32 * x ^ 2 - 115) / (100 * x ^ 3) := by
          field_simp [hx0.ne']; ring
        rw [this]
        exact div_pos (by nlinarith) (by positivity)
      have hdisc : 0 ≤ c0 * b0 - a0 ^ 2 := by
        dsimp [c0, a0, b0]
        have heq : (8 / (25 * x) - 23 / (20 * x ^ 3)) * (x - 9 / (50 * x)) -
            (1 / 2 + 49 / (100 * x ^ 2)) ^ 2 =
            (700 * x ^ 4 - 16976 * x ^ 2 - 331) / (10000 * x ^ 4) := by
          field_simp [hx0.ne']; ring
        rw [heq]
        have hx2 : 25 ≤ x ^ 2 := by nlinarith
        have hx4 : 25 * x ^ 2 ≤ x ^ 4 := by nlinarith
        exact div_nonneg (by nlinarith) (by positivity)
      have hquad : (x + c0) * u ^ 2 + 2 * a0 * v * u + b0 * v ^ 2 - x * u ^ 2 =
          c0 * (u + a0 / c0 * v) ^ 2 + (c0 * b0 - a0 ^ 2) / c0 * v ^ 2 := by
        field_simp [hc0.ne']; ring
      have hgoal : (x + 8 / (25 * x) - 23 / (20 * x ^ 3)) * u ^ 2 +
          2 * (1 / 2 + 49 / (100 * x ^ 2)) * v * u + (x - 9 / (50 * x)) * v ^ 2 - x * u ^ 2 =
          (x + c0) * u ^ 2 + 2 * a0 * v * u + b0 * v ^ 2 - x * u ^ 2 := by
        dsimp [c0, a0, b0]; ring
      have hnn : 0 ≤ c0 * (u + a0 / c0 * v) ^ 2 + (c0 * b0 - a0 ^ 2) / c0 * v ^ 2 := by positivity
      linarith
    have hle := hQ_lb.trans (Q1_le_two_div_pi hx)
    have := (le_div_iff₀ Real.pi_pos).mp hle
    linarith
  · push Not at hx5
    by_cases hx3832 : 3832 / 1000 ≤ x
    · -- `[3832/1000, 5]`: `J 1 < 0` and `Jp 1 < 0` ⇒ `x (Jp 1 x)^2 ≤ E2 1 x ≤ 2/π`
      have hJp3832 : Jp 1 (3832 / 1000) ≤ -(40 / 100 : ℝ) := by
        simpa using Jp_le_of_Q 1 5 le_rfl (3832 / 1000) (-(40 / 100)) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
      have hJp44 : Jp 1 (44 / 10) ≤ -(29 / 100 : ℝ) := by
        simpa using Jp_le_of_Q 1 5 le_rfl (44 / 10) (-(29 / 100)) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
      have hJp_neg : ∀ t ∈ Set.Icc (3832 / 1000 : ℝ) 5, Jp 1 t ≤ 0 := by
        intro t ht
        by_cases ht44 : t ≤ 44 / 10
        · have hlip := Jp1_lip (a := 3832 / 1000) (b := t) (by norm_num) ht.1
          rw [abs_le] at hlip; linarith
        · have hlip := Jp1_lip (a := 44 / 10) (b := t) (by norm_num) (by linarith)
          rw [abs_le] at hlip; linarith [ht.2]
      have hJ3832 : J 1 (3832 / 1000) ≤ 0 := by
        simpa using J_le_of_Q 1 5 (3832 / 1000) 0 (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
      have hanti : AntitoneOn (J 1) (Set.Icc (3832 / 1000) 5) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_J 1 t).continuousAt).continuousOn
          (fun t _ => (hasDerivAt_J 1 t).differentiableAt.differentiableWithinAt)
          fun t ht => by rw [interior_Icc] at ht; rw [(hasDerivAt_J 1 t).deriv]; exact hJp_neg t ⟨ht.1.le, ht.2.le⟩
      have hJx : J 1 x ≤ 0 := (hanti ⟨le_rfl, by norm_num⟩ ⟨hx3832, hx5.le⟩ hx3832).trans hJ3832
      have hJpx : Jp 1 x ≤ 0 := hJp_neg x ⟨hx3832, hx5.le⟩
      have hx0 : 0 < x := by linarith
      have hle : x * (Jp 1 x) ^ 2 ≤ E2 1 x := by
        unfold E2
        have h1 : 0 ≤ J 1 x * Jp 1 x := mul_nonneg_of_nonpos_of_nonpos hJx hJpx
        have h2 : 0 ≤ x - (((1 : ℕ) : ℝ) ^ 2 - 1 / 2) / x := by
          simp only [Nat.cast_one, one_pow]
          rw [show x - (1 - 1 / 2) / x = (2 * x ^ 2 - 1) / (2 * x) by field_simp [hx0.ne']; ring]
          exact div_nonneg (by nlinarith) (by positivity)
        nlinarith [sq_nonneg (J 1 x)]
      have := (le_div_iff₀ Real.pi_pos).mp (hle.trans (E2_le_two_div_pi le_rfl hx0))
      linarith
    · push Not at hx3832
      by_cases hx3831 : 3831 / 1000 ≤ x
      · -- Tiny bridge `[3831/1000, 3832/1000]` via Lipschitz bound on `Jp 1`
        have hlo : -(403 / 1000 : ℝ) ≤ Jp 1 (3831 / 1000) := by
          simpa using Jp_ge_of_Q 1 5 le_rfl (3831 / 1000) (-(403 / 1000)) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
        have hhi : Jp 1 (3831 / 1000) ≤ 403 / 1000 := by
          simpa using Jp_le_of_Q 1 5 le_rfl (3831 / 1000) (403 / 1000) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial])
        have habs0 : |Jp 1 (3831 / 1000)| ≤ 403 / 1000 := abs_le.mpr ⟨hlo, hhi⟩
        have hlip := Jp1_lip (a := 3831 / 1000) (b := x) (by norm_num) hx3831
        have habsx : |Jp 1 x| ≤ 404 / 1000 := by
          have : |Jp 1 x| ≤ |Jp 1 (3831 / 1000)| + |Jp 1 x - Jp 1 (3831 / 1000)| := by
            simpa using abs_add_le (Jp 1 (3831 / 1000)) (Jp 1 x - Jp 1 (3831 / 1000))
          linarith
        have hsq : (Jp 1 x) ^ 2 ≤ (404 / 1000 : ℝ) ^ 2 := by
          nlinarith [sq_abs (Jp 1 x), abs_nonneg (Jp 1 x)]
        have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
        have hpix : Real.pi * x ≤ 3.1416 * (3832 / 1000) := by nlinarith
        nlinarith
      · push Not at hx3831
        -- 22 subintervals covering `[1, 3831/1000]`
        by_cases h1 : x ≤ 267 / 100
        · exact nu1_subinterval (a := 1) (b := 267 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
        · by_cases h2 : x ≤ 322 / 100
          · exact nu1_subinterval (a := 267 / 100) (b := 322 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
          · by_cases h3 : x ≤ 342 / 100
            · exact nu1_subinterval (a := 322 / 100) (b := 342 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
            · by_cases h4 : x ≤ 351 / 100
              · exact nu1_subinterval (a := 342 / 100) (b := 351 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
              · by_cases h5 : x ≤ 356 / 100
                · exact nu1_subinterval (a := 351 / 100) (b := 356 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                · by_cases h6 : x ≤ 359 / 100
                  · exact nu1_subinterval (a := 356 / 100) (b := 359 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                  · by_cases h7 : x ≤ 361 / 100
                    · exact nu1_subinterval (a := 359 / 100) (b := 361 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                    · by_cases h8 : x ≤ 362 / 100
                      · exact nu1_subinterval (a := 361 / 100) (b := 362 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                      · by_cases h9 : x ≤ 363 / 100
                        · exact nu1_subinterval (a := 362 / 100) (b := 363 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                        · by_cases h10 : x ≤ 364 / 100
                          · exact nu1_subinterval (a := 363 / 100) (b := 364 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                          · by_cases h11 : x ≤ 365 / 100
                            · exact nu1_subinterval (a := 364 / 100) (b := 365 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                            · by_cases h12 : x ≤ 366 / 100
                              · exact nu1_subinterval (a := 365 / 100) (b := 366 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                              · by_cases h13 : x ≤ 367 / 100
                                · exact nu1_subinterval (a := 366 / 100) (b := 367 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                · by_cases h14 : x ≤ 368 / 100
                                  · exact nu1_subinterval (a := 367 / 100) (b := 368 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                  · by_cases h15 : x ≤ 369 / 100
                                    · exact nu1_subinterval (a := 368 / 100) (b := 369 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                    · by_cases h16 : x ≤ 370 / 100
                                      · exact nu1_subinterval (a := 369 / 100) (b := 370 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                      · by_cases h17 : x ≤ 371 / 100
                                        · exact nu1_subinterval (a := 370 / 100) (b := 371 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                        · by_cases h18 : x ≤ 372 / 100
                                          · exact nu1_subinterval (a := 371 / 100) (b := 372 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                          · by_cases h19 : x ≤ 373 / 100
                                            · exact nu1_subinterval (a := 372 / 100) (b := 373 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                            · by_cases h20 : x ≤ 375 / 100
                                              · exact nu1_subinterval (a := 373 / 100) (b := 375 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                              · by_cases h21 : x ≤ 382 / 100
                                                · exact nu1_subinterval (a := 375 / 100) (b := 382 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩
                                                · exact nu1_subinterval (a := 382 / 100) (b := 3831 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num [checkJpEndpointQ, partialJQ, termQ, Nat.factorial]) ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma all_nu_bound (ν : ℕ) (hν : 1 ≤ ν) {x : ℝ} (hx : 1 ≤ x) :
    Real.pi * x * (Jp ν x) ^ 2 ≤ 2 := by
  by_cases h11 : 11 ≤ ν
  · exact nu_ge_11_bound h11 hx
  · interval_cases ν
    · exact nu_1_bound hx
    · exact nu_2_bound hx
    · exact nu_3_bound hx
    · exact nu_4_bound hx
    · exact nu_5_bound hx
    · exact nu_6_bound hx
    · exact nu_7_bound hx
    · exact nu_8_bound hx
    · exact nu_9_bound hx
    · exact nu_10_bound hx

end OMA_mo_485404_H1

theorem result : OMA.R_mo_485404_R1.H1 := by
  intro j x hx
  rcases j with _ | n
  · simp only [OMA_mo_485404_H1.besselJNat_ofReal]
    have hnorm : ‖(((OMA_mo_485404_H1.J 3 x : ℂ) - 3 * (OMA_mo_485404_H1.J 1 x : ℂ)) / 4)‖ ^ 2 =
        ((OMA_mo_485404_H1.J 3 x - 3 * OMA_mo_485404_H1.J 1 x) / 4) ^ 2 := by
      have : ((OMA_mo_485404_H1.J 3 x : ℂ) - 3 * (OMA_mo_485404_H1.J 1 x : ℂ)) / 4 =
          (((OMA_mo_485404_H1.J 3 x - 3 * OMA_mo_485404_H1.J 1 x) / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact OMA_mo_485404_H1.j0_bound hx
  · simp only [OMA_mo_485404_H1.besselJNat_ofReal]
    have hnorm : ‖(((OMA_mo_485404_H1.J n x : ℂ) - (OMA_mo_485404_H1.J (n + 2) x : ℂ)) / 2)‖ ^ 2 =
        (OMA_mo_485404_H1.Jp (n + 1) x) ^ 2 := by
      have : ((OMA_mo_485404_H1.J n x : ℂ) - (OMA_mo_485404_H1.J (n + 2) x : ℂ)) / 2 =
          ((OMA_mo_485404_H1.Jp (n + 1) x : ℝ) : ℂ) := by
        unfold OMA_mo_485404_H1.Jp; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact OMA_mo_485404_H1.all_nu_bound (n + 1) (Nat.succ_pos n) hx

end Child0

namespace Child1

section Mo485404H2

open OMA.S_mo_485404

private noncomputable def cTerm (m k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * (z / 2) ^ (2 * k + m) / ((k.factorial : ℂ) * (k + m).factorial)

private noncomputable def iTerm (m k : ℕ) (y : ℝ) : ℝ :=
  (y / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial)

private noncomputable def modI (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, iTerm m k y

private noncomputable def maj (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R ^ (2 * k + m) / k.factorial

private lemma summMaj (m : ℕ) (R : ℝ) : Summable (maj m R) := by
  unfold maj
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R ^ 2)).mul_right (R ^ m)

private lemma sumI (m : ℕ) (y : ℝ) : Summable (fun k => iTerm m k y) := by
  refine Summable.of_norm_bounded (summMaj m |y|) fun k => ?_
  have hd : (1 : ℝ) ≤ (k + m).factorial := by exact_mod_cast Nat.factorial_pos (k + m)
  have hy : |y / 2| ≤ |y| := by rw [abs_div, abs_two]; linarith [abs_nonneg y]
  rw [iTerm, maj, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) * (k + m).factorial)]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hy _)
    (by positivity) (le_mul_of_one_le_right (by positivity) hd)

private lemma modI_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ modI m y :=
  tsum_nonneg fun k => by unfold iTerm; positivity

private lemma termImag (m k : ℕ) (y : ℝ) :
    cTerm m k ((y : ℂ) * Complex.I) = Complex.I ^ m * (iTerm m k y : ℂ) := by
  simp only [cTerm, iTerm]; push_cast
  rw [show (y : ℂ) * Complex.I / 2 = (y / 2) * Complex.I by ring, mul_pow,
    pow_add Complex.I, pow_mul Complex.I, Complex.I_sq]
  rw [show (-1 : ℂ) ^ k * ((y / 2) ^ (2 * k + m) * ((-1) ^ k * Complex.I ^ m)) =
    ((-1 : ℂ) * (-1)) ^ k * ((y / 2) ^ (2 * k + m) * Complex.I ^ m) by rw [mul_pow]; ring]
  norm_num; ring

private lemma natImag (m : ℕ) (y : ℝ) :
    besselJNat m ((y : ℂ) * Complex.I) = Complex.I ^ m * (modI m y : ℂ) := by
  change (∑' k, cTerm m k ((y : ℂ) * Complex.I)) = _
  simp only [termImag, modI, Complex.ofReal_tsum, tsum_mul_left]

private lemma norm_bessel1_imag {y : ℝ} (hy : 0 ≤ y) :
    ‖besselJNat 1 ((y : ℂ) * Complex.I)‖ = modI 1 y := by
  rw [natImag, pow_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (modI_nonneg 1 hy)]

private lemma norm_bessel02_imag {y : ℝ} (hy : 0 ≤ y) :
    ‖(besselJNat 0 ((y : ℂ) * Complex.I) - besselJNat 2 ((y : ℂ) * Complex.I)) / 2‖ =
      (modI 0 y + modI 2 y) / 2 := by
  have h02 : 0 ≤ (modI 0 y + modI 2 y) / 2 := by
    linarith [modI_nonneg 0 hy, modI_nonneg 2 hy]
  have heq : (besselJNat 0 ((y : ℂ) * Complex.I) - besselJNat 2 ((y : ℂ) * Complex.I)) / 2 =
      (((modI 0 y + modI 2 y) / 2 : ℝ) : ℂ) := by
    rw [natImag 0 y, natImag 2 y, pow_zero, Complex.I_sq]
    push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h02]

private noncomputable def prodC (m₁ m₂ n : ℕ) : ℝ :=
  ((2 * n + m₁ + m₂).factorial : ℝ) /
    ((n.factorial : ℝ) * (n + m₁ + m₂).factorial * (n + m₁).factorial * (n + m₂).factorial)

private lemma choose_le_two_pow : ∀ n k : ℕ, n.choose k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, 0 => by simp [Nat.one_le_two_pow]
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, pow_succ]
    linarith [choose_le_two_pow n k, choose_le_two_pow n (k + 1)]

private lemma prodC_eq_choose (m₁ m₂ n : ℕ) :
    prodC m₁ m₂ n =
      ((2 * n + m₁ + m₂).choose n : ℝ) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n + m₁ + m₂) (k := n) (by omega)
  rw [show 2 * n + m₁ + m₂ - n = n + m₁ + m₂ by omega] at h
  have hr : ((2 * n + m₁ + m₂).choose n : ℝ) * n.factorial * (n + m₁ + m₂).factorial =
      (2 * n + m₁ + m₂).factorial := by exact_mod_cast h
  unfold prodC
  rw [← hr]
  field_simp [Nat.factorial_ne_zero]

private lemma sumProdC (m₁ m₂ : ℕ) (y : ℝ) :
    Summable (fun n => prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂)) := by
  refine Summable.of_norm_bounded (summMaj (m₁ + m₂) |y|) fun n => ?_
  rw [prodC_eq_choose, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_div, abs_two,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + m₁).factorial : ℝ) * (n + m₂).factorial)]
  have hc : ((2 * n + m₁ + m₂).choose n : ℝ) ≤ 2 ^ (2 * n + m₁ + m₂) := by
    exact_mod_cast choose_le_two_pow (2 * n + m₁ + m₂) n
  have hf1 : (n.factorial : ℝ) ≤ (n + m₁).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : n ≤ n + m₁)
  have hf2 : (1 : ℝ) ≤ (n + m₂).factorial := by
    exact_mod_cast Nat.factorial_pos (n + m₂)
  have hden : (n.factorial : ℝ) ≤ ((n + m₁).factorial : ℝ) * (n + m₂).factorial :=
    hf1.trans (le_mul_of_one_le_right (by positivity) hf2)
  calc
    ((2 * n + m₁ + m₂).choose n : ℝ) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial) *
        (|y| / 2) ^ (2 * n + m₁ + m₂)
      ≤ (2 : ℝ) ^ (2 * n + m₁ + m₂) / n.factorial * (|y| / 2) ^ (2 * n + m₁ + m₂) := by
        gcongr
    _ = maj (m₁ + m₂) |y| n := by
        unfold maj
        rw [div_mul_eq_mul_div, ← mul_pow]
        congr 1
        ring

private lemma antidiag_iTerm_sum (m₁ m₂ n : ℕ) (y : ℝ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, iTerm m₁ ij.1 y * iTerm m₂ ij.2 y) =
      prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂) := by
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      iTerm m₁ ij.1 y * iTerm m₂ ij.2 y =
        (((n + m₂).choose ij.1 * (n + m₁).choose ij.2 : ℕ) : ℝ) *
          ((y / 2) ^ (2 * n + m₁ + m₂) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial)) := by
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + m₂) (k := ij.1) (by omega)
    rw [show n + m₂ - ij.1 = ij.2 + m₂ by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := n + m₁) (k := ij.2) (by omega)
    rw [show n + m₁ - ij.2 = ij.1 + m₁ by omega] at h2
    have hr1 : ((n + m₂).choose ij.1 : ℝ) * ij.1.factorial * (ij.2 + m₂).factorial =
        (n + m₂).factorial := by exact_mod_cast h1
    have hr2 : ((n + m₁).choose ij.2 : ℝ) * ij.2.factorial * (ij.1 + m₁).factorial =
        (n + m₁).factorial := by exact_mod_cast h2
    unfold iTerm
    rw [div_mul_div_comm, ← pow_add,
      show 2 * ij.1 + m₁ + (2 * ij.2 + m₂) = 2 * n + m₁ + m₂ by omega]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    rw [← hr1, ← hr2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.add_choose_eq (n + m₂) (n + m₁) n,
    show n + m₂ + (n + m₁) = 2 * n + m₁ + m₂ by omega, prodC_eq_choose]
  ring

private lemma modI_mul (m₁ m₂ : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    modI m₁ y * modI m₂ y = ∑' n : ℕ, prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂) := by
  have h1 := sumI m₁ y
  have h2 := sumI m₂ y
  have h12 : Summable (fun x : ℕ × ℕ => iTerm m₁ x.1 y * iTerm m₂ x.2 y) :=
    Summable.mul_of_nonneg h1 h2 (fun k => by unfold iTerm; positivity)
      (fun k => by unfold iTerm; positivity)
  unfold modI
  rw [h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 h12]
  congr 1
  ext n
  exact antidiag_iTerm_sum m₁ m₂ n y

private noncomputable def c22 : ℕ → ℝ
  | 0 => 0
  | r + 1 => prodC 2 2 r

private lemma coeff_turan_le (m : ℕ) :
    (prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4 ≤ prodC 1 1 m := by
  cases m with
  | zero =>
    norm_num [prodC, c22, Nat.factorial]
  | succ r =>
    dsimp [c22]
    let G : ℝ := ((2 * r + 4).factorial : ℝ) / (((r + 2).factorial : ℝ) ^ 4)
    have hG0 : 0 ≤ G := by dsimp [G]; positivity
    have h00 : prodC 0 0 (r + 2) = G := by
      unfold prodC G
      rw [show 2 * (r + 2) + 0 + 0 = 2 * r + 4 by omega]
      simp only [Nat.add_zero]
      ring
    have h02 : prodC 0 2 (r + 1) = G * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) := by
      unfold prodC G
      rw [show 2 * (r + 1) + 0 + 2 = 2 * r + 4 by omega]
      simp only [Nat.add_zero]
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, Nat.factorial_succ (r + 2),
        show r + 2 = (r + 1) + 1 by omega, Nat.factorial_succ (r + 1)]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    have h22 : prodC 2 2 r = G * (((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) := by
      unfold prodC G
      rw [show 2 * r + 2 + 2 = 2 * r + 4 by omega,
        show r + 2 + 2 = (r + 2) + 2 by omega,
        Nat.factorial_succ ((r + 2) + 1), Nat.factorial_succ (r + 2),
        Nat.factorial_succ (r + 1), Nat.factorial_succ r]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    have h11 : prodC 1 1 (r + 1) = G * (((r : ℝ) + 2) / ((r : ℝ) + 3)) := by
      unfold prodC G
      rw [show 2 * (r + 1) + 1 + 1 = 2 * r + 4 by omega,
        show r + 1 + 1 + 1 = (r + 2) + 1 by omega,
        show r + 1 + 1 = r + 2 by omega,
        Nat.factorial_succ (r + 2),
        show r + 2 = (r + 1) + 1 by omega, Nat.factorial_succ (r + 1)]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    rw [h00, h02, h22, h11]
    have hrat :
        (1 + 2 * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) +
            ((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) / 4 ≤
          ((r : ℝ) + 2) / ((r : ℝ) + 3) := by
      have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
      have hr4 : (0 : ℝ) < (r : ℝ) + 4 := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hr3]
      field_simp [hr3.ne', hr4.ne']
      nlinarith [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ)]
    calc
      (G + 2 * (G * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2)) +
          G * (((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4)))) / 4
        = G * ((1 + 2 * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) +
            ((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) / 4) := by ring
      _ ≤ G * (((r : ℝ) + 2) / ((r : ℝ) + 3)) := mul_le_mul_of_nonneg_left hrat hG0

private lemma modI_avg_sq_le {y : ℝ} (hy : 0 ≤ y) :
    ((modI 0 y + modI 2 y) / 2) ^ 2 ≤ 1 / 4 + (modI 1 y) ^ 2 := by
  have hs00 : Summable (fun m => prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2)) := by
    have h := (summable_nat_add_iff 1).2 (sumProdC 0 0 y)
    simpa [show ∀ m, 2 * (m + 1) + 0 + 0 = 2 * m + 2 by omega] using h
  have hs02 : Summable (fun m => prodC 0 2 m * (y / 2) ^ (2 * m + 2)) := by
    simpa [show ∀ m, 2 * m + 0 + 2 = 2 * m + 2 by omega] using sumProdC 0 2 y
  have hs22_tail : Summable (fun r => prodC 2 2 r * (y / 2) ^ (2 * r + 4)) := by
    simpa [show ∀ r, 2 * r + 2 + 2 = 2 * r + 4 by omega] using sumProdC 2 2 y
  let f22 : ℕ → ℝ := fun m => c22 m * (y / 2) ^ (2 * m + 2)
  have hf22_succ : (fun r => f22 (r + 1)) = fun r => prodC 2 2 r * (y / 2) ^ (2 * r + 4) := by
    ext r; dsimp [f22, c22]; rw [show 2 * (r + 1) + 2 = 2 * r + 4 by omega]
  have hs22 : Summable f22 := (summable_nat_add_iff 1).1 (hf22_succ ▸ hs22_tail)
  have hs11 : Summable (fun m => prodC 1 1 m * (y / 2) ^ (2 * m + 2)) := by
    simpa [show ∀ m, 2 * m + 1 + 1 = 2 * m + 2 by omega] using sumProdC 1 1 y
  have eq00 : (modI 0 y) ^ 2 = 1 + ∑' m : ℕ, prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2) := by
    rw [sq, modI_mul 0 0 hy, (sumProdC 0 0 y).tsum_eq_zero_add]
    have h0 : prodC 0 0 0 * (y / 2) ^ (2 * 0 + 0 + 0) = 1 := by norm_num [prodC, Nat.factorial]
    rw [h0]; rfl
  have eq02 : modI 0 y * modI 2 y = ∑' m : ℕ, prodC 0 2 m * (y / 2) ^ (2 * m + 2) := by
    rw [modI_mul 0 2 hy]
  have eq22 : (modI 2 y) ^ 2 = ∑' m : ℕ, f22 m := by
    rw [hs22.tsum_eq_zero_add]
    have hz : f22 0 = 0 := by simp [f22, c22]
    rw [hz, zero_add, hf22_succ, sq, modI_mul 2 2 hy]
  have eq11 : (modI 1 y) ^ 2 = ∑' m : ℕ, prodC 1 1 m * (y / 2) ^ (2 * m + 2) := by
    rw [sq, modI_mul 1 1 hy]
  have hcomb : ((modI 0 y + modI 2 y) / 2) ^ 2 =
      1 / 4 + ∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2) := by
    have hexp : ((modI 0 y + modI 2 y) / 2) ^ 2 =
        ((modI 0 y) ^ 2 + 2 * (modI 0 y * modI 2 y) + (modI 2 y) ^ 2) / 4 := by ring
    rw [hexp, eq00, eq02, eq22]
    have hsum1 := hs00.tsum_add (hs02.mul_left 2)
    have hsum2 := (hs00.add (hs02.mul_left 2)).tsum_add hs22
    rw [← tsum_mul_left, add_assoc (1 : ℝ), ← hsum1, add_assoc (1 : ℝ), ← hsum2]
    have hmul :
        (∑' m : ℕ, (prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2) +
          2 * (prodC 0 2 m * (y / 2) ^ (2 * m + 2)) + f22 m)) / 4 =
        ∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2) := by
      rw [div_eq_mul_inv, ← tsum_mul_right]
      congr 1; ext m; dsimp [f22]; ring
    linarith [hmul]
  rw [hcomb, eq11]
  have hsum_lhs : Summable (fun m =>
      ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2)) :=
    (((hs00.add (hs02.mul_left 2)).add hs22).mul_right (1 / 4 : ℝ)).congr fun m => by
      dsimp [f22]; ring
  have htsum_le :
      (∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2)) ≤
        ∑' m : ℕ, prodC 1 1 m * (y / 2) ^ (2 * m + 2) :=
    hsum_lhs.tsum_le_tsum
      (fun m => mul_le_mul_of_nonneg_right (coeff_turan_le m) (by positivity)) hs11
  linarith

private lemma sinh_tsum (x : ℝ) :
    Real.sinh x = ∑' n : ℕ, x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  let fp : ℕ → ℝ := fun k => x ^ k / (k.factorial : ℝ)
  let fn : ℕ → ℝ := fun k => (-x) ^ k / (k.factorial : ℝ)
  have hsp : Summable fp := Real.summable_pow_div_factorial x
  have hsn : Summable fn := Real.summable_pow_div_factorial (-x)
  have hspe : Summable (fun n => fp (2 * n)) := hsp.comp_injective fun _ _ h => by omega
  have hspo : Summable (fun n => fp (2 * n + 1)) := hsp.comp_injective fun _ _ h => by omega
  have hsne : Summable (fun n => fn (2 * n)) := hsn.comp_injective fun _ _ h => by omega
  have hsno : Summable (fun n => fn (2 * n + 1)) := hsn.comp_injective fun _ _ h => by omega
  have hexp1 : Real.exp x = ∑' k, fp k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp2 : Real.exp (-x) = ∑' k, fn k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have heven : (fun n => fn (2 * n)) = fun n => fp (2 * n) := by
    ext n; dsimp [fn, fp]; rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : (fun n => fn (2 * n + 1)) = fun n => -fp (2 * n + 1) := by
    ext n; dsimp [fn, fp]; rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [Real.sinh_eq, hexp1, hexp2, ← tsum_even_add_odd hspe hspo, ← tsum_even_add_odd hsne hsno,
    heven, hodd, tsum_neg]
  dsimp [fp]
  linarith

private lemma wallis_coeff_le (m : ℕ) :
    Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2) ≤
      (2 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
  let k : ℕ := m + 1
  have hw := Real.Wallis.le_W k
  rw [Real.Wallis.W_eq_factorial_ratio k] at hw
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hfk : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
  have hfk4 : (0 : ℝ) < (k.factorial : ℝ) ^ 4 := by positivity
  have hdenW : (0 : ℝ) < ((2 * k).factorial : ℝ) ^ 2 * (2 * (k : ℝ) + 1) := by positivity
  have hw' :
      Real.pi * (2 * (k : ℝ) + 1) ^ 2 * ((2 * k).factorial : ℝ) ^ 2 ≤
        (4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith : (0 : ℝ) < (2 * (k : ℝ) + 2) * 2) hdenW] at hw
    nlinarith
  have hstep :
      Real.pi * (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2 ≤
        (4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4 := by
    refine le_trans ?_ hw'
    have hle : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
    have hnonneg : 0 ≤ Real.pi * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2 := by positivity
    nlinarith
  have hc11 : prodC 1 1 m =
      ((2 * k).factorial : ℝ) * (k : ℝ) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1)) := by
    unfold prodC
    dsimp [k]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show m + 1 + 1 = (m + 1) + 1 by omega,
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp [Nat.factorial_ne_zero]
  have hf2k1 : ((2 * m + 3).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [show 2 * m + 3 = 2 * k + 1 by dsimp [k]; omega, Nat.factorial_succ]
    push_cast; ring
  have hp1 : (2 : ℝ) ^ (2 * m + 2) = (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * m + 2 = 2 * k by dsimp [k]; omega]
  have hp2 : (2 : ℝ) ^ (2 * m + 3) = 2 * (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * m + 3 = 2 * k + 1 by dsimp [k]; omega, pow_succ]; ring
  have hp4 : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (4 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
  rw [hc11, hf2k1, hp1, hp2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    Real.pi * (((2 * k).factorial : ℝ) * (k : ℝ)) *
        ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))
      = (Real.pi * (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2) / 2 := by
        ring
    _ ≤ ((4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4) / 2 := by
        linarith [hstep]
    _ = 2 * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) *
        ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1)) := by
        rw [← hp4]; ring

private lemma pi_mul_modI1_sq_le {y : ℝ} (hy : 0 ≤ y) :
    Real.pi * y * (modI 1 y) ^ 2 ≤ Real.sinh (2 * y) - 2 * y := by
  have hs_sinh : Summable (fun n : ℕ => (2 * y) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
    have h := Real.summable_pow_div_factorial (2 * y)
    exact h.comp_injective fun _ _ h' => by omega
  have hsinh_split : Real.sinh (2 * y) - 2 * y =
      ∑' m : ℕ, (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
    rw [sinh_tsum (2 * y), hs_sinh.tsum_eq_zero_add]
    have h0 : (2 * y) ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ) = 2 * y := by
      norm_num [Nat.factorial]
    rw [h0, add_sub_cancel_left]
    rfl
  have hs11 : Summable (fun m : ℕ => prodC 1 1 m * (y / 2) ^ (2 * m + 2)) := by
    simpa using sumProdC 1 1 y
  have hlhs : Real.pi * y * (modI 1 y) ^ 2 =
      ∑' m : ℕ, (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3) := by
    rw [sq, modI_mul 1 1 hy, ← tsum_mul_left]
    congr 1; ext m
    change Real.pi * y * (prodC 1 1 m * (y / 2) ^ (2 * m + 2)) = _
    rw [div_pow, pow_succ y (2 * m + 2)]
    ring
  rw [hlhs, hsinh_split]
  have hsl : Summable (fun m : ℕ =>
      (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3)) :=
    (hs11.mul_left (Real.pi * y)).congr fun m => by
      rw [div_pow, pow_succ y (2 * m + 2)]; ring
  have hsr : Summable (fun m : ℕ => (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) :=
    (summable_nat_add_iff 1).2 hs_sinh
  refine hsl.tsum_le_tsum (fun m => ?_) hsr
  calc
    (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3)
      ≤ ((2 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) * y ^ (2 * m + 3) :=
        mul_le_mul_of_nonneg_right (wallis_coeff_le m) (by positivity)
    _ = (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div]

private lemma sinh_sub_one_mul_cosh_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.sinh t - 1) * Real.cosh t ≤ (Real.sinh t) ^ 2 := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hem0 : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  nlinarith [sq_nonneg (Real.exp (-t))]

end Mo485404H2

theorem result : OMA.R_mo_485404_R1.H2 := by
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  dsimp only []
  rw [norm_bessel1_imag hy0, norm_bessel02_imag hy0]
  have h1 : Real.pi * y * (modI 1 y) ^ 2 ≤ Real.sinh (2 * y) - 1 := by
    linarith [pi_mul_modI1_sq_le hy0]
  have h2 : Real.pi * y * ((modI 0 y + modI 2 y) / 2) ^ 2 ≤ Real.sinh (2 * y) - 1 := by
    have hmul : Real.pi * y * ((modI 0 y + modI 2 y) / 2) ^ 2 ≤
        Real.pi * y * (1 / 4 + (modI 1 y) ^ 2) :=
      mul_le_mul_of_nonneg_left (modI_avg_sq_le hy0) (by positivity)
    have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [pi_mul_modI1_sq_le hy0]
  have hmax :
      Real.pi * y * (max (modI 1 y) ((modI 0 y + modI 2 y) / 2)) ^ 2 ≤
        Real.sinh (2 * y) - 1 := by
    rcases max_choice (modI 1 y) ((modI 0 y + modI 2 y) / 2) with h | h <;> rw [h]
    · exact h1
    · exact h2
  have hcosh : 0 ≤ Real.cosh (2 * y) := (Real.cosh_pos (2 * y)).le
  exact (mul_le_mul_of_nonneg_right hmax hcosh).trans
    (sinh_sub_one_mul_cosh_le (by linarith))

end Child1

theorem OMA.solution : type_of% @OMA.S_mo_485404.main :=
  OMA.R_mo_485404_R1.main Child0.result Child1.result
