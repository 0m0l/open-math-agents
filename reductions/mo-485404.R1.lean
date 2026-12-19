import OMAStatements.S_mo_485404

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
