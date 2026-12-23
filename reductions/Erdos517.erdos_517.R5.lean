import FormalConjectures.ErdosProblems.«517»

-- Reduction Erdos517.erdos_517.R5 of Erdős Problem 517
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Polynomial Filter Topology

namespace NL1

/-- An everywhere-convergent power series gives a power series expansion on the whole plane. -/
lemma hasFPS_of_hasSum {u : ℕ → ℂ} {F : ℂ → ℂ} (hF : ∀ z, HasSum (fun m => u m * z ^ m) (F z)) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ u) 0 ⊤ := by
  have hrad : (FormalMultilinearSeries.ofScalars ℂ u).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have ht := (hF (r : ℂ)).tendsto_sum_nat.cauchySeq
    have h0 : Tendsto (fun m => u m * (r : ℂ) ^ m) atTop (𝓝 0) :=
      (hF (r : ℂ)).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := h0.norm.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ (max C ‖u 0‖) fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, mul_one]
      refine le_trans ?_ (le_max_right _ _)
      rw [FormalMultilinearSeries.ofScalars_norm_eq_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simp)
    · refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (hC ⟨m, rfl⟩)
      simp only [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq]
      gcongr
      exact FormalMultilinearSeries.ofScalars_norm_le _ _ _ hm
  refine ⟨by rw [hrad], by simp, fun {y} _ => ?_⟩
  rw [FormalMultilinearSeries.ofScalars_apply_eq', zero_add]
  simpa [smul_eq_mul] using hF y

lemma coef_eq {u : ℕ → ℂ} {F : ℂ → ℂ} (hF : ∀ z, HasSum (fun m => u m * z ^ m) (F z)) (m : ℕ) :
    u m = iteratedDeriv m F 0 / m.factorial := by
  have h1 := (hasFPS_of_hasSum hF).hasFPowerSeriesAt
  have h2 := (hasFPS_of_hasSum hF).analyticAt.hasFPowerSeriesAt
  have := congrArg (fun p => FormalMultilinearSeries.coeff p m) (h1.eq_formalMultilinearSeries h2)
  simpa using this

lemma uniq {u v : ℕ → ℂ} {F : ℂ → ℂ} (hu : ∀ z, HasSum (fun m => u m * z ^ m) (F z))
    (hv : ∀ z, HasSum (fun m => v m * z ^ m) (F z)) : u = v := by
  funext m; rw [coef_eq hu, coef_eq hv]

lemma diff_of_hasSum {u : ℕ → ℂ} {F : ℂ → ℂ} (hF : ∀ z, HasSum (fun m => u m * z ^ m) (F z)) :
    Differentiable ℂ F := fun z =>
  ((hasFPS_of_hasSum hF).differentiableOn z (by simp)).differentiableAt
    (Metric.isOpen_eball.mem_nhds (by simp))

lemma taylor {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∀ z, HasSum (fun m => (iteratedDeriv m F 0 / m.factorial) * z ^ m) (F z) := by
  intro z
  have := Complex.hasSum_taylorSeries_of_entire hF 0 z
  refine (congrArg (fun g => HasSum g (F z)) ?_).mp this
  funext m
  simp only [smul_eq_mul, sub_zero]
  ring

lemma deriv_hasSum {u : ℕ → ℂ} {F : ℂ → ℂ} (hF : ∀ z, HasSum (fun m => u m * z ^ m) (F z)) :
    ∀ z, HasSum (fun m : ℕ => ((m : ℂ) + 1) * u (m + 1) * z ^ m) (deriv F z) := by
  have hd := diff_of_hasSum hF
  have hd' : Differentiable ℂ (deriv F) := by
    have := (hasFPS_of_hasSum hF)
    intro z
    exact (((hd.analyticAt z).deriv).differentiableAt)
  intro z
  convert taylor hd' z using 2 with m
  rw [coef_eq hF, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp

/-- Coefficients of `P * (∑ u m z^m)` (the Cauchy product, written out). -/
lemma pmul_hasSum (P : ℂ[X]) {u : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z, HasSum (fun m => u m * z ^ m) (F z)) :
    ∀ z, HasSum (fun m => (∑ i ∈ Finset.range (m + 1), P.coeff i * u (m - i)) * z ^ m)
      (P.eval z * F z) := by
  intro z
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    simp only [eval_add, add_mul]
    refine (congrArg (fun g => HasSum g _) ?_).mp this
    funext m
    simp only [coeff_add, add_mul, Finset.sum_add_distrib]
  | monomial k a =>
    have key : ∀ m, (∑ i ∈ Finset.range (m + 1), (monomial k a).coeff i * u (m - i))
        = if k ≤ m then a * u (m - k) else 0 := by
      intro m
      simp only [coeff_monomial]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, Nat.lt_succ_iff]
    simp only [key, eval_monomial]
    rw [← hasSum_nat_add_iff' k]
    have h0 : ∑ i ∈ Finset.range k, (if k ≤ i then a * u (i - k) else 0) * z ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [not_le.mpr hi]
    rw [h0, sub_zero]
    have := (hF z).mul_left (a * z ^ k)
    refine (congrArg (fun g => HasSum g _) ?_).mp this
    funext m
    simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
    ring

/-- The coefficient recurrence: a window of `dP + dR + 1` zeros propagates. -/
lemma recur (p r h : ℕ → ℂ) (dP dR : ℕ) (hp : ∀ i, dP < i → p i = 0)
    (hr : ∀ i, dR < i → r i = 0) (hp0 : p 0 ≠ 0)
    (heq : ∀ m, ∑ i ∈ Finset.range (m + 1), p i * ((((m - i : ℕ) : ℂ) + 1) * h (m - i + 1)) =
      ∑ i ∈ Finset.range (m + 1), r i * h (m - i))
    (m0 : ℕ) (hz : ∀ j < dP + dR + 1, h (m0 + j) = 0) : ∀ j, h (m0 + j) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < dP + dR + 1
  · exact hz j hj
  push_neg at hj
  have IH : ∀ t, m0 ≤ t → t < m0 + j → h t = 0 := by
    intro t h1 h2
    have := ih (t - m0) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  set m := m0 + j - 1 with hm
  have e := heq m
  have hR : ∑ i ∈ Finset.range (m + 1), r i * h (m - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi' : dR < i
    · rw [hr i hi', zero_mul]
    · rw [IH (m - i) (by omega) (by omega), mul_zero]
  have hL : ∑ i ∈ Finset.range (m + 1), p i * ((((m - i : ℕ) : ℂ) + 1) * h (m - i + 1)) =
      p 0 * ((((m - 0 : ℕ) : ℂ) + 1) * h (m - 0 + 1)) := by
    refine Finset.sum_eq_single 0 (fun i hi hi0 => ?_) (fun h0 => by simp at h0)
    rw [Finset.mem_range] at hi
    by_cases hi' : dP < i
    · rw [hp i hi', zero_mul]
    · rw [IH (m - i + 1) (by omega) (by omega), mul_zero, mul_zero]
  rw [hL, hR] at e
  have hm1 : m - 0 + 1 = m0 + j := by omega
  rw [hm1] at e
  rcases mul_eq_zero.mp e with h1 | h1
  · exact absurd h1 hp0
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exfalso
    have : ((m - 0 : ℕ) : ℂ) + 1 = ((m - 0 + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this] at h2
    exact Nat.succ_ne_zero (m - 0) (by exact_mod_cast h2)
  · exact h2

/-- Core: `q * exp Q` with `q(0) ≠ 0` has a coefficient sequence whose zero windows propagate. -/
lemma core (q Q : ℂ[X]) (hq0 : q.coeff 0 ≠ 0) (h : ℕ → ℂ)
    (hh : ∀ z, HasSum (fun m => h m * z ^ m) (q.eval z * Complex.exp (Q.eval z))) :
    ∀ m0, (∀ j < q.natDegree + (derivative q + q * derivative Q).natDegree + 1,
      h (m0 + j) = 0) → ∀ j, h (m0 + j) = 0 := by
  set R := derivative q + q * derivative Q with hRdef
  set H : ℂ → ℂ := fun z => q.eval z * Complex.exp (Q.eval z) with hH
  have hder : ∀ z, deriv H z = R.eval z * Complex.exp (Q.eval z) := by
    intro z
    have : HasDerivAt H (eval z (derivative q) * Complex.exp (eval z Q) +
        eval z q * (Complex.exp (eval z Q) * eval z (derivative Q))) z :=
      (q.hasDerivAt z).mul ((Q.hasDerivAt z).cexp)
    rw [this.deriv, hRdef]
    simp only [eval_add, eval_mul]
    ring
  have D := deriv_hasSum hh
  have M1 := pmul_hasSum q D
  have M2 := pmul_hasSum R hh
  have M1' : ∀ z, HasSum (fun m => (∑ i ∈ Finset.range (m + 1),
      q.coeff i * (fun m : ℕ => ((m : ℂ) + 1) * h (m + 1)) (m - i)) * z ^ m)
      (R.eval z * H z) := by
    intro z
    have := M1 z
    rw [hder z] at this
    convert this using 1
    simp only [hH]; ring
  have E := uniq M1' M2
  intro m0 hz
  refine recur q.coeff R.coeff h q.natDegree R.natDegree
    (fun i hi => coeff_eq_zero_of_natDegree_lt hi) (fun i hi => coeff_eq_zero_of_natDegree_lt hi)
    hq0 (fun m => ?_) m0 hz
  have := congrFun E m
  simpa using this

/-- Zero windows of length `L` beyond `M` propagate for the coefficients of `P * exp Q`. -/
lemma poly_exp_gap (P Q : ℂ[X]) (g : ℕ → ℂ) (hP : P ≠ 0)
    (hg : ∀ z, HasSum (fun m => g m * z ^ m) (P.eval z * Complex.exp (Q.eval z))) :
    ∃ M L, ∀ m ≥ M, (∀ j < L, g (m + j) = 0) → ∀ j, g (m + j) = 0 := by
  obtain ⟨q, hPq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set s := P.rootMultiplicity 0
  simp only [map_zero, sub_zero] at hPq hndvd
  have hq0 : q.coeff 0 ≠ 0 := fun h => hndvd (X_dvd_iff.mpr h)
  set H : ℂ → ℂ := fun z => q.eval z * Complex.exp (Q.eval z) with hH
  have hHd : Differentiable ℂ H :=
    q.differentiable.mul (Q.differentiable.cexp)
  set h : ℕ → ℂ := fun m => iteratedDeriv m H 0 / m.factorial
  have hh : ∀ z, HasSum (fun m => h m * z ^ m) (q.eval z * Complex.exp (Q.eval z)) :=
    taylor hHd
  have hs := pmul_hasSum (X ^ s) hh
  have hs' : ∀ z, HasSum (fun m => (∑ i ∈ Finset.range (m + 1), (X ^ s : ℂ[X]).coeff i * h (m - i))
      * z ^ m) (P.eval z * Complex.exp (Q.eval z)) := by
    intro z
    convert hs z using 1
    rw [hPq]; simp only [eval_mul, eval_pow, eval_X]; ring
  have E := uniq hg hs'
  have hgm : ∀ m, g m = if s ≤ m then h (m - s) else 0 := by
    intro m
    rw [E]
    simp only [coeff_X_pow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    by_cases hm : s ≤ m
    · simp [hm, Nat.lt_succ_iff]
    · simp [hm, Nat.lt_succ_iff]
  refine ⟨s, q.natDegree + (derivative q + q * derivative Q).natDegree + 1, fun m hm hz j => ?_⟩
  have key := core q Q hq0 h hh (m - s) (fun j hj => by
    have := hz j hj
    rw [hgm, if_pos (by omega)] at this
    rwa [show m + j - s = m - s + j by omega] at this)
  rw [hgm, if_pos (by omega), show m + j - s = m - s + j by omega]
  exact key j

end NL1

/-- Reproof of Pólya's 1929 polynomial-exponent case of Erdős Problem 517;
see https://erdosproblems.com/517. Formalization and supporting lemmas: @MBimrose.
The differential equation `q * D(q * exp Q) = (q' + q * Q') * (q * exp Q)`
gives a finite coefficient recurrence. After dividing out the root multiplicity of `P` at zero,
its nonzero constant coefficient makes each new coefficient depend on a fixed finite window of
earlier coefficients. A sufficiently long run of zero Taylor coefficients therefore propagates
to all later coefficients. The nonzero coefficients of the Fabry-gap series consequently force
bounded exponent gaps and linear exponent growth, contradicting `n k / k → ∞`. This proves only
the polynomial-exponent case, not the unrestricted problem. -/
theorem no_fabry_poly_exp : ∀ (c : ℂ) (P Q : ℂ[X]) {n : ℕ → ℕ} {a : ℕ → ℂ}, HasFabryGaps n →
    (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (Q.eval z))) → False := by
  intro c P Q n a hn ha hf
  have hmono := hn.1
  have hinj := hmono.injective
  set b : ℕ → ℂ := Function.extend n a 0 with hbdef
  have hbn : ∀ k, b (n k) = a k := fun k => hinj.extend_apply a 0 k
  have hboff : ∀ x, x ∉ Set.range n → b x = 0 := fun x hx => by
    rw [hbdef, Function.extend_apply' _ _ _ (by simpa using hx)]; rfl
  have hb : ∀ z, HasSum (fun m => b m * z ^ m) (c + P.eval z * Complex.exp (Q.eval z)) := by
    intro z
    refine (hinj.hasSum_iff (fun x hx => by rw [hboff x hx, zero_mul])).mp ?_
    convert hf z using 1
    funext k; simp [hbn]
  set g : ℕ → ℂ := fun m => b m - if m = 0 then c else 0 with hgdef
  have hg : ∀ z, HasSum (fun m => g m * z ^ m) (P.eval z * Complex.exp (Q.eval z)) := by
    intro z
    have h2 : HasSum (fun m : ℕ => (if m = 0 then c else 0) * z ^ m) c := by
      convert hasSum_ite_eq 0 c using 1
      funext m; split_ifs <;> simp_all
    have h3 := (hb z).sub h2
    rw [add_sub_cancel_left] at h3
    refine (congrArg (fun g => HasSum g _) ?_).mp h3
    funext m; simp only [hgdef, sub_mul]
  have hgn : ∀ k, 0 < n k → g (n k) = a k := by
    intro k hk; simp [hgdef, hbn, hk.ne']
  have hgoff : ∀ x, x ∉ Set.range n → g x = 0 - if x = 0 then c else 0 := by
    intro x hx; simp only [hgdef, hboff x hx]
  have hn1 : 0 < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hmono Nat.zero_lt_one)
  by_cases hP : P = 0
  · have hz : ∀ z, HasSum (fun m => (0 : ℂ) * z ^ m) (P.eval z * Complex.exp (Q.eval z)) := by
      intro z; simp [hP]
    have := congrFun (NL1.uniq hg hz) (n 1)
    rw [hgn 1 hn1] at this
    exact ha 1 this
  obtain ⟨M, L, hML⟩ := NL1.poly_exp_gap P Q g hP hg
  -- bounded gaps beyond `K`
  set K := max M 1
  have hgap : ∀ k, K ≤ k → n (k + 1) ≤ n k + L := by
    intro k hk
    by_contra hcon
    push_neg at hcon
    have hnk : k ≤ n k := hmono.id_le k
    have hw := hML (n k + 1) (by omega) (fun j hj => by
      have hnot : n k + 1 + j ∉ Set.range n := by
        rintro ⟨i, hi⟩
        have h1 : n k < n i := by omega
        have h2 : n i < n (k + 1) := by omega
        have := hmono.lt_iff_lt.mp h1
        have := hmono.lt_iff_lt.mp h2
        omega
      rw [hgoff _ hnot, if_neg (by omega), sub_zero])
      (n (k + 1) - (n k + 1))
    rw [show n k + 1 + (n (k + 1) - (n k + 1)) = n (k + 1) by omega,
      hgn (k + 1) (lt_of_le_of_lt (Nat.zero_le _) (hmono (Nat.lt_succ_self k)))] at hw
    exact ha _ hw
  have hlin : ∀ t, n (K + t) ≤ n K + L * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hgap (K + t) (by omega)
      rw [show K + (t + 1) = K + t + 1 by omega]
      rw [Nat.mul_succ]; omega
  have hbound : ∀ k, K ≤ k → (n k : ℝ) ≤ ((n K + L : ℕ) : ℝ) * k := by
    intro k hk
    have h1 := hlin (k - K)
    rw [Nat.add_sub_cancel' hk] at h1
    have h2 : n K + L * (k - K) ≤ (n K + L) * k := by
      have : 1 ≤ k := le_trans (le_max_right _ _) hk
      nlinarith [Nat.sub_le k K]
    exact_mod_cast le_trans h1 h2
  obtain ⟨k, hk1, hk2⟩ := ((hn.2.eventually (eventually_gt_atTop ((n K + L : ℕ) : ℝ))).and
    (eventually_ge_atTop K)).exists
  have hkpos : (0 : ℝ) < k := by
    have : 1 ≤ k := le_trans (le_max_right _ _) hk2
    exact_mod_cast this
  rw [lt_div_iff₀ hkpos] at hk1
  linarith [hbound k hk2]

/-- A nowhere-vanishing entire function has an entire logarithm. -/
lemma entire_log_of_ne_zero (u : ℂ → ℂ) (hu : Differentiable ℂ u) (h0 : ∀ z, u z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, u z = Complex.exp (h z) := by
  have hdu : Differentiable ℂ (deriv u) := fun z => ((hu.analyticAt z).deriv).differentiableAt
  have hv : Differentiable ℂ (fun z => deriv u z / u z) := fun z => (hdu z).div (hu z) (h0 z)
  obtain ⟨F, hF⟩ := hv.isExactOn_univ
  have hF' : ∀ z, HasDerivAt F (deriv u z / u z) z := fun z => hF z (Set.mem_univ z)
  have hFd : Differentiable ℂ F := fun z => (hF' z).differentiableAt
  set w : ℂ → ℂ := fun z => u z * Complex.exp (-F z) with hw
  have hwd : ∀ z, HasDerivAt w 0 z := by
    intro z
    have h1 := (hu z).hasDerivAt
    have h2 := ((hF' z).neg).cexp
    have := h1.mul h2
    have hc : u z * (deriv u z / u z) = deriv u z := mul_div_cancel₀ _ (h0 z)
    have key : deriv u z * Complex.exp ((-F) z) + u z * (Complex.exp ((-F) z) * -(deriv u z / u z))
        = 0 := by linear_combination (-Complex.exp ((-F) z)) * hc
    rw [key] at this
    exact this
  have hwD : Differentiable ℂ w := fun z => (hwd z).differentiableAt
  have hconst : ∀ z, w z = w 0 := fun z =>
    is_const_of_deriv_eq_zero hwD (fun x => (hwd x).deriv) z 0
  have hw0 : w 0 ≠ 0 := by simp [hw, h0 0]
  refine ⟨fun z => Complex.log (w 0) + F z, (differentiable_const _).add hFd, fun z => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hw0, ← hconst z]
  simp only [hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Divide out the zero at `a`, with its full multiplicity. -/
lemma factor_zero (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hfin : {x | g x = 0}.Finite) (a : ℂ) :
    ∃ (n : ℕ) (g1 : ℂ → ℂ), Differentiable ℂ g1 ∧ g1 a ≠ 0 ∧ ∀ z, g z = (z - a) ^ n * g1 z := by
  have hord : analyticOrderAt g a ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact (infinite_of_mem_nhds a htop) hfin
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord
  obtain ⟨k, hk, hka, hev⟩ := ((hg.analyticAt a).analyticOrderAt_eq_natCast).mp hn.symm
  classical
  let g1 : ℂ → ℂ := fun z => if z = a then k a else g z / (z - a) ^ n
  have hfac : ∀ z, g z = (z - a) ^ n * g1 z := by
    intro z
    by_cases hz : z = a
    · subst hz
      have := hev.self_of_nhds
      simpa [g1, smul_eq_mul] using this
    · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      simp only [g1, hz, if_false]
      rw [mul_div_cancel₀ _ this]
  refine ⟨n, g1, ?_, by simp [g1, hka], hfac⟩
  intro z
  by_cases hz : z = a
  · subst hz
    apply hk.differentiableAt.congr_of_eventuallyEq
    filter_upwards [hev] with w hw
    by_cases hwa : w = z
    · subst hwa; simp [g1]
    · have : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwa)
      simp only [g1, hwa, if_false, hw, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ this]
  · have hne : ∀ᶠ w in 𝓝 z, w ≠ a := isOpen_ne.mem_nhds hz
    have hd : DifferentiableAt ℂ (fun w => g w / (w - a) ^ n) z :=
      (hg z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hz))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hne] with w hw
    simp [g1, hw]

lemma factor_all : ∀ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → {x | g x = 0}.Finite →
    {x | g x = 0}.ncard = m →
    ∃ (P : ℂ[X]) (u : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ u ∧ (∀ z, u z ≠ 0) ∧
      ∀ z, g z = P.eval z * u z := by
  intro m
  induction m with
  | zero =>
    intro g hg hfin hcard
    have hempty : {x | g x = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hcard
    refine ⟨1, g, one_ne_zero, hg, fun z hz => ?_, fun z => by simp⟩
    have : z ∈ {x | g x = 0} := hz
    rw [hempty] at this
    exact this
  | succ m ih =>
    intro g hg hfin hcard
    obtain ⟨a, ha⟩ : {x | g x = 0}.Nonempty := by
      rw [← Set.ncard_pos hfin, hcard]; omega
    obtain ⟨n, g1, hg1, hg1a, hfac⟩ := factor_zero g hg hfin a
    have hset : {x | g1 x = 0} = {x | g x = 0} \ {a} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hz
        have hza : z ≠ a := by rintro rfl; exact hg1a hz
        exact ⟨by rw [hfac z, hz, mul_zero], hza⟩
      · rintro ⟨hz, hza⟩
        rw [hfac z] at hz
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hza))
    have hfin1 : {x | g1 x = 0}.Finite := by rw [hset]; exact hfin.sdiff
    have hcard1 : {x | g1 x = 0}.ncard = m := by
      rw [hset, Set.ncard_sdiff_singleton_of_mem ha, hcard]; rfl
    obtain ⟨P, u, hP, hu, hu0, hgu⟩ := ih g1 hg1 hfin1 hcard1
    refine ⟨(X - C a) ^ n * P, u, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hP, hu, hu0,
      fun z => ?_⟩
    rw [hfac z, hgu z]
    simp [eval_mul, eval_pow, mul_assoc]

theorem entire_finite_zeros_eq_poly_mul_exp :
    ∀ g : ℂ → ℂ, Differentiable ℂ g → (∃ z, g z ≠ 0) → {x | g x = 0}.Finite →
      ∃ (P : ℂ[X]) (h : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ h ∧
        ∀ z, g z = P.eval z * Complex.exp (h z) := by
  intro g hg _ hfin
  obtain ⟨P, u, hP, hu, hu0, hgu⟩ := factor_all _ g hg hfin rfl
  obtain ⟨h, hh, hexp⟩ := entire_log_of_ne_zero u hu hu0
  exact ⟨P, h, hP, hh, fun z => by rw [hgu z, hexp z]⟩

/-- A lacunary expansion converging everywhere defines an entire function. -/
lemma differentiable_of_lacunary {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ}
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) : Differentiable ℂ f := by
  have hinj := hn.injective
  set b : ℕ → ℂ := Function.extend n a 0 with hbdef
  have hbn : ∀ k, b (n k) = a k := fun k => hinj.extend_apply a 0 k
  have hboff : ∀ x, x ∉ Set.range n → b x = 0 := fun x hx => by
    rw [hbdef, Function.extend_apply' _ _ _ (by simpa using hx)]; rfl
  have hb : ∀ z, HasSum (fun m => b m * z ^ m) (f z) := by
    intro z
    refine (hinj.hasSum_iff (fun x hx => by rw [hboff x hx, zero_mul])).mp ?_
    convert hf z using 1
    funext k; simp [hbn]
  exact NL1.diff_of_hasSum hb

/-- If a Fabry-gap function takes the value `c` only finitely often, then
`f = c + P * exp h` with `P ≠ 0` a polynomial and `h` entire. -/
lemma reduce_to_poly_exp {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (c : ℂ)
    (hfin : {x : ℂ | f x = c}.Finite) :
    ∃ (P : ℂ[X]) (h : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ h ∧
      ∀ z, f z = c + P.eval z * Complex.exp (h z) := by
  have hd : Differentiable ℂ (fun z => f z - c) :=
    (differentiable_of_lacunary hn.1 hf).sub_const c
  have hne : ∃ z, f z - c ≠ 0 := by
    by_contra hall
    push_neg at hall
    refine no_fabry_poly_exp (c - 1) 1 0 hn ha (fun z => ?_)
    have : f z = c := sub_eq_zero.mp (hall z)
    simpa [this] using hf z
  have hfin' : {x | f x - c = 0}.Finite := by
    simpa [sub_eq_zero] using hfin
  obtain ⟨P, h, hP, hh, hPh⟩ := entire_finite_zeros_eq_poly_mul_exp _ hd hne hfin'
  exact ⟨P, h, hP, hh, fun z => by rw [← hPh z]; ring⟩

namespace OMA.R_Erdos517_erdos_517_R5

/-- Growth step: if `c + P * exp h` (with `P ≠ 0` a polynomial and `h` entire) has a Fabry-gap
expansion with all coefficients nonzero, then the exponent `h` has finite order. -/
def H1 : Prop :=
  ∀ (c : ℂ) (P : ℂ[X]) (h : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), P ≠ 0 → Differentiable ℂ h →
    HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (h z))) →
    ∃ d C : ℝ, ∀ z, ‖h z‖ ≤ C * Real.exp (‖z‖ ^ d)

/-- Finite hyper-order case: `c + P * exp h` with `h` transcendental (not a polynomial) but of
finite order never has a Fabry-gap expansion with all coefficients nonzero. -/
def H2 : Prop :=
  ∀ (c : ℂ) (P : ℂ[X]) (h : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), P ≠ 0 → Differentiable ℂ h →
    (∀ Q : ℂ[X], ∃ z, h z ≠ Q.eval z) → (∃ d C : ℝ, ∀ z, ‖h z‖ ≤ C * Real.exp (‖z‖ ^ d)) →
    HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (h z))) → False

theorem main : H1 → H2 → type_of% @Erdos517.erdos_517 := by
  intro G H f n hn a ha hf c
  intro hfin
  obtain ⟨P, h, hP, hh, hPh⟩ := reduce_to_poly_exp hn ha hf c hfin
  have hf' : ∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (h z)) := by
    intro z; rw [← hPh z]; exact hf z
  by_cases hpoly : ∃ Q : ℂ[X], ∀ z, h z = Q.eval z
  · obtain ⟨Q, hQ⟩ := hpoly
    exact no_fabry_poly_exp c P Q hn ha (fun z => by rw [← hQ z]; exact hf' z)
  · push_neg at hpoly
    exact H c P h n a hP hh hpoly (G c P h n a hP hh hn ha hf') hn ha hf'

end OMA.R_Erdos517_erdos_517_R5
