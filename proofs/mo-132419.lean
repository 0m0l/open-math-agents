import OMAStatements.S_mo_132419

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace OMA.P_mo_132419

noncomputable section

private def point (n : ℕ) : ℂ := (Equiv.intEquivNat.symm n : ℤ)

private theorem point_injective : Function.Injective point := by
  intro m n h
  exact Equiv.intEquivNat.symm.injective (Int.cast_injective h)

private theorem point_separated {m n : ℕ} (h : m ≠ n) : 1 ≤ ‖point m - point n‖ := by
  unfold point
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Equiv.intEquivNat.symm.injective.ne h))

private def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

private def guard (z : ℂ) : ℂ := (Complex.exp (z * period) - 1) / period

private theorem guard_zero (z : ℂ) : guard z = 0 ↔ ∃ n : ℕ, z = point n := by
  unfold guard
  rw [div_eq_zero_iff, or_iff_left period_ne, sub_eq_zero, Complex.exp_eq_one_iff]
  change (∃ i : ℤ, z * period = (i : ℂ) * period) ↔ _
  simp only [mul_left_inj' period_ne]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.intEquivNat i, by simp [point]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Equiv.intEquivNat.symm n, rfl⟩

private theorem guard_point (n : ℕ) : guard (point n) = 0 :=
  (guard_zero _).2 ⟨n, rfl⟩

private theorem guard_diff : Differentiable ℂ guard := by
  unfold guard
  fun_prop

/-- The divided difference is entire and takes value one at its own integer and zero at the others. -/
private def basis (n : ℕ) : ℂ → ℂ := dslope guard (point n)

private theorem basis_diff (n : ℕ) : Differentiable ℂ (basis n) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).2 guard_diff.differentiableOn

private theorem basis_mul (n : ℕ) (z : ℂ) : (z - point n) * basis n z = guard z := by
  simpa only [basis, smul_eq_mul, guard_point, sub_zero] using
    sub_smul_dslope guard (point n) z

private theorem basis_self (n : ℕ) : basis n (point n) = 1 := by
  rw [basis, dslope_same]
  have hexp : Complex.exp (point n * period) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨Equiv.intEquivNat.symm n, rfl⟩
  have hd := (((Complex.hasDerivAt_exp (point n * period)).comp (point n)
    ((hasDerivAt_id (point n)).mul_const period)).sub_const 1).div_const period
  have hd' : HasDerivAt guard (Complex.exp (point n * period) * (1 * period) / period)
      (point n) := hd
  rw [hexp, one_mul, one_mul, div_self period_ne] at hd'
  exact hd'.deriv

private theorem basis_ne (n m : ℕ) (h : m ≠ n) : basis n (point m) = 0 := by
  have hm := basis_mul n (point m)
  rw [guard_point] at hm
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (point_injective.ne h))

private abbrev Source := ℂ × ℂ
private abbrev Target := Fin 3 → ℂ

private def raw (k : ℕ) (p : Source) : ℂ :=
  (basis k p.1 * p.2 / ((k : ℂ) + 1)) ^ (k + 1)

private theorem raw_smooth (k : ℕ) : ContDiff ℂ 1 (raw k) := by
  have h : ContDiff ℂ 1 (basis k) := (basis_diff k).contDiff
  unfold raw
  fun_prop

private theorem exists_scale (k : ℕ) :
    ∃ C : ℝ, ∀ p ∈ closedBall (0 : Source) k,
      ‖(raw k p, fderiv ℂ (raw k) p)‖ ≤ C :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (((raw_smooth k).continuous.prodMk
      ((raw_smooth k).continuous_fderiv (by simp))).continuousOn)

private def scale (k : ℕ) : ℝ := max 1 (Classical.choose (exists_scale k))

private theorem scale_pos (k : ℕ) : 0 < scale k :=
  zero_lt_one.trans_le (le_max_left _ _)

-- The weights give geometric bounds for the terms and their derivatives on each closed ball.
private def weight (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k / scale k

private theorem weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  exact div_pos (by positivity) (scale_pos k)

private theorem weight_le_one (k : ℕ) : weight k ≤ 1 := by
  unfold weight
  apply (div_le_one (scale_pos k)).2
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_max_left _ _)

private def term (k : ℕ) (p : Source) : ℂ := (weight k : ℂ) • raw k p

private theorem term_diff (k : ℕ) : Differentiable ℂ (term k) := by
  have h := (raw_smooth k).differentiable (by simp)
  unfold term
  fun_prop

private theorem norm_weight_mul_le (k : ℕ) {x : ℝ} (hx : x ≤ scale k) :
    weight k * x ≤ (1 / 2 : ℝ) ^ k := by
  rw [weight, div_mul_eq_mul_div, div_le_iff₀ (scale_pos k)]
  gcongr

private theorem term_bounds (k : ℕ) (p : Source) (hp : p ∈ closedBall 0 k) :
    ‖term k p‖ ≤ (1 / 2 : ℝ) ^ k ∧
      ‖fderiv ℂ (term k) p‖ ≤ (1 / 2 : ℝ) ^ k := by
  have h := (Classical.choose_spec (exists_scale k) p hp).trans (le_max_right 1 _)
  constructor
  · rw [term, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos k)]
    exact norm_weight_mul_le k ((norm_fst_le _).trans h)
  · change ‖fderiv ℂ ((weight k : ℂ) • raw k) p‖ ≤ _
    rw [fderiv_const_smul_field]
    change ‖(weight k : ℂ) • fderiv ℂ (raw k) p‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos k)]
    exact norm_weight_mul_le k ((norm_snd_le _).trans h)

private theorem summable_geometric_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem term_summable (p : Source) : Summable (fun k => term k p) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖p‖
  apply summable_geometric_half.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with k hk
  apply (term_bounds k p _).1
  rw [mem_closedBall, dist_zero_right]
  exact hN.trans (Nat.cast_le.mpr hk)

private def series (p : Source) : ℂ := ∑' k, term k p

private theorem series_diff : Differentiable ℂ series := by
  intro p
  let R : ℝ := ‖p‖ + 1
  have hp : p ∈ ball (0 : Source) R := by simp [R]
  have hbound : ∀ᶠ k : ℕ in cofinite, ∀ x ∈ ball (0 : Source) R,
      ‖fderiv ℂ (term k) x‖ ≤ (1 / 2 : ℝ) ^ k := by
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    apply (term_bounds k x _).2
    rw [mem_ball, dist_zero_right] at hx
    rw [mem_closedBall, dist_zero_right]
    exact hx.le.trans (hN.trans (Nat.cast_le.mpr hk))
  apply (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (tendstoUniformlyOn_tsum_of_cofinite_eventually summable_geometric_half hbound)
    (fun s x _ => HasFDerivAt.fun_sum fun k _ => (term_diff k x).hasFDerivAt)
    (fun x _ => (term_summable x).hasSum) hp).differentiableAt

private def counterexample (p : Source) : Target :=
  ![p.1, guard p.1 * p.2, series p]

private theorem counterexample_diff : Differentiable ℂ counterexample := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_fst
  · exact (guard_diff.comp differentiable_fst).mul differentiable_snd
  · exact series_diff

private theorem series_point (n : ℕ) (w : ℂ) :
    series (point n, w) = (weight n : ℂ) * (w / ((n : ℂ) + 1)) ^ (n + 1) := by
  rw [series, tsum_eq_single n]
  · simp [term, raw, basis_self, smul_eq_mul]
  · intro k hk
    simp [term, raw, basis_ne k n (Ne.symm hk)]

private theorem denominator_ne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private theorem norm_denominator (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
  push_cast
  ring

private def envelope (R : ℝ) (k : ℕ) : ℝ :=
  (2 * R / ((k : ℝ) + 1)) ^ (k + 1)

private theorem envelope_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 ≤ envelope R k := by
  unfold envelope
  positivity

private theorem envelope_summable {R : ℝ} (hR : 0 ≤ R) :
    Summable (envelope R) := by
  apply summable_geometric_half.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * R)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : 4 * R ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
  have hbase : 2 * R / ((k : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg hR k)]
  calc
    envelope R k ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

private theorem term_away_bound {R : ℝ} {k n : ℕ} (hk : k ≠ n)
    (p : Source) (hz : ‖p.1 - point n‖ < 1 / 2)
    (hv : ‖guard p.1 * p.2‖ ≤ R) :
    ‖term k p‖ ≤ envelope R k := by
  have hd : 1 / 2 ≤ ‖p.1 - point k‖ := by
    have hs := point_separated (Ne.symm hk)
    have ht := norm_add_le (point n - p.1) (p.1 - point k)
    rw [sub_add_sub_cancel, norm_sub_rev (point n) p.1] at ht
    linarith
  have hm : ‖p.1 - point k‖ * ‖basis k p.1 * p.2‖ ≤ R := by
    rw [← norm_mul, ← mul_assoc, basis_mul]
    exact hv
  have hq : ‖basis k p.1 * p.2‖ ≤ 2 * R := by
    have := mul_le_mul_of_nonneg_right hd (norm_nonneg (basis k p.1 * p.2))
    linarith
  rw [term, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos k)]
  calc
    weight k * ‖raw k p‖ ≤ ‖raw k p‖ := mul_le_of_le_one_left (norm_nonneg _) (weight_le_one k)
    _ ≤ envelope R k := by
      rw [raw, norm_pow, norm_div, norm_denominator, envelope]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq (by positivity)) _

-- Near one integer, the guard coordinate controls every term except the one for that integer.
private theorem remainder_bound {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (p : Source)
    (hz : ‖p.1 - point n‖ < 1 / 2) (hv : ‖guard p.1 * p.2‖ ≤ R) :
    ‖series p - term n p‖ ≤ ∑' k, envelope R k := by
  let f : ℕ → ℂ := fun k => if k = n then 0 else term k p
  have hdom (k : ℕ) : ‖f k‖ ≤ envelope R k := by
    by_cases hk : k = n
    · simp [f, hk, envelope_nonneg hR]
    · simpa [f, hk] using term_away_bound hk p hz hv
  have hf : Summable (fun k => ‖f k‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hdom (envelope_summable hR)
  have heq : series p - term n p = ∑' k, f k := by
    let g : ℕ → ℂ := fun k => if k = n then term n p else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := {n}) (by
      intro k hk
      simp only [g, if_neg (by simpa using hk : k ≠ n)])
    have hfg : (fun k => f k + g k) = (fun k => term k p) := by
      ext k
      by_cases hk : k = n <;> simp [f, g, hk]
    have hsum := hf.of_norm.tsum_add hg
    rw [hfg, tsum_eq_single n (f := g) (fun k hk => by simp [g, hk])] at hsum
    rw [series, hsum]
    simp [g]
  exact heq ▸ le_trans (norm_tsum_le_tsum_norm hf)
    (hf.tsum_le_tsum hdom (envelope_summable hR))

private theorem counterexample_proper : IsProperMap counterexample := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨counterexample_diff.continuous, ?_⟩
  intro K hK
  refine isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage counterexample_diff.continuous, ?_⟩
  obtain ⟨R, hR, hK_bound⟩ := hK.isBounded.exists_pos_norm_le
  have hc (p : Source) (hp : p ∈ counterexample ⁻¹' K) (i : Fin 3) :
      ‖counterexample p i‖ ≤ R := (norm_le_pi_norm _ i).trans (hK_bound _ hp)
  rw [isBounded_iff_forall_norm_le]
  by_contra! h
  choose p hp hpbig using fun k : ℕ => h (max R (k : ℝ))
  have hfst (k : ℕ) : ‖(p k).1‖ ≤ R := hc (p k) (hp k) 0
  have hsnd (k : ℕ) : (k : ℝ) < ‖(p k).2‖ := by
    have hh := hpbig k
    rw [Prod.norm_def, lt_max_iff] at hh
    exact (le_max_right R (k : ℝ)).trans_lt
      (hh.resolve_left (not_lt_of_ge ((hfst k).trans (le_max_left _ _))))
  have hmem (k : ℕ) : (p k).1 ∈ closedBall (0 : ℂ) R := by
    simpa using hfst k
  obtain ⟨z, _, φ, hφ, hz⟩ := tendsto_subseq_of_bounded isBounded_closedBall hmem
  have hw : Tendsto (fun k => ‖(p (φ k)).2‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k => le_of_lt (hsnd (φ k))) ?_
    exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hv (k : ℕ) : ‖guard (p (φ k)).1 * (p (φ k)).2‖ ≤ R :=
    hc (p (φ k)) (hp (φ k)) 1
  by_cases hg : guard z = 0
  · obtain ⟨n, rfl⟩ := (guard_zero _).mp hg
    let B := ∑' k, envelope R k
    have hnear : ∀ᶠ k in atTop, ‖(p (φ k)).1 - point n‖ < 1 / 2 := by
      exact hz.eventually (show {x : ℂ | ‖x - point n‖ < 1 / 2} ∈ 𝓝 (point n) by
        simpa [ball, dist_eq_norm] using ball_mem_nhds (point n) (by norm_num : (0 : ℝ) < 1 / 2))
    have hbasis : ∀ᶠ k in atTop, 1 / 2 < ‖basis n (p (φ k)).1‖ := by
      have ht := ((basis_diff n).continuous.continuousAt.tendsto.comp hz).norm
      have hn : (1 / 2 : ℝ) < ‖basis n (point n)‖ := by norm_num [basis_self]
      exact ht.eventually (lt_mem_nhds hn)
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hk := hw.eventually_ge_atTop
      (2 * ((n : ℝ) + 1) * max 1 ((R + B + 1) / weight n))
    rcases (hnear.and (hbasis.and hk)).exists with ⟨k, hnear', hbasis', hk'⟩
    have htail := remainder_bound hR.le n (p (φ k)) hnear' (hv k)
    have hseries : ‖series (p (φ k))‖ ≤ R := hc (p (φ k)) (hp (φ k)) 2
    have hterm : ‖term n (p (φ k))‖ ≤ R + B := by
      calc
        _ = ‖series (p (φ k)) - (series (p (φ k)) - term n (p (φ k)))‖ := by
          rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le ..).trans (add_le_add hseries htail)
    let A := max 1 ((R + B + 1) / weight n)
    have hA : 1 ≤ A := le_max_left _ _
    have hlow : A ≤ ‖basis n (p (φ k)).1‖ * ‖(p (φ k)).2‖ / ((n : ℝ) + 1) := by
      apply (le_div_iff₀ hd).2
      have hmul := mul_le_mul_of_nonneg_right hbasis'.le (norm_nonneg (p (φ k)).2)
      change 2 * ((n : ℝ) + 1) * A ≤ ‖(p (φ k)).2‖ at hk'
      nlinarith
    have hApow : A ≤ A ^ (n + 1) := by
      rw [pow_succ, mul_comm]
      exact le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hA)
    have hlarge : R + B + 1 ≤ weight n * A := by
      have hh : (R + B + 1) / weight n ≤ A := le_max_right _ _
      rw [div_le_iff₀ (weight_pos n)] at hh
      simpa [mul_comm] using hh
    rw [term, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos n),
      raw, norm_pow, norm_div, norm_mul, norm_denominator] at hterm
    have hle := mul_le_mul_of_nonneg_left
      (hApow.trans (pow_le_pow_left₀ (zero_le_one.trans hA) hlow _)) (weight_pos n).le
    linarith
  · have hpos : 0 < ‖guard z‖ := norm_pos_iff.mpr hg
    have hguard : ∀ᶠ k in atTop, ‖guard z‖ / 2 < ‖guard (p (φ k)).1‖ :=
      ((guard_diff.continuous.continuousAt.tendsto.comp hz).norm).eventually
        (lt_mem_nhds (by linarith))
    have hlarge := hw.eventually_ge_atTop ((R + 1) / (‖guard z‖ / 2))
    rcases (hguard.and hlarge).exists with ⟨k, hk, hk'⟩
    rw [div_le_iff₀ (by positivity : 0 < ‖guard z‖ / 2)] at hk'
    have hh := mul_le_mul_of_nonneg_right hk.le (norm_nonneg (p (φ k)).2)
    have hv' := hv k
    rw [norm_mul] at hv'
    nlinarith

private theorem counterexample_finite (y : Target) :
    (counterexample ⁻¹' {y}).Finite := by
  have hcoord (p : Source) (hp : p ∈ counterexample ⁻¹' {y}) (i : Fin 3) :
      counterexample p i = y i := congrFun (Set.mem_singleton_iff.mp hp) i
  have hfst (p : Source) (hp : p ∈ counterexample ⁻¹' {y}) : p.1 = y 0 :=
    hcoord p hp 0
  by_cases hg : guard (y 0) = 0
  · obtain ⟨n, hn⟩ := (guard_zero _).mp hg
    let P : Polynomial ℂ := Polynomial.X ^ (n + 1) -
      Polynomial.C (y 2 / (weight n : ℂ))
    have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos _) _
    refine Set.Finite.of_injOn (t := P.rootSet ℂ)
      (f := fun p : Source => p.2 / ((n : ℂ) + 1)) ?_ ?_ (P.rootSet_finite ℂ)
    · intro p hp
      have hs : series (point n, p.2) = y 2 := by
        have hs := hcoord p hp 2
        change series p = y 2 at hs
        rw [← hn, ← hfst p hp, Prod.eta]
        exact hs
      rw [series_point] at hs
      have hw : (weight n : ℂ) ≠ 0 := by exact_mod_cast (weight_pos n).ne'
      rw [Polynomial.mem_rootSet_of_ne hP]
      change P.eval (p.2 / ((n : ℂ) + 1)) = 0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact (eq_div_iff hw).2 (by simpa [mul_comm] using hs)
    · intro p hp q hq heq
      exact Prod.ext ((hfst p hp).trans (hfst q hq).symm)
        ((div_left_inj' (denominator_ne n)).mp heq)
  · refine (finite_singleton (y 0, y 1 / guard (y 0))).subset ?_
    intro p hp
    have hs : guard (y 0) * p.2 = y 1 := by
      simpa [counterexample, hfst p hp] using hcoord p hp 1
    exact Set.mem_singleton_iff.mpr
      (Prod.ext (hfst p hp) ((eq_div_iff hg).2 (by simpa [mul_comm] using hs)))

-- At the integer indexed by n, the remaining term is a nonzero multiple of a power of degree n + 1.
private theorem large_fiber (n : ℕ) :
    n + 1 ≤ (counterexample ⁻¹' { (![point n, 0, (weight n : ℂ)] : Target) }).ncard := by
  let y : Target := ![point n, 0, (weight n : ℂ)]
  have : Finite (counterexample ⁻¹' {y}) := (counterexample_finite y).to_subtype
  let e : rootsOfUnity (n + 1) ℂ → (counterexample ⁻¹' {y} : Set Source) := fun ζ =>
    ⟨(point n, ((n : ℂ) + 1) * ((ζ : ℂˣ) : ℂ)), by
      have hζ := (mem_rootsOfUnity' (n + 1) (ζ : ℂˣ)).mp ζ.property
      apply Set.mem_singleton_iff.mpr
      funext i
      fin_cases i
      · rfl
      · simp [counterexample, y, guard_point]
      · change series (point n, ((n : ℂ) + 1) * ((ζ : ℂˣ) : ℂ)) = (weight n : ℂ)
        rw [series_point, mul_comm ((n : ℂ) + 1),
          mul_div_cancel_right₀ _ (denominator_ne n), hζ, mul_one]⟩
  have he : Function.Injective e := by
    intro u v huv
    have hh := congrArg (fun p : (counterexample ⁻¹' {y} : Set Source) => p.val.2) huv
    exact Subtype.ext (Units.ext ((mul_right_inj' (denominator_ne n)).mp hh))
  have hc := Nat.card_le_card_of_injective e he
  change Nat.card (rootsOfUnity (n + 1) ℂ) ≤ (counterexample ⁻¹' {y}).ncard at hc
  rw [Complex.card_rootsOfUnity] at hc
  exact hc

private theorem source_stein : OMA.S_mo_132419.IsStein Source Source := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  refine ⟨2, e, e.toHomeomorph.isClosedEmbedding, e.differentiable.mdifferentiable, ?_⟩
  intro x
  rw [mfderiv_eq_fderiv, e.hasFDerivAt.fderiv]
  exact e.injective

private theorem target_stein : OMA.S_mo_132419.IsStein Target Target := by
  refine ⟨3, id, IsClosedEmbedding.id, differentiable_id.mdifferentiable, ?_⟩
  intro x
  rw [mfderiv_eq_fderiv, fderiv_id]
  exact Function.injective_id

end

theorem disprove : ¬ (type_of% @OMA.S_mo_132419.main) := by
  intro h
  obtain ⟨N, hN⟩ := h Source Target Source Target source_stein target_stein
    counterexample counterexample_diff.mdifferentiable counterexample_proper counterexample_finite
  have := (large_fiber N).trans (hN _)
  omega

end OMA.P_mo_132419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132419.main) := OMA.P_mo_132419.disprove
