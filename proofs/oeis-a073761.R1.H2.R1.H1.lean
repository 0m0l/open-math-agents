import OMAReductions.R_oeis_a073761_R1_H2_R1

-- Credit: @shayan621993
-- The target is H1 of @Aranduil's reduction in PR #184278.

open Filter Finset Set Complex
open scoped Topology

/-- A twice differentiated power gives a summable bound after two moments cancel. -/
private lemma cpow_remainder (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) (hn : ‖s‖ < 3)
    (t x C : ℝ) (ht : 1 ≤ t) (hx : x ∈ Icc t (t + C)) (hC : 0 ≤ C) :
    ‖(x : ℂ) ^ (-s) - (t : ℂ) ^ (-s) -
      ((x - t : ℝ) : ℂ) * (-s * (t : ℂ) ^ (-s - 1))‖ ≤
      12 * C ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
  let f (y : ℝ) := (y : ℂ) ^ (-s)
  let f' (y : ℝ) := -s * (y : ℂ) ^ (-s - 1)
  let f'' (y : ℝ) := (-s) * (-s - 1) * (y : ℂ) ^ (-s - 2)
  have f_d (y : ℝ) (hy : y ∈ Icc t (t + C)) : HasDerivAt f (f' y) y := by
    by_cases h : s = 0
    · subst s
      simpa [f, f'] using (hasDerivAt_const y (1 : ℂ))
    · exact hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) (neg_ne_zero.mpr h)
  have f'_d (y : ℝ) (hy : y ∈ Icc t (t + C)) : HasDerivAt f' (f'' y) y := by
    have hs1 : -s - 1 ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp at hh
      linarith
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h := (hasDerivAt_ofReal_cpow_const hy0 hs1).const_mul (-s)
    have he : (-s) * ((-s - 1) * (y : ℂ) ^ (-s - 1 - 1)) = f'' y := by
      rw [← mul_assoc, show -s - 1 - 1 = -s - 2 by ring]
    simpa only [he] using h
  have bound2 (y : ℝ) (hy : y ∈ Icc t (t + C)) :
      ‖f'' y‖ ≤ 12 * t ^ (-(3 / 2 : ℝ)) := by
    have hy1 : 1 ≤ y := ht.trans hy.1
    have hsm : ‖-s - 1‖ ≤ 4 := by
      exact (norm_sub_le (-s) 1).trans (by simp only [norm_neg, norm_one]; linarith)
    have hpow : ‖(y : ℂ) ^ (-s - 2)‖ ≤ t ^ (-(3 / 2 : ℝ)) := by
      rw [norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re]
      norm_num
      exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num))
    simp only [f'', norm_mul, norm_neg]
    have hprod : ‖s‖ * ‖-s - 1‖ ≤ 12 := by
      calc
        _ ≤ (3 : ℝ) * 4 := mul_le_mul hn.le hsm (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    exact mul_le_mul hprod hpow (norm_nonneg _) (by norm_num)
  let M := 12 * t ^ (-(3 / 2 : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf' (y : ℝ) (hy : y ∈ Icc t (t + C)) : ‖f' y - f' t‖ ≤ M * C := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := f') (f' := f'') (a := t) (b := t + C)
      (fun y hy => (f'_d y hy).hasDerivWithinAt) (fun y hy => bound2 y ⟨hy.1, hy.2.le⟩) y hy
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM)
  let g (y : ℝ) := f y - f t - ((y - t : ℝ) : ℂ) * f' t
  have g_d (y : ℝ) (hy : y ∈ Icc t (t + C)) : HasDerivAt g (f' y - f' t) y := by
    have hlin : HasDerivAt (fun z : ℝ => ((z - t : ℝ) : ℂ) * f' t) (f' t) y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (t : ℂ)).mul_const (f' t)
    exact ((f_d y hy).sub_const _).sub hlin
  have hg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := g) (f' := fun y => f' y - f' t) (a := t) (b := t + C)
    (fun y hy => (g_d y hy).hasDerivWithinAt) (fun y hy => hf' y ⟨hy.1, hy.2.le⟩) x hx
  have hlast : M * C * (x - t) ≤ 12 * C ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
    calc
      _ ≤ M * C * C := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hM hC)
      _ = _ := by dsimp [M]; ring
  have hg0 : g t = 0 := by simp [g]
  rw [hg0, sub_zero] at hg
  exact hg.trans hlast

open DirichletCharacter

/-- Group the Dirichlet series into full periods and continue it to zero. -/
private lemma LFunction_zero_of_moments {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) (hne : χ ≠ 1)
    (hzero : ∑ a : ZMod N, χ a = 0)
    (hone : ∑ a : ZMod N, χ a * (a.val : ℂ) = 0) :
    LFunction χ 0 = 0 := by
  classical
  let U : Set ℂ := {s | -(1 / 2 : ℝ) < s.re} ∩ Metric.ball 0 3
  let block (m : ℕ) (s : ℂ) : ℂ :=
    ∑ a : ZMod N, χ a * ((a.val + N * m : ℕ) : ℂ) ^ (-s)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hconv : Convex ℝ U :=
    (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  have hz : (0 : ℂ) ∈ U := by norm_num [U]
  have ht : (2 : ℂ) ∈ U := by norm_num [U, Metric.mem_ball, dist_zero_right, Complex.norm_ofNat]
  have hblock (m : ℕ) : Differentiable ℂ (block m) := by
    refine Differentiable.fun_sum fun a _ => ?_
    by_cases hz : a.val + N * m = 0
    · have ha : a = 0 := by
        have ha' : a.val = 0 := by omega
        exact (ZMod.val_eq_zero _).mp ha'
      simp [ha, χ.map_zero' hN]
    · exact (differentiable_const (c := χ a)).mul
        (differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.mpr hz)))
  have hbound (m : ℕ) (s : ℂ) (hs : s ∈ U) :
      ‖block (m + 1) s‖ ≤ (N : ℝ) * (12 * (N : ℝ) ^ 2) *
        ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    let t : ℝ := (N * (m+1) : ℕ)
    have ht' : 1 ≤ t := by
      dsimp only [t]
      exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos N) (Nat.succ_pos m)) : 1 ≤ N * (m+1))
    have hmt : ((m + 1 : ℕ) : ℝ) ≤ t := by
      dsimp only [t]
      exact_mod_cast Nat.le_mul_of_pos_left (m+1) (NeZero.pos N)
    have hu : ‖s‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using hs.2
    let A : ℂ := (t : ℂ) ^ (-s)
    let D : ℂ := -s * (t : ℂ) ^ (-s - 1)
    have heq : block (m + 1) s = ∑ a : ZMod N,
        χ a * (((a.val + N * (m+1) : ℕ) : ℂ) ^ (-s) - A - (a.val : ℂ) * D) := by
      simp only [block, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, hzero, hone, zero_mul,
        sub_zero]
    rw [heq]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ZMod N, 12 * (N : ℝ) ^ 2 * ((m+1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
        have hmem : (t + (a.val : ℝ)) ∈ Icc t (t + (N : ℝ)) := by
          refine ⟨by linarith [show (0 : ℝ) ≤ a.val by positivity], add_le_add_right (Nat.cast_le.mpr a.val_lt.le) _⟩
        have hrem := cpow_remainder s hs.1 hu t (t + (a.val : ℝ)) N ht' hmem
          (by positivity)
        simp only [add_sub_cancel_left, ofReal_add, ofReal_natCast] at hrem
        have he : (↑(a.val + N * (m + 1)) : ℂ) = (t : ℂ) + (a.val : ℂ) := by
          dsimp [t]; push_cast; ring
        rw [he]
        exact hrem.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.succ_pos m) hmt (by norm_num)) (by positivity))
      _ = _ := by simp [ZMod.card]; ring
  let tail (s : ℂ) := ∑' m : ℕ, block (m + 1) s
  have hu : Summable (fun m : ℕ => (N : ℝ) * (12 * (N : ℝ) ^ 2) *
        ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
      Nat.succ_injective).mul_left _)
  have hd : DifferentiableOn ℂ (fun s => block 0 s + tail s) U :=
    (hblock 0).differentiableOn.add
      (differentiableOn_tsum_of_summable_norm hu
        (fun m => (hblock (m+1)).differentiableOn) hU hbound)
  have heq (s : ℂ) (hs : 1 < s.re) : LFunction χ s = block 0 s + tail s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
      Nat.sumByResidueClasses (χ.LSeriesSummable_of_one_lt_re hs) N]
    have hterm (a : ZMod N) (m : ℕ) :
        LSeries.term (χ ·) s (a.val + N * m) =
          χ a * ((a.val + N * m : ℕ) : ℂ) ^ (-s) := by
      rw [LSeries.term_def]
      split_ifs with h
      · have hz : a.val = 0 := by omega
        have ha : a = 0 := (ZMod.val_eq_zero _).mp hz
        simp [ha, χ.map_zero' hN]
      · simp [cpow_neg, div_eq_mul_inv ]
    have hsum (a : ZMod N) : Summable (fun m : ℕ =>
          χ a * ((a.val + N * m : ℕ) : ℂ) ^ (-s)) := by
      simp_rw [← hterm]
      exact (χ.LSeriesSummable_of_one_lt_re hs).comp_injective
        (fun a b h => Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (Nat.add_left_cancel h))
    simp only [hterm, block, tail]
    have htail : (∑' m : ℕ, ∑ a : ZMod N, χ a * ((a.val + N * (m+1) : ℕ) : ℂ) ^ (-s)) =
        ∑ a : ZMod N, ∑' m : ℕ, χ a * ((a.val + N * (m+1) : ℕ) : ℂ) ^ (-s) :=
      Summable.tsum_finsetSum (fun a _ => (hsum a).comp_injective Nat.succ_injective)
    rw [htail, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => (hsum a).tsum_eq_zero_add
  have hp := (χ.differentiable_LFunction hne).differentiableOn.analyticOnNhd hU
  have hq := hd.analyticOnNhd hU
  have hnear : LFunction χ =ᶠ[𝓝 (2 : ℂ)] (fun s => block 0 s + tail s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact heq s hs
  rw [hp.eqOn_of_preconnected_of_eventuallyEq hq hconv.isPreconnected ht hnear hz]
  simp [block, tail, hzero]
/-- Apply the functional equation to the inverse character at zero. -/
private lemma primitive_odd_nonzero_at_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) (hp : χ.IsPrimitive) (ho : χ.Odd) :
    LFunction χ 0 ≠ 0 := by
  intro hz
  have hχ : χ ≠ 1 := by
    intro h
    exact hN.symm (by simpa [h, IsPrimitive, conductor_one] using hp)
  have hc : completedLFunction χ 0 = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hN), ho.gammaFactor_def] at hz
    have hg : Gammaℝ ((0 : ℂ) + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
    exact (div_eq_zero_iff.mp hz).resolve_right hg
  have hip : χ⁻¹.IsPrimitive := by simpa [IsPrimitive, conductor_inv] using hp
  have hfun := hip.completedLFunction_one_sub 0
  simp only [sub_zero, inv_inv, hc, mul_zero] at hfun
  apply (LFunction_apply_one_ne_zero (show χ⁻¹ ≠ 1 by simpa using hχ))
  rw [LFunction_eq_completed_div_gammaFactor _ 1 (Or.inr hN), hfun, zero_div]

private def fiveValue (a : ZMod 5) : ℂ :=
  match a.val with
  | 1 => 1
  | 2 => Complex.I
  | 3 => -Complex.I
  | 4 => -1
  | _ => 0

private noncomputable def fiveCharacter : DirichletCharacter ℂ 5 where
  toFun := fiveValue
  map_one' := rfl
  map_mul' a b := by
    change fiveValue (a*b) = fiveValue a * fiveValue b
    unfold fiveValue
    rw [ZMod.val_mul]
    fin_cases a <;> fin_cases b <;> dsimp [ZMod.val] <;> norm_num [Complex.I_mul_I]
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h : a = 0 := by
      by_contra! hn
      exact ha (isUnit_iff_ne_zero.mpr hn)
    subst a
    rfl

private lemma fiveCharacter_odd : fiveCharacter.Odd := rfl

private noncomputable def quadraticComplex (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private noncomputable def twist (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ (p * 5) :=
  (quadraticComplex p).changeLevel (Nat.dvd_mul_right p 5) *
    fiveCharacter.changeLevel (Nat.dvd_mul_left 5 p)

private lemma twist_natCast (p : ℕ) [Fact p.Prime] (a : ℕ) :
    twist p a = quadraticComplex p a * fiveCharacter a := by
  by_cases h : Nat.Coprime a (p*5)
  · let u := ZMod.unitOfCoprime a h
    have hp := changeLevel_eq_cast_of_dvd (quadraticComplex p) (Nat.dvd_mul_right p 5) u
    have h5 := changeLevel_eq_cast_of_dvd fiveCharacter (Nat.dvd_mul_left 5 p) u
    simpa only [twist, MulChar.mul_apply, u, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (Nat.dvd_mul_right p 5),
      ZMod.cast_natCast (Nat.dvd_mul_left 5 p)] using
      congrArg₂ (· * ·) hp h5
  · have hu : ¬IsUnit (a : ZMod (p*5)) := mt (ZMod.isUnit_iff_coprime _ _).mp h
    rw [MulChar.map_nonunit _ hu]
    by_cases hp : Nat.Coprime a p
    · have h5 : ¬Nat.Coprime a 5 := fun hh => h (hp.mul_right hh)
      exact (mul_eq_zero_of_right _ (MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h5))).symm
    · exact (mul_eq_zero_of_left (MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hp)) _).symm

private lemma twist_eval_unit (p : ℕ) [Fact p.Prime] (u : (ZMod (p*5))ˣ) :
    twist p u = quadraticComplex p (ZMod.cast (u : ZMod (p*5))) *
      fiveCharacter (ZMod.cast (u : ZMod (p*5))) := by
  simp only [twist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd]

private lemma twist_odd (p k : ℕ) (hp : p.Prime) (hpk : p = 20*k+1) :
    let _ : Fact p.Prime := ⟨hp⟩
    (twist p).Odd := by
  let _ : Fact p.Prime := ⟨hp⟩
  change twist p (-1) = -1
  let u : (ZMod (p*5))ˣ := -1
  change twist p u = -1
  rw [twist_eval_unit]
  have he : (quadraticChar (ZMod p)) (-1) = 1 := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  have h5 : fiveCharacter (-1) = -1 := fiveCharacter_odd
  have hu : (u : ZMod (p*5)) = -1 := rfl
  rw [hu]
  simp [quadraticComplex, he, h5, ZMod.cast_neg]

private lemma twist_primitive {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (hp2 : p ≠ 2) :
    let _ : Fact p.Prime := ⟨hp⟩
    (twist p).IsPrimitive := by
  let _ : Fact p.Prime := ⟨hp⟩
  have : NeZero (p*5) := ⟨Nat.mul_ne_zero hp.ne_zero (by decide)⟩
  let ψ := twist p
  change ψ.conductor = p*5
  have hcop : p.Coprime 5 := (Nat.coprime_primes hp (by decide)).mpr hp5
  have hc := ψ.conductor_dvd_level
  have hf : ψ.FactorsThrough ψ.conductor :=
    ⟨hc, ψ.primitiveCharacter, ψ.changeLevel_primitiveCharacter.symm⟩
  have noFive : ¬ψ.FactorsThrough 5 := by
    intro h
    have hr : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨r, hrneg⟩ := quadraticChar_exists_neg_one' hr
    let a := (Nat.chineseRemainder hcop (r : ZMod p).val 1).val
    have ha := (Nat.chineseRemainder hcop (r : ZMod p).val 1).property
    have h1 : (a : ZMod p) = r := by
      rw [← ZMod.natCast_zmod_val (r : ZMod p), ZMod.natCast_eq_natCast_iff]
      exact ha.1
    have h2 : (a : ZMod 5) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact ha.2
    have hac : a.Coprime (p*5) :=
      ((ZMod.isUnit_iff_coprime _ _).1 (h1 ▸ r.isUnit)).mul_right
        ((ZMod.isUnit_iff_coprime _ _).1 (h2 ▸ isUnit_one))
    have hψ : ψ a = (1 : ℂ) := by
      have he := changeLevel_eq_cast_of_dvd h.χ₀ h.dvd (ZMod.unitOfCoprime a hac)
      simpa [← h.eq_changeLevel, h2, ZMod.cast_natCast] using he
    rw [show ψ a = quadraticComplex p a * fiveCharacter a from twist_natCast p a, h1, h2] at hψ
    norm_num [quadraticComplex, hrneg] at hψ
  have noPrime : ¬ψ.FactorsThrough p := by
    intro h
    let a := (Nat.chineseRemainder hcop 1 4).val
    have ha := (Nat.chineseRemainder hcop 1 4).property
    have h1 : (a : ZMod p) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact ha.1
    have h2 : (a : ZMod 5) = 4 := by
      change (a : ZMod 5) = ((4 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff]
      exact ha.2
    have hac : a.Coprime (p*5) :=
      ((ZMod.isUnit_iff_coprime _ _).1 (h1 ▸ isUnit_one)).mul_right
        ((ZMod.isUnit_iff_coprime _ _).1 (h2 ▸ (by decide : IsUnit (4 : ZMod 5))))
    have hψ : ψ a = (1 : ℂ) := by
      have he := changeLevel_eq_cast_of_dvd h.χ₀ h.dvd (ZMod.unitOfCoprime a hac)
      simpa [← h.eq_changeLevel, h1, ZMod.cast_natCast] using he
    have h4 : fiveCharacter (4 : ZMod 5) = -1 := rfl
    rw [show ψ a = quadraticComplex p a * fiveCharacter a from twist_natCast p a, h1, h2, h4] at hψ
    norm_num at hψ
  have hpdiv : p ∣ ψ.conductor := by
    by_contra h
    exact noFive ((FactorsThrough.mono ψ hf) ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hc)
      (Nat.dvd_mul_left 5 p))
  have h5div : 5 ∣ ψ.conductor := by
    by_contra h
    have hprime : Nat.Prime 5 := by decide
    exact noPrime ((FactorsThrough.mono ψ hf) ((hprime.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hc)
      (Nat.dvd_mul_right p 5))
  exact Nat.dvd_antisymm hc (hcop.mul_dvd_of_dvd_of_dvd hpdiv h5div)

/-- Partition the positive representatives by their residue modulo five. -/
private lemma lane_card (k d : ℕ) (hd : d < 5) :
    ((Finset.Icc 1 (20*k)).filter (fun a : ℕ => a % 5 = d)).card = 4*k := by
  let u := if d = 0 then 5 else d
  have hu : 1 ≤ u ∧ u ≤ 5 ∧ u % 5 = d := by
    dsimp [u]
    split_ifs <;> omega
  let emb : ℕ ↪ ℕ := ⟨fun j => 5*j+u, by intro a b h; change 5*a+u = 5*b+u at h; omega⟩
  have he : (range (4*k)).map emb = (Finset.Icc 1 (20*k)).filter (fun a => a % 5 = d) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_range, mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change (1 ≤ 5*j+u ∧ 5*j+u ≤ 20*k) ∧ (5*j+u)%5=d
      omega
    · rintro ⟨⟨ha,hb⟩,hr⟩
      have hle : u ≤ a := by omega
      refine ⟨(a-u)/5, by omega, ?_⟩
      change 5*((a-u)/5)+u=a
      omega
  rw [← he, card_map, card_range]

private lemma quadratic_lanes_zero (p k : ℕ) (hp : p.Prime) (hpk : p = 20*k+1)
    (hk : 0 < k)
    (h : ∀ d < 5, 5*((Finset.Icc 1 (p-1)).filter
      (fun a : ℕ => (a : ZMod p)^(p/2)=1 ∧ a%5=d)).card = 10*k) :
    let _ : Fact p.Prime := ⟨hp⟩
    ∀ d < 5, ∑ a ∈ (Finset.Icc 1 (p-1)).filter (fun a => a%5=d), quadraticComplex p a = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro d hd
  let S := (Finset.Icc 1 (p-1)).filter (fun a => a%5=d)
  let P := fun a : ℕ => (a : ZMod p)^(p/2)=1
  have hS : S.card = 4*k := by
    dsimp [S]
    rw [show p-1=20*k by omega]
    exact lane_card k d hd
  have hP : (S.filter P).card = 2*k := by
    have he : S.filter P = (Finset.Icc 1 (p-1)).filter
        (fun a : ℕ => (a : ZMod p)^(p/2)=1 ∧ a%5=d) := by
      ext a
      simp [S, P, and_assoc, and_comm]
    have hh := h d hd
    rw [← he] at hh
    omega
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hval (a : ℕ) (ha : a ∈ S) :
      quadraticComplex p a = if P a then 1 else -1 := by
    have ha' := Finset.mem_Icc.mp (mem_filter.mp ha).1
    have hne : (a : ZMod p) ≠ 0 := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hh
      omega
    simp [quadraticComplex, quadraticChar_eq_pow_of_char_ne_two h2 hne, ZMod.card, P]
  change ∑ a ∈ S, quadraticComplex p a = 0
  rw [sum_congr rfl hval, ← sum_filter_add_sum_filter_not S P]
  have hh : (S.filter (fun a => ¬P a)).card = 2*k := by
    have hh := card_filter_add_card_filter_not (s := S) P
    omega
  have hpos : ∀ a ∈ S.filter P, (if P a then (1 : ℂ) else -1) = 1 :=
    fun a ha => if_pos (mem_filter.mp ha).2
  have hneg : ∀ a ∈ S.filter (fun a => ¬P a), (if P a then (1 : ℂ) else -1) = -1 :=
    fun a ha => if_neg (mem_filter.mp ha).2
  simp [sum_congr rfl hpos, sum_congr rfl hneg, hP, hh]

private lemma sum_range_blocks (p n : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ range (p*n), f a) =
      ∑ j ∈ range n, ∑ a ∈ range p, f (a+p*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro a ha
    congr 1
    omega

private lemma zmod_sum_val (N : ℕ) [NeZero N] (F : ZMod N → ℂ) :
    ∑ a : ZMod N, F a = ∑ a ∈ range N, F (a : ZMod N) := by
  have hval (a : Fin N) : ZMod.finEquiv N a = (a.val : ZMod N) := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) a)).symm
  rw [← (ZMod.finEquiv N).toEquiv.sum_comp]
  change (∑ a : Fin N, F (ZMod.finEquiv N a)) = _
  simp_rw [hval]
  exact Fin.sum_univ_eq_sum_range (fun a : ℕ => F (a : ZMod N)) N

/-- Group the weighted sum into the five lifts of each representative modulo p. -/
private lemma weighted_character_zero (p k : ℕ) (hp : p.Prime) (hpk : p = 20*k+1)
    (hk : 0 < k)
    (h : ∀ d < 5, 5*((Finset.Icc 1 (p-1)).filter
      (fun a : ℕ => (a : ZMod p)^(p/2)=1 ∧ a%5=d)).card = 10*k) :
    let _ : Fact p.Prime := ⟨hp⟩
    ∑ a : ZMod (p*5), twist p a * (a.val : ℂ) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p*5) := ⟨Nat.mul_ne_zero hp.ne_zero (by decide)⟩
  let Q (a : ℕ) := quadraticComplex p a
  let W (a : ℕ) : ℂ := ∑ j ∈ range 5, fiveCharacter ((a+j : ℕ) : ZMod 5) * (j : ℂ)
  dsimp only
  rw [zmod_sum_val]
  conv_lhs =>
    arg 2
    ext a
    rw [ZMod.val_natCast]
  have hgrp : (∑ a ∈ range (p*5), twist p a * ((a%(p*5) : ℕ) : ℂ)) =
      ∑ a ∈ range (p*5), twist p a * (a : ℂ) := by
    exact sum_congr rfl (fun a ha => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)])
  rw [hgrp, sum_range_blocks, sum_comm]
  have hp5 : (p : ZMod 5) = 1 := by simp [hpk, show (20 : ZMod 5) = 0 by decide]
  have hshift (a : ℕ) :
      ∑ j ∈ range 5, fiveCharacter ((a+j : ℕ) : ZMod 5) = 0 := by
    have hne5 : fiveCharacter ≠ 1 := by
      intro he
      have hh : fiveCharacter (4 : ZMod 5) = -1 := rfl
      rw [he, MulChar.one_apply (by decide : IsUnit (4 : ZMod 5))] at hh
      norm_num at hh
    have hz := fiveCharacter.sum_eq_zero_of_ne_one hne5
    have he : (∑ j ∈ range 5, fiveCharacter ((a+j : ℕ) : ZMod 5)) =
        ∑ j : ZMod 5, fiveCharacter ((a : ZMod 5) + j) := by
      rw [zmod_sum_val]
      simp [Nat.cast_add]
    rw [he]
    exact (Equiv.sum_comp (Equiv.addLeft (a : ZMod 5)) (fun x => fiveCharacter x)).trans hz
  have hrow (a : ℕ) :
      (∑ j ∈ range 5, twist p ((a+p*j : ℕ) : ZMod (p*5)) * ((a+p*j : ℕ) : ℂ)) = Q a * (p : ℂ) * W a := by
    simp_rw [twist_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      hp5, one_mul]
    change (∑ j ∈ range 5, (Q a * fiveCharacter ((a : ZMod 5)+(j : ZMod 5))) *
      ((a : ℂ)+(p : ℂ)*(j : ℂ))) = _
    calc
      _ = Q a * ((a : ℂ) * ∑ j ∈ range 5, fiveCharacter ((a+j : ℕ) : ZMod 5)) +
          Q a * (p : ℂ) * W a := by
        simp only [W, mul_sum, Nat.cast_add, ← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [hshift]; ring
  rw [sum_congr rfl (fun a _ => hrow a)]
  have hperiod (a : ℕ) : W a = W (a%5) := by
    simp only [W, Nat.cast_add, ZMod.natCast_mod]
  have hq0 : Q 0 = 0 := by simp [Q, quadraticComplex]
  have hrange : range p = insert 0 (Finset.Icc 1 (p-1)) := by
    ext a; simp [Finset.mem_Icc]; omega
  rw [hrange, sum_insert (by simp), hq0, zero_mul, zero_mul, zero_add]
  have hsplit (a : ℕ) :
      W (a % 5) * Q a = ∑ d ∈ range 5, if a%5=d then W d * Q a else 0 := by
    rw [sum_ite_eq (range 5) (a%5)]
    simp [Nat.mod_lt a (by decide : 0 < 5)]
  have hsum :
      (∑ a ∈ Finset.Icc 1 (p-1), W (a%5) * Q a) = 0 := by
    simp_rw [hsplit]
    rw [sum_comm]
    apply sum_eq_zero
    intro d hd
    rw [← sum_filter, ← mul_sum]
    simp [Q, quadratic_lanes_zero p k hp hpk hk h d (Finset.mem_range.mp hd)]
  calc
    _ = (p : ℂ) * (∑ a ∈ Finset.Icc 1 (p-1), W (a%5) * Q a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [← hperiod a]
      ring
    _ = 0 := by rw [hsum, mul_zero]

/-- An equal split would make both moments of the odd twist vanish. -/
theorem OMA.solution : OMA.R_oeis_a073761_R1_H2_R1.H1 := by
  classical
  intro p k hp hk hpk
  by_contra! h
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p*5) := ⟨Nat.mul_ne_zero hp.ne_zero (by decide)⟩
  let ψ := twist p
  have hN : p*5 ≠ 1 := by omega
  have hprim : ψ.IsPrimitive := twist_primitive hp (by omega) (by omega)
  have hodd : ψ.Odd := twist_odd p k hp hpk
  have hne : ψ ≠ 1 := by
    intro he
    exact hN.symm (by simpa [he, IsPrimitive, conductor_one] using hprim)
  have hzero : ∑ a : ZMod (p*5), ψ a = 0 := ψ.sum_eq_zero_of_ne_one hne
  have hone : ∑ a : ZMod (p*5), ψ a * (a.val : ℂ) = 0 :=
    weighted_character_zero p k hp hpk hk h
  exact primitive_odd_nonzero_at_zero hN hprim hodd
    (LFunction_zero_of_moments ψ hN hne hzero hone)