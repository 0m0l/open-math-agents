import OMAStatements.S_arxiv_2311_06526

open OMA.S_arxiv_2311_06526 MeasureTheory Set

namespace CellDensityBound

noncomputable section

def excess (k s : ℝ) : ℝ := max (s-k) 0

def signalPrimitive (k m s : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..s, 2 * excess k z * z * diffusion m z

def energy {X : Type} [MeasurableSpace X] (ν : Measure X) (u : ℝ → X → ℝ) (k t : ℝ) : ℝ :=
  ∫ x, (excess k (u t x))^3 / 3 ∂ν

def energyRate {X : Type} [MeasurableSpace X] (ν : Measure X) (u gradNorm : ℝ → X → ℝ) (H : ℝ → ℝ)
    (m₁ m lam mu r k t : ℝ) : ℝ :=
  let s := u t
  let P := fun x => signalPrimitive k m (s x)
  let avg := ∫ x, H (s x) ∂ν
  0 - (∫ x, 2 * excess k (s x) * diffusion m₁ (s x) * (gradNorm t x)^2 ∂ν)
    - (∫ x, P x * (H (s x) - avg) ∂ν)
    + (∫ x, (excess k (s x))^2 * (s x * (lam - mu * (s x)^(r-1))) ∂ν)


private lemma diffusion_pos (m s : ℝ) : 0 < diffusion m s :=
  Real.rpow_pos_of_pos (by have := le_max_right s (0:ℝ); linarith) _

private lemma test_deriv (k s : ℝ) (n : ℕ) (hn : 0 < n) :
    HasDerivAt (fun z => (excess k z)^(n+1))
      (((n+1 : ℕ) : ℝ) * (excess k s)^n) s := by
  have poly (z : ℝ) : HasDerivAt (fun a : ℝ => (a-k)^(n+1))
      (((n+1 : ℕ) : ℝ) * (z-k)^n) z := by
    simpa [Pi.pow_def] using (((hasDerivAt_id z).sub_const k).pow (n+1))
  rcases lt_trichotomy s k with h | rfl | h
  · simp only [excess, max_eq_right (sub_nonpos.mpr h.le), zero_pow hn.ne', mul_zero]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [max_eq_right (sub_nonpos.mpr hz.le)]
  · simp only [excess, sub_self, max_self, zero_pow hn.ne', mul_zero]
    have left : HasDerivWithinAt (fun z : ℝ => max (z-s) 0 ^ (n+1)) 0 (Iic s) s := by
      apply (hasDerivAt_const s (0:ℝ)).hasDerivWithinAt.congr
      · intro z hz; change z ≤ s at hz; simp [max_eq_right (sub_nonpos.mpr hz)]
      · simp
    have base : HasDerivAt (fun z : ℝ => (z-s)^(n+1)) 0 s := by
      simpa [zero_pow hn.ne'] using poly s
    have right : HasDerivWithinAt (fun z : ℝ => max (z-s) 0 ^ (n+1)) 0 (Ici s) s := by
      apply base.hasDerivWithinAt.congr
      · intro z hz; change s ≤ z at hz; simp [max_eq_left (sub_nonneg.mpr hz)]
      · simp
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using left.union right
  · simp only [excess, max_eq_left (sub_nonneg.mpr h.le)]
    apply (poly s).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [max_eq_left (sub_nonneg.mpr hz.le)]

private lemma primitive_deriv (k m s : ℝ) :
    HasDerivAt (signalPrimitive k m) (2 * excess k s * s * diffusion m s) s := by
  have hd : Continuous (diffusion m) := by
    unfold diffusion
    exact Continuous.rpow_const (by fun_prop) (fun z => Or.inl (by
      have := le_max_right z (0:ℝ); linarith))
  have hc : Continuous (fun z => 2 * excess k z * z * diffusion m z) := by
    unfold excess
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma primitive_properties (k m : ℝ) :
    Continuous (signalPrimitive k m) ∧ MonotoneOn (signalPrimitive k m) (Ici 0) := by
  have hd : Continuous (diffusion m) := by
    unfold diffusion
    exact Continuous.rpow_const (by fun_prop) (fun s => Or.inl (by
      have := le_max_right s (0:ℝ); linarith))
  have hc : Continuous (fun z => 2 * excess k z * z * diffusion m z) := by
    unfold excess
    fun_prop
  refine ⟨intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0, ?_⟩
  intro a ha b _ hab
  unfold signalPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg hab
  intro z hz
  have hz' : 0 ≤ z := le_trans ha hz.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hz')
    (diffusion_pos m z).le

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

private lemma integrable_cont {p : X → ℝ} (hp : Continuous p) : Integrable p ν :=
  hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)

/-- Chebyshev's covariance inequality without any ordering of the habitat. -/
private lemma covariance {p h : X → ℝ} (hp : Continuous p) (hh : Continuous h)
    (hpair : ∀ x y, 0 ≤ (p x - p y) * (h x - h y)) :
    0 ≤ ∫ x, p x * (h x - ∫ y, h y ∂ν) ∂ν := by
  have ip := integrable_cont (ν := ν) hp
  have ih := integrable_cont (ν := ν) hh
  have iph : Integrable (fun x => p x*h x) ν := integrable_cont (hp.mul hh)
  have row (x : X) : 0 ≤ p x*h x - p x*(∫ y, h y ∂ν) -
      h x*(∫ y, p y ∂ν) + ∫ y, p y*h y ∂ν := by
    have hn := integral_nonneg (μ := ν) (f := fun y => p x*h x - p x*h y - h x*p y + p y*h y)
      (fun y => by change 0 ≤ p x*h x-p x*h y-h x*p y+p y*h y; nlinarith only [hpair x y])
    have irow : Integrable (fun y => p x*h x - p x*h y - h x*p y) ν :=
      ((integrable_const _).sub (ih.const_mul _)).sub (ip.const_mul _)
    have irow' : Integrable (fun y => p x*h x - p x*h y) ν :=
      (integrable_const _).sub (ih.const_mul _)
    rw [integral_add irow iph, integral_sub irow' (ip.const_mul _),
      integral_sub (integrable_const _) (ih.const_mul _)] at hn
    simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using hn
  have both : 0 ≤ ∫ x, p x*h x - p x*(∫ y, h y ∂ν) - h x*(∫ y, p y ∂ν) +
      (∫ y, p y*h y ∂ν) ∂ν := integral_nonneg row
  have iout : Integrable (fun x => p x*h x - p x*(∫ y, h y ∂ν) - h x*(∫ y, p y ∂ν)) ν :=
    (iph.sub (ip.mul_const _)).sub (ih.mul_const _)
  have iout' : Integrable (fun x => p x*h x - p x*(∫ y, h y ∂ν)) ν :=
    iph.sub (ip.mul_const _)
  rw [integral_add iout (integrable_const _), integral_sub iout' (ih.mul_const _),
    integral_sub iph (ip.mul_const _)] at both
  simp only [integral_const, probReal_univ, one_smul, integral_mul_const] at both
  simp_rw [mul_sub]
  rw [integral_sub iph (ip.mul_const _), integral_mul_const]
  linarith only [both]

private lemma rate_nonpos {u gradNorm : ℝ → X → ℝ} {H : ℝ → ℝ}
    {m₁ m lam mu r k t : ℝ} (hmu : 0 < mu) (hr : 1 < r) (hk : 0 ≤ k)
    (hcap : lam ≤ mu*k^(r-1)) (hc : Continuous H) (hmono : MonotoneOn H (Ici 0))
    (hu : Continuous (u t)) (hn : ∀ x, 0 ≤ u t x) :
    energyRate ν u gradNorm H m₁ m lam mu r k t ≤ 0 := by
  obtain ⟨pc, pm⟩ := primitive_properties k m
  have drift := covariance (ν := ν) (pc.comp hu) (hc.comp hu) (fun x y => by
    rcases le_total (u t x) (u t y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pm (hn x) (hn y) h))
        (sub_nonpos.mpr (hmono (hn x) (hn y) h))
    · exact mul_nonneg (sub_nonneg.mpr (pm (hn y) (hn x) h))
        (sub_nonneg.mpr (hmono (hn y) (hn x) h)))
  have diff : 0 ≤ ∫ x, 2 * excess k (u t x) * diffusion m₁ (u t x) * (gradNorm t x)^2 ∂ν := integral_nonneg
    (fun x => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (le_max_right (u t x-k) 0)) (diffusion_pos m₁ (u t x)).le) (sq_nonneg (gradNorm t x)))
  have growth : (∫ x, (excess k (u t x))^2 * (u t x * (lam-mu*(u t x)^(r-1))) ∂ν) ≤ 0 := by
    apply integral_nonpos
    intro x
    by_cases h : u t x ≤ k
    · simp [excess, max_eq_right (sub_nonpos.mpr h)]
    · have hpow := Real.rpow_le_rpow hk (le_of_not_ge h) (sub_nonneg.mpr hr.le)
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (hn x)
          (sub_nonpos.mpr (hcap.trans (mul_le_mul_of_nonneg_left hpow hmu.le))))
  unfold energyRate
  dsimp only [Function.comp_apply] at drift
  dsimp only
  linarith only [diff, drift, growth]

end
end CellDensityBound

open CellDensityBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_06526.main := by
  intro X _ _ _ _ ν _ _ u gradNorm mixed f g m₁ m lam mu r chi xi T M hT hM hlam hmu hr _ _
    hf hg hmono hu hbal hinitial t ht x
  let a := (lam/mu)^((r-1)⁻¹)
  let K := max M a
  have hK : 0 ≤ K := hM.trans (le_max_left _ _)
  have hinit (x : X) : u 0 x ≤ K := (hinitial x).trans (le_max_left _ _)
  have hpos : 0 < r-1 := sub_pos.mpr hr
  have hratio : 0 < lam/mu := div_pos hlam hmu
  have ha : 0 ≤ a := (Real.rpow_pos_of_pos hratio _).le
  have hpow : a^(r-1) = lam/mu := by
    simp [a, ← Real.rpow_mul hratio.le, hpos.ne']
  have hcap : lam ≤ mu*K^(r-1) := by
    have h := Real.rpow_le_rpow ha (le_max_right M a) hpos.le
    rw [hpow] at h
    linarith only [(div_le_iff₀ hmu).mp h, mul_comm mu (K^(r-1))]
  change u t x ≤ K
  have cube (s : ℝ) : HasDerivAt (fun z => (excess K z)^3 / 3) ((excess K s)^2) s := by
    exact ((CellDensityBound.test_deriv K s 2 (by decide)).div_const 3).congr_deriv (by push_cast; ring)
  have square (s : ℝ) : HasDerivAt (fun z => (excess K z)^2) (2*excess K s) s := by
    simpa using CellDensityBound.test_deriv K s 1 (by decide)
  have contB : Continuous (fun s => 2 * excess K s) := by unfold excess; fun_prop
  obtain ⟨hc, hdens⟩ := hbal.1 _ _ _ cube square contB
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (energy ν u K)
      (energyRate ν u gradNorm (fun z => xi*g z-chi*f z) m₁ m lam mu r K s) s := by
    have cm : Continuous (diffusion m) := by
      unfold diffusion
      exact Continuous.rpow_const (by fun_prop) (fun z => Or.inl (by
        have := le_max_right z (0:ℝ); linarith))
    have cp : Continuous (fun z => 2*excess K z*z*diffusion m z) := (contB.mul continuous_id).mul cm
    have hp := hbal.2 _ _ (CellDensityBound.primitive_deriv K m) cp s hs
    unfold energyRate
    dsimp only at hp ⊢
    rw [← hp]
    exact hdens s hs
  have decr : AntitoneOn (energy ν u K) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (fun s hs => (hd s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have h := hu s ⟨hs.1.le,hs.2.le⟩
    exact CellDensityBound.rate_nonpos hmu hr hK hcap (by fun_prop) hmono h.1 h.2
  have e0 : energy ν u K 0 = 0 := by
    simp [energy, excess, fun y => max_eq_right (sub_nonpos.mpr (hinit y))]
  have et := decr (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  rw [e0] at et
  let F := fun y => (excess K (u t y))^3 / 3
  have hF : Continuous F := by
    have h := (hu t ht).1
    dsimp [F, excess]
    fun_prop
  have nn (y : X) : 0 ≤ F y := by
    dsimp [F, excess]
    positivity
  have eqZero : ∫ y, F y ∂ν = 0 := le_antisymm et (integral_nonneg nn)
  have aeZero := (integral_eq_zero_iff_of_nonneg nn (CellDensityBound.integrable_cont hF)).mp eqZero
  have everywhere := Measure.eq_of_ae_eq aeZero hF (by fun_prop)
  have hz := congrFun everywhere x
  change (max (u t x-K) 0)^3 / 3 = 0 at hz
  by_contra! h
  rw [max_eq_left (sub_nonneg.mpr h.le)] at hz
  have hp : 0 < (u t x - K)^3 / 3 := by have := sub_pos.mpr h; positivity
  linarith
