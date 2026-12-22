import OMAStatements.S_mo_359188
import Mathlib

/-! ### M1a -/
open MeasureTheory Set Topology

namespace OMAX
section Key
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma det_poly (A : E →L[ℝ] E) : ∃ p : Polynomial ℝ, p.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, p.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C +
    (1 : Matrix _ _ ℝ).map Polynomial.C).det, ?_, ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · intro t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [M, LinearMap.toMatrix_apply]; ring
    · have hij' : ¬ j = i := fun h => hij h.symm
      simp [M, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, hij, hij']
      ring

lemma det_ne_of_small (A : E →L[ℝ] E) (h : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E + A).det ≠ 0 := by
  intro h0
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero (f := ((ContinuousLinearMap.id ℝ E + A : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h1.ne'
  have h2 : v + A v = 0 := by simpa using hv
  have h3 : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
    have : v = - A v := eq_neg_of_add_eq_zero_left h2
    calc ‖v‖ = ‖A v‖ := by conv_lhs => rw [this, norm_neg]
      _ ≤ _ := A.le_opNorm v
  have : 0 < ‖v‖ := norm_pos_iff.2 hv0
  nlinarith

lemma det_pos_of_small (A : E →L[ℝ] E) (h : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  by_contra hn
  push Not at hn
  have hc : ContinuousOn (fun t : ℝ => (ContinuousLinearMap.id ℝ E + t • A).det) (Icc 0 1) := by
    obtain ⟨p, -, hp⟩ := det_poly A
    have : (fun t : ℝ => (ContinuousLinearMap.id ℝ E + t • A).det) = fun t => p.eval t := by
      ext t; rw [hp]
    rw [this]; exact p.continuous.continuousOn
  have := intermediate_value_Icc' (zero_le_one' ℝ) hc
  have h0 : (0:ℝ) ∈ Icc ((ContinuousLinearMap.id ℝ E + (1:ℝ) • A).det)
      ((ContinuousLinearMap.id ℝ E + (0:ℝ) • A).det) := by
    constructor
    · simpa using hn
    · simp [ContinuousLinearMap.det]
  obtain ⟨t, ht, ht0⟩ := this h0
  refine det_ne_of_small (t • A) ?_ ht0
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  nlinarith [ht.1, ht.2, norm_nonneg A]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma cov_small {u : E → E} (hu : ContDiff ℝ 1 u) {r : ℝ} (hs : ∀ x, r < ‖x‖ → u x = 0)
    {K : NNReal} (hK : LipschitzWith K u) {t : ℝ} (ht : |t| * K < 1) (φ : E → ℝ) :
    ∫ x in Metric.closedBall (0:E) r, φ (x + t • u x) *
      (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x).det ∂μ
      = ∫ x in Metric.closedBall (0:E) r, φ x ∂μ := by
  set B := Metric.closedBall (0:E) r
  let f : E → E := fun x => x + t • u x
  have hlip : LipschitzWith (‖t‖₊ * K) (fun x => t • u x) := by
    have := (lipschitzWith_smul (β := E) t).comp hK
    exact this
  have hsm : ‖t‖₊ * K < 1 := by
    rw [← NNReal.coe_lt_coe]; simpa using ht
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : x - y = t • u y - t • u x := by
      have : x + t • u x = y + t • u y := hxy
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h2 := hlip.dist_le_mul y x
    rw [dist_eq_norm, dist_eq_norm, ← h1] at h2
    have h3 : ((‖t‖₊ * K : NNReal) : ℝ) < 1 := by exact_mod_cast hsm
    rw [← norm_sub_rev x y] at h2
    have : ‖x - y‖ = 0 := by
      by_contra hne
      have : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hsurj : Function.Surjective f := by
    intro y
    have hcon : ContractingWith (‖t‖₊ * K) (fun x => y - t • u x) := by
      refine ⟨hsm, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_sub_left]; exact hlip.dist_le_mul a b
    refine ⟨hcon.fixedPoint, ?_⟩
    have := hcon.fixedPoint_isFixedPt
    have h1 : y - t • u hcon.fixedPoint = hcon.fixedPoint := this
    change hcon.fixedPoint + t • u hcon.fixedPoint = y
    exact (sub_eq_iff_eq_add.1 h1).symm
  have hout : ∀ x, x ∉ B → f x = x := by
    intro x hx
    have : r < ‖x‖ := by simpa [B] using hx
    simp [f, hs x this]
  have himg : f '' B = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hn
      have := hinj (hout _ hn)
      rw [this] at hn; exact hn hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      by_cases hx : x ∈ B
      · exact ⟨x, hx, rfl⟩
      · rw [hout x hx] at hy; exact absurd hy hx
  have hder : ∀ x ∈ B, HasFDerivWithinAt f (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x) B x := by
    intro x _
    have h1 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by norm_num) x).hasFDerivAt
    exact ((hasFDerivAt_id x).add (h1.const_smul t)).hasFDerivWithinAt
  have key := integral_image_eq_integral_abs_det_fderiv_smul μ Metric.isClosed_closedBall.measurableSet hder
    hinj.injOn φ
  rw [himg] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x).det := by
    apply det_pos_of_small
    rw [norm_smul, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ ht
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK) (abs_nonneg _)
  simp only [abs_of_pos hp, smul_eq_mul, f]
  ring

/-- functions polynomial along lines -/
def PolyLines (φ : C(E, ℝ)) : Prop := ∃ M : ℕ, ∀ x y : E, ∃ p : Polynomial ℝ,
  p.natDegree ≤ M ∧ ∀ t : ℝ, φ (x + t • y) = p.eval t

lemma continuous_det_one_add {u : E → E} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    Continuous fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x).det :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_const.add ((hu.continuous_fderiv (by norm_num)).const_smul t))

lemma key_poly {u : E → E} (hu : ContDiff ℝ 1 u) {r : ℝ} (hs : ∀ x, r < ‖x‖ → u x = 0)
    (φ : C(E, ℝ)) (hφ : PolyLines φ) :
    ∫ x in Metric.closedBall (0:E) r, φ (x + u x) *
      (ContinuousLinearMap.id ℝ E + fderiv ℝ u x).det ∂μ
      = ∫ x in Metric.closedBall (0:E) r, φ x ∂μ := by
  obtain ⟨M, hM⟩ := hφ
  have hcs : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r) ?_
    intro x hx
    by_contra hn
    exact hx (hs x (by simpa using hn))
  obtain ⟨K, hK⟩ := hu.lipschitzWith_of_hasCompactSupport hcs (by norm_num)
  set N := M + Module.finrank ℝ E
  let δ : ℝ := 1 / ((N + 1) * (K + 1))
  have hδ : 0 < δ := by positivity
  let v : ℕ → ℝ := fun k => δ * k
  let S := Finset.range (N + 1)
  have hv : Set.InjOn v S := by
    intro a _ b _ hab
    have : δ * (a:ℝ) = δ * b := hab
    exact_mod_cast mul_left_cancel₀ hδ.ne' this
  let c : ℕ → ℝ := fun k => (Lagrange.basis S v k).eval 1
  have hint : ∀ q : Polynomial ℝ, q.natDegree ≤ N → q.eval 1 = ∑ k ∈ S, c k * q.eval (v k) := by
    intro q hq
    have h1 : q.degree < S.card := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      simp only [S, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hq
    conv_lhs => rw [Lagrange.eq_interpolate hv h1]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c, mul_comm]
  have hsum : ∑ k ∈ S, c k = 1 := by
    have := hint 1 (by simp)
    simpa using this.symm
  have hpt : ∀ x, φ (x + u x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u x).det
      = ∑ k ∈ S, c k * (φ (x + v k • u x) * (ContinuousLinearMap.id ℝ E + v k • fderiv ℝ u x).det) := by
    intro x
    obtain ⟨p, hp, hp'⟩ := hM x (u x)
    obtain ⟨q, hq, hq'⟩ := det_poly (fderiv ℝ u x)
    have := hint (p * q) (Polynomial.natDegree_mul_le.trans (add_le_add hp hq))
    simp only [Polynomial.eval_mul, ← hp', hq', one_smul] at this
    exact this
  simp_rw [hpt]
  have hcont : ∀ t : ℝ, Continuous fun x => φ (x + t • u x) *
      (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x).det := fun t =>
    (φ.continuous.comp (continuous_id.add (hu.continuous.const_smul t))).mul (continuous_det_one_add hu t)
  rw [integral_finset_sum]
  · have : ∀ k ∈ S, ∫ x in Metric.closedBall (0:E) r, c k * (φ (x + v k • u x) *
        (ContinuousLinearMap.id ℝ E + v k • fderiv ℝ u x).det) ∂μ
        = c k * ∫ x in Metric.closedBall (0:E) r, φ x ∂μ := by
      intro k hk
      rw [integral_const_mul, cov_small μ hu hs hK]
      have hk' : (k:ℝ) < N + 1 := by exact_mod_cast Finset.mem_range.1 hk
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hK0 : (0:ℝ) ≤ K := K.2
      rw [abs_of_nonneg (by positivity)]
      simp only [v, δ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum, one_mul]
  · intro k _
    exact ((continuous_const.mul (hcont (v k))).continuousOn).integrableOn_compact (isCompact_closedBall _ _)

def polyAlg : Subalgebra ℝ C(E, ℝ) where
  carrier := {φ | PolyLines φ}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, fun x y => ?_⟩
    obtain ⟨p, hp, hp'⟩ := hM x y
    obtain ⟨q, hq, hq'⟩ := hN x y
    exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add hp hq), fun t => by simp [hp', hq']⟩
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun x y => ?_⟩
    obtain ⟨p, hp, hp'⟩ := hM x y
    obtain ⟨q, hq, hq'⟩ := hN x y
    exact ⟨p + q, (Polynomial.natDegree_add_le _ _).trans (max_le_max hp hq), fun t => by simp [hp', hq']⟩
  algebraMap_mem' := by
    intro r
    exact ⟨0, fun x y => ⟨Polynomial.C r, by simp, fun t => by simp⟩⟩

lemma polyAlg_sep : (polyAlg (E := E)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨l, hl⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hxy
  refine ⟨l, ⟨⟨l, l.continuous⟩, ⟨1, fun a b => ⟨Polynomial.C (l a) + Polynomial.C (l b) * Polynomial.X, ?_, ?_⟩⟩, rfl⟩, hl⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  · intro t; simp; ring

theorem key {u : E → E} (hu : ContDiff ℝ 1 u) {r : ℝ} (hs : ∀ x, r < ‖x‖ → u x = 0)
    (φ : C(E, ℝ)) :
    ∫ x in Metric.closedBall (0:E) r, φ (x + u x) *
      (ContinuousLinearMap.id ℝ E + fderiv ℝ u x).det ∂μ
      = ∫ x in Metric.closedBall (0:E) r, φ x ∂μ := by
  set B := Metric.closedBall (0:E) r
  have hB : IsCompact B := isCompact_closedBall _ _
  let J : E → ℝ := fun x => (ContinuousLinearMap.id ℝ E + fderiv ℝ u x).det
  have hJ : Continuous J := by
    have := continuous_det_one_add hu 1
    simpa [J] using this
  have hf : Continuous fun x => x + u x := continuous_id.add hu.continuous
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hJ.continuousOn
  let K := B ∪ (fun x => x + u x) '' B
  have hKc : IsCompact K := hB.union (hB.image hf)
  have hfin : μ B < ⊤ := hB.measure_lt_top
  let D : ℝ := (|C| + 1) * μ.real B
  have hD : 0 ≤ D := by positivity
  have main : ∀ ε > 0, |(∫ x in B, φ (x + u x) * J x ∂μ) - ∫ x in B, φ x ∂μ| ≤ ε * D := by
    intro ε hε
    obtain ⟨g, hg, hgK⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      polyAlg_sep φ hKc hε
    have h1 := key_poly μ hu hs g hg
    have i1 : ∀ ψ : C(E, ℝ), IntegrableOn (fun x => ψ (x + u x) * J x) B μ := fun ψ =>
      (((ψ.continuous.comp hf).mul hJ).continuousOn).integrableOn_compact hB
    have i2 : ∀ ψ : C(E, ℝ), IntegrableOn (fun x => ψ x) B μ := fun ψ =>
      (ψ.continuous.continuousOn).integrableOn_compact hB
    have e1 : (∫ x in B, φ (x + u x) * J x ∂μ) - ∫ x in B, φ x ∂μ
        = ∫ x in B, ((φ (x + u x) - g (x + u x)) * J x - (φ x - g x)) ∂μ := by
      have : ∀ x, (φ (x + u x) - g (x + u x)) * J x - (φ x - g x)
        = (φ (x + u x) * J x - g (x + u x) * J x) - (φ x - g x) := fun x => by ring
      simp_rw [this]
      have s1 := integral_sub ((i1 φ).sub (i1 g)) ((i2 φ).sub (i2 g))
      have s2 := integral_sub (i1 φ) (i1 g)
      have s3 := integral_sub (i2 φ) (i2 g)
      simp only [Pi.sub_apply] at s1 s2 s3
      rw [s1, s2, s3]
      have h1' : ∫ x in B, g (x + u x) * J x ∂μ = ∫ x in B, g x ∂μ := h1
      rw [h1']; ring
    rw [e1]
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B) (C := ε * (|C| + 1))
      (f := fun x => (φ (x + u x) - g (x + u x)) * J x - (φ x - g x)) hfin ?_
    · rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      simp only [D]; ring
    · intro x hx
      have a1 := hgK (x + u x) (Or.inr ⟨x, hx, rfl⟩)
      have a2 := hgK x (Or.inl hx)
      have a3 := hC x hx
      rw [Real.norm_eq_abs] at a1 a2 a3 ⊢
      rw [abs_sub_comm] at a1 a2
      calc |(φ (x + u x) - g (x + u x)) * J x - (φ x - g x)|
          ≤ |(φ (x + u x) - g (x + u x)) * J x| + |φ x - g x| := abs_sub _ _
        _ ≤ ε * |C| + ε := by
            rw [abs_mul]
            have : |J x| ≤ |C| := a3.trans (le_abs_self _)
            gcongr
        _ = ε * (|C| + 1) := by ring
  by_contra hne
  have hpos : 0 < |(∫ x in B, φ (x + u x) * J x ∂μ) - ∫ x in B, φ x ∂μ| := abs_pos.2 (sub_ne_zero.2 hne)
  have := main (|(∫ x in B, φ (x + u x) * J x ∂μ) - ∫ x in B, φ x ∂μ| / (2 * (D + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

end Key
end OMAX

/-! ### M1b -/
open MeasureTheory Set Topology

namespace OMAX
section Deg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ (f : E → ℝ) (t : Set E), ContDiff ℝ 1 f ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧ IsCompact t ∧ t ⊆ U ∧
      (∀ x ∉ t, f x = 0) ∧ ∀ x, f x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨t, ht, h1, h2⟩ := exists_compact_between hK hU h
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    (modelWithCornersSelf ℝ E) hK.isClosed h1
  refine ⟨f, t, f.contMDiff.contDiff, fun x hx => ?_, ht, h2, hf2, hf3⟩
  exact hf1.filter_mono (nhds_le_nhdsSet hx)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem c1_homotopy {g₀ g₁ : E → E} (h₀ : ContDiff ℝ 1 g₀) (h₁ : ContDiff ℝ 1 g₁) {Ω K : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (φ : C(E, ℝ))
    (hφ : ∀ x ∈ Ω, x ∉ K → ∀ s ∈ Icc (0:ℝ) 1, φ ((1 - s) • g₀ x + s • g₁ x) = 0) :
    ∫ x in Ω, φ (g₀ x) * (fderiv ℝ g₀ x).det ∂μ = ∫ x in Ω, φ (g₁ x) * (fderiv ℝ g₁ x).det ∂μ := by
  obtain ⟨r, hr⟩ := hb.closure.subset_ball (0:E)
  obtain ⟨χ, t, hχ, hχ1, -, htr, hχ0, -⟩ := cutoff hb.isCompact_closure Metric.isOpen_ball hr
  obtain ⟨η, t', hη, hη1, ht', ht'Ω, hη0, hηI⟩ := cutoff hK hΩ hKΩ
  let u₀ : E → E := fun x => χ x • (g₀ x - x)
  let G : E → E := fun x => (1 - η x) • g₀ x + η x • g₁ x
  let u₁ : E → E := fun x => χ x • (G x - x)
  have hG : ContDiff ℝ 1 G := ((contDiff_const.sub hη).smul h₀).add (hη.smul h₁)
  have hu₀ : ContDiff ℝ 1 u₀ := hχ.smul (h₀.sub contDiff_id)
  have hu₁ : ContDiff ℝ 1 u₁ := hχ.smul (hG.sub contDiff_id)
  have hout : ∀ x, r < ‖x‖ → χ x = 0 := by
    intro x hx
    apply hχ0
    intro h
    have := htr h
    simp at this; linarith
  have k₀ := key μ hu₀ (r := r) (fun x hx => by simp [u₀, hout x hx]) φ
  have k₁ := key μ hu₁ (r := r) (fun x hx => by simp [u₁, hout x hx]) φ
  rw [← k₁] at k₀
  set B := Metric.closedBall (0:E) r
  have hΩB : Ω ⊆ B := subset_closure.trans (hr.trans Metric.ball_subset_closedBall)
  have hc : ∀ {u : E → E}, ContDiff ℝ 1 u → IntegrableOn (fun x => φ (x + u x) *
      (ContinuousLinearMap.id ℝ E + fderiv ℝ u x).det) B μ := by
    intro u hu
    have h1 := continuous_det_one_add hu 1
    simp only [one_smul] at h1
    exact ((φ.continuous.comp (continuous_id.add hu.continuous)).mul h1).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have s₀ := integral_diff hΩ.measurableSet (hc hu₀) hΩB
  have s₁ := integral_diff hΩ.measurableSet (hc hu₁) hΩB
  have hd : ∫ x in B \ Ω, φ (x + u₀ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₀ x).det ∂μ
      = ∫ x in B \ Ω, φ (x + u₁ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₁ x).det ∂μ := by
    refine setIntegral_congr_fun (Metric.isClosed_closedBall.measurableSet.diff hΩ.measurableSet) ?_
    intro x hx
    have hxt : x ∉ t' := fun h => hx.2 (ht'Ω h)
    have hev : u₀ =ᶠ[𝓝 x] u₁ := by
      filter_upwards [ht'.isClosed.isOpen_compl.mem_nhds hxt] with y hy
      simp [u₀, u₁, G, hη0 y hy]
    show φ (x + u₀ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₀ x).det =
      φ (x + u₁ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₁ x).det
    rw [hev.eq_of_nhds, hev.fderiv_eq]
  have loc : ∀ {g : E → E}, ContDiff ℝ 1 g → ∀ x ∈ Ω, ((fun y => χ y • (g y - y)) =ᶠ[𝓝 x] fun y => g y - y) := by
    intro g _ x hx
    filter_upwards [hχ1 x (subset_closure hx)] with y hy
    simp [hy]
  have der : ∀ {g : E → E}, ContDiff ℝ 1 g → ∀ x ∈ Ω,
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y => χ y • (g y - y)) x) = fderiv ℝ g x := by
    intro g hg x hx
    rw [(loc hg x hx).fderiv_eq]
    have hgd := hg.differentiable (by norm_num) x
    rw [show (fun y => g y - y) = g - id from rfl, fderiv_sub hgd differentiableAt_id, fderiv_id]
    abel
  have val : ∀ {g : E → E}, ContDiff ℝ 1 g → ∀ x ∈ Ω, x + χ x • (g x - x) = g x := by
    intro g hg x hx
    have := (loc hg x hx).eq_of_nhds
    rw [this]; abel
  have a₀ : ∫ x in Ω, φ (x + u₀ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₀ x).det ∂μ
      = ∫ x in Ω, φ (g₀ x) * (fderiv ℝ g₀ x).det ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [u₀]
    rw [der h₀ x hx, val h₀ x hx]
  have a₁ : ∫ x in Ω, φ (x + u₁ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₁ x).det ∂μ
      = ∫ x in Ω, φ (g₁ x) * (fderiv ℝ g₁ x).det ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [u₁]
    rw [der hG x hx, val hG x hx]
    by_cases hxK : x ∈ K
    · have hev : G =ᶠ[𝓝 x] g₁ := by
        filter_upwards [hη1 x hxK] with y hy
        simp [G, hy]
      rw [hev.eq_of_nhds, hev.fderiv_eq]
    · have z1 : φ (G x) = 0 := hφ x hx hxK _ (hηI x)
      have z2 : φ (g₁ x) = 0 := by simpa using hφ x hx hxK 1 (by simp)
      rw [z1, z2]; simp
  have k₀' : ∫ x in B, φ (x + u₀ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₀ x).det ∂μ
     = ∫ x in B, φ (x + u₁ x) * (ContinuousLinearMap.id ℝ E + fderiv ℝ u₁ x).det ∂μ := k₀
  rw [← a₀, ← a₁]
  linarith

/-- the degree of f on Ω over the point 0 is d -/
def HasDeg (f : E → E) (Ω : Set E) (d : ℤ) : Prop :=
  ∃ ε > 0, ∀ g : E → E, ContDiff ℝ 1 g → (∀ x ∈ closure Ω, ‖g x - f x‖ < ε) →
    ∀ φ : C(E, ℝ), (∀ y, ε ≤ ‖y‖ → φ y = 0) →
      ∫ x in Ω, φ (g x) * (fderiv ℝ g x).det ∂μ = d * ∫ y, φ y ∂μ

lemma compat {f : E → E} (hf : Continuous f) {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ε : ℝ} (hfr : ∀ x ∈ frontier Ω, 3 * ε ≤ ‖f x‖) (hε : 0 < ε) {g₀ g₁ : E → E} (h₀ : ContDiff ℝ 1 g₀)
    (h₁ : ContDiff ℝ 1 g₁) (a₀ : ∀ x ∈ closure Ω, ‖g₀ x - f x‖ < ε) (a₁ : ∀ x ∈ closure Ω, ‖g₁ x - f x‖ < ε)
    (φ : C(E, ℝ)) (hφ : ∀ y, ε ≤ ‖y‖ → φ y = 0) :
    ∫ x in Ω, φ (g₀ x) * (fderiv ℝ g₀ x).det ∂μ = ∫ x in Ω, φ (g₁ x) * (fderiv ℝ g₁ x).det ∂μ := by
  let K := closure Ω ∩ {x | ‖f x‖ ≤ 2 * ε}
  have hK : IsCompact K := hb.isCompact_closure.inter_right (isClosed_le hf.norm continuous_const)
  have hKΩ : K ⊆ Ω := by
    rintro x ⟨hx, hx2⟩
    by_contra hn
    have := hfr x (by rw [frontier, hΩ.interior_eq]; exact ⟨hx, hn⟩)
    have : ‖f x‖ ≤ 2 * ε := hx2
    linarith
  refine c1_homotopy μ h₀ h₁ hΩ hb hK hKΩ φ ?_
  intro x hx hxK s hs
  apply hφ
  have hxc := subset_closure hx
  have h2 : 2 * ε < ‖f x‖ := by
    by_contra hn
    exact hxK ⟨hxc, not_lt.1 hn⟩
  have e : (1 - s) • g₀ x + s • g₁ x = f x + ((1 - s) • (g₀ x - f x) + s • (g₁ x - f x)) := by
    module
  have b : ‖(1 - s) • (g₀ x - f x) + s • (g₁ x - f x)‖ ≤ ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    nlinarith [a₀ x hxc, a₁ x hxc, hs.1, hs.2, norm_nonneg (g₀ x - f x), norm_nonneg (g₁ x - f x)]
  rw [e]
  have := norm_sub_le (f x + ((1 - s) • (g₀ x - f x) + s • (g₁ x - f x))) ((1 - s) • (g₀ x - f x) + s • (g₁ x - f x))
  rw [add_sub_cancel_right] at this
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
lemma approx {f : E → E} (hf : Continuous f) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  have h1 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (Filter.tendsto_id (x := 𝓝 (⟨f, hf⟩ : C(E, E))))) K hK
  have h2 := Metric.tendstoUniformlyOn_iff.1 h1 ε hε
  have h3 := (ContinuousMap.dense_setOfPred_contDiff (E := E) (F := E)) ⟨f, hf⟩
  rw [mem_closure_iff_frequently] at h3
  obtain ⟨g, hg1, hg2⟩ := (h3.and_eventually h2).exists
  rw [mem_ofPred_eq] at hg1
  refine ⟨g, hg1.of_le (by exact_mod_cast le_top), fun x hx => ?_⟩
  have := hg2 x hx
  rw [dist_eq_norm, norm_sub_rev] at this
  exact this

/-- HasDeg can be checked on one C^1 approximation -/
lemma hasDeg_of_approx {f : E → E} (hf : Continuous f) {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ε : ℝ} (hfr : ∀ x ∈ frontier Ω, 3 * ε ≤ ‖f x‖) (hε : 0 < ε) {g : E → E} (h₀ : ContDiff ℝ 1 g)
    (a₀ : ∀ x ∈ closure Ω, ‖g x - f x‖ < ε) {d : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ φ : C(E, ℝ), (∀ y, δ ≤ ‖y‖ → φ y = 0) →
      ∫ x in Ω, φ (g x) * (fderiv ℝ g x).det ∂μ = d * ∫ y, φ y ∂μ) : HasDeg μ f Ω d := by
  refine ⟨min ε δ, lt_min hε hδ, fun g₁ h₁ a₁ φ hφ => ?_⟩
  rw [← H φ fun y hy => hφ y ((min_le_right _ _).trans hy)]
  exact compat μ hf hΩ hb hfr hε h₁ h₀ (fun x hx => (a₁ x hx).trans_le (min_le_left _ _)) a₀ φ
    fun y hy => hφ y ((min_le_left _ _).trans hy)

lemma HasDeg.of_near {f f' : E → E} (hf : Continuous f) (hf' : Continuous f') {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {ε : ℝ} (hfr : ∀ x ∈ frontier Ω, 4 * ε ≤ ‖f x‖) (hε : 0 < ε)
    (hn : ∀ x ∈ closure Ω, ‖f' x - f x‖ < ε / 2) {d : ℤ} (H : HasDeg μ f Ω d) : HasDeg μ f' Ω d := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  obtain ⟨g, hg, hg'⟩ := approx hf hb.isCompact_closure (lt_min hε₀ (half_pos hε))
  refine hasDeg_of_approx μ hf' hΩ hb (ε := ε) ?_ hε hg ?_ (d := d) (δ := ε₀) hε₀ ?_
  · intro x hx
    have h1 := hfr x hx
    have h2 := hn x (frontier_subset_closure hx)
    have h3 := norm_sub_norm_le (f x) (f' x)
    rw [norm_sub_rev] at h3
    linarith
  · intro x hx
    have h1 := hg' x hx
    have h2 := hn x hx
    rw [norm_sub_rev] at h2
    have h3 : ‖g x - f' x‖ ≤ ‖g x - f x‖ + ‖f x - f' x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 := min_le_right ε₀ (ε / 2)
    linarith
  · intro φ hφ
    exact H g hg (fun x hx => (hg' x hx).trans_le (min_le_left _ _)) φ hφ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma exists_lower {X : Type*} [TopologicalSpace X] {f : X → E} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ ε > 0, ∀ x ∈ K, ε ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hf.norm
    exact ⟨‖f x‖, norm_pos_iff.2 (h0 x hx), fun y hy => hm hy⟩

theorem HasDeg.homotopy {H : ℝ → E → E} (hH : Continuous (Function.uncurry H)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h0 : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, H t x ≠ 0) {d : ℤ}
    (hd : HasDeg μ (H 0) Ω d) : HasDeg μ (H 1) Ω d := by
  have hfc : IsCompact (frontier Ω) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨ε', hε', hlow⟩ := exists_lower ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hfc) hH.continuousOn
    (fun p hp => h0 p.1 hp.1 p.2 hp.2)
  let ε := ε' / 4
  have hε : 0 < ε := by positivity
  have hcs : ∀ t, Continuous (H t) := fun t => hH.comp (by fun_prop : Continuous fun x => (t, x))
  have huc := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hb.isCompact_closure).uniformContinuousOn_of_continuous
    hH.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hu⟩ := huc (ε / 2) (half_pos hε)
  have step : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |t - s| < δ → HasDeg μ (H s) Ω d → HasDeg μ (H t) Ω d := by
    intro s hs t ht hst hd
    refine HasDeg.of_near μ (hcs s) (hcs t) hΩ hb (ε := ε) ?_ hε ?_ hd
    · intro x hx
      have := hlow (s, x) ⟨hs, hx⟩
      simp only [ε]; simp only [Function.uncurry] at this; linarith
    · intro x hx
      have := hu (t, x) ⟨ht, hx⟩ (s, x) ⟨hs, hx⟩ (by
        rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using hst) (by simpa using hδ))
      rw [dist_eq_norm] at this; exact this
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have ind : ∀ k : ℕ, k ≤ n + 1 → HasDeg μ (H (k / (n + 1))) Ω d := by
    intro k
    induction k with
    | zero => intro _; simpa using hd
    | succ k ih =>
      intro hk
      have hk' : (k:ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      refine step _ ⟨by positivity, ?_⟩ _ ⟨by positivity, ?_⟩ ?_ (ih (by omega))
      · rw [div_le_one (by positivity)]; linarith
      · rw [div_le_one (by positivity)]; push_cast; linarith
      · have : ((k + 1 : ℕ) : ℝ) / (n + 1) - k / (n + 1) = 1 / (n + 1) := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]; exact hn
  have := ind (n + 1) le_rfl
  have h1 : (((n + 1 : ℕ) : ℝ)) / (n + 1) = 1 := by push_cast; field_simp
  rwa [h1] at this

theorem HasDeg.unique {f : E → E} (hf : Continuous f) {Ω : Set E} (hb : Bornology.IsBounded Ω) {d d' : ℤ}
    (h : HasDeg μ f Ω d) (h' : HasDeg μ f Ω d') : d = d' := by
  obtain ⟨ε, hε, H⟩ := h
  obtain ⟨ε', hε', H'⟩ := h'
  have hm := lt_min hε hε'
  obtain ⟨g, hg, hg'⟩ := approx hf hb.isCompact_closure hm
  let φ : C(E, ℝ) := ⟨fun x => max 0 (min ε ε' - ‖x‖), by fun_prop⟩
  have hφ : ∀ y, min ε ε' ≤ ‖y‖ → φ y = 0 := by
    intro y hy
    simp only [φ, ContinuousMap.coe_mk]
    exact max_eq_left (by linarith)
  have e1 := H g hg (fun x hx => (hg' x hx).trans_le (min_le_left _ _)) φ
    (fun y hy => hφ y ((min_le_left _ _).trans hy))
  have e2 := H' g hg (fun x hx => (hg' x hx).trans_le (min_le_right _ _)) φ
    (fun y hy => hφ y ((min_le_right _ _).trans hy))
  have hpos : 0 < ∫ y, φ y ∂μ := by
    refine φ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (fun x => le_max_left _ _) (x := 0) ?_
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (min ε ε')) ?_
      intro x hx
      by_contra hn
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
      exact hx (hφ x hn.le)
    · simp [φ, hm.ne', hm.le, hm]
  have : (d:ℝ) = d' := mul_right_cancel₀ hpos.ne' (e1.symm.trans e2)
  exact_mod_cast this

theorem hasDeg_zero {f : E → E} (hf : Continuous f) {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (h0 : ∀ x ∈ closure Ω, f x ≠ 0) (hΩ : IsOpen Ω) : HasDeg μ f Ω 0 := by
  obtain ⟨ε, hε, hl⟩ := exists_lower hb.isCompact_closure hf.continuousOn h0
  refine ⟨ε / 2, half_pos hε, fun g hg hg' φ hφ => ?_⟩
  rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0:ℝ))]
  · simp
  · intro x hx
    have h1 := hl x (subset_closure hx)
    have h2 := hg' x (subset_closure hx)
    have h3 := norm_sub_norm_le (f x) (g x)
    rw [norm_sub_rev] at h3
    simp only
    rw [hφ (g x) (by linarith), zero_mul]

theorem HasDeg.add {f : E → E} (hf : Continuous f) {Ω Ω₁ Ω₂ : Set E} (hb : Bornology.IsBounded Ω)
    (h₁ : IsOpen Ω₁) (h₂ : IsOpen Ω₂) (hΩ : IsOpen Ω) (s₁ : Ω₁ ⊆ Ω) (s₂ : Ω₂ ⊆ Ω) (hd : Disjoint Ω₁ Ω₂)
    (h0 : ∀ x ∈ closure Ω, x ∉ Ω₁ → x ∉ Ω₂ → f x ≠ 0) {d₁ d₂ : ℤ}
    (H₁ : HasDeg μ f Ω₁ d₁) (H₂ : HasDeg μ f Ω₂ d₂) : HasDeg μ f Ω (d₁ + d₂) := by
  obtain ⟨ε₁, hε₁, H₁⟩ := H₁
  obtain ⟨ε₂, hε₂, H₂⟩ := H₂
  obtain ⟨ε, hε, hl⟩ := exists_lower (K := closure Ω \ (Ω₁ ∪ Ω₂)) (hb.isCompact_closure.diff (h₁.union h₂))
    hf.continuousOn (fun x hx => h0 x hx.1 (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h)))
  let e := min (ε / 2) (min ε₁ ε₂)
  have he1 : e ≤ ε / 2 := min_le_left _ _
  have he2 : e ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, lt_min (half_pos hε) (lt_min hε₁ hε₂), fun g hg hg' φ hφ => ?_⟩
  have i1 := H₁ g hg (fun x hx => (hg' x (closure_mono s₁ hx)).trans_le he2) φ (fun y hy => hφ y (he2.trans hy))
  have i2 := H₂ g hg (fun x hx => (hg' x (closure_mono s₂ hx)).trans_le he3) φ (fun y hy => hφ y (he3.trans hy))
  have hint : IntegrableOn (fun x => φ (g x) * (fderiv ℝ g x).det) (closure Ω) μ := by
    refine ContinuousOn.integrableOn_compact hb.isCompact_closure (Continuous.continuousOn ?_)
    exact (φ.continuous.comp hg.continuous).mul
      (ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by norm_num)))
  have hint' := hint.mono_set (subset_closure (s := Ω))
  have hu : Ω₁ ∪ Ω₂ ⊆ Ω := union_subset s₁ s₂
  have j1 := integral_diff (h₁.union h₂).measurableSet hint' hu
  have j2 := setIntegral_union (μ := μ) hd h₂.measurableSet (hint'.mono_set s₁) (hint'.mono_set s₂)
  have j3 : ∫ x in Ω \ (Ω₁ ∪ Ω₂), φ (g x) * (fderiv ℝ g x).det ∂μ = 0 := by
    rw [setIntegral_congr_fun (hΩ.measurableSet.diff (h₁.union h₂).measurableSet) (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      have h1 := hl x ⟨subset_closure hx.1, hx.2⟩
      have h2 := hg' x (subset_closure hx.1)
      have h3 := norm_sub_norm_le (f x) (g x)
      rw [norm_sub_rev] at h3
      simp only
      rw [hφ (g x) (by linarith), zero_mul]
  push_cast
  rw [add_mul, ← i1, ← i2]
  linarith

end Deg
end OMAX

/-! ### M1c -/
open MeasureTheory Set Topology

namespace OMAX
section Deg2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def sg (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma sg_mul_abs {x : ℝ} (hx : x ≠ 0) : (sg x : ℝ) * |x| = x := by
  unfold sg
  split_ifs with h
  · simp [abs_of_pos h]
  · have : x < 0 := lt_of_le_of_ne (not_lt.1 h) hx
    simp [abs_of_neg this]

lemma equivOfDet (A : E →L[ℝ] E) (hA : A.det ≠ 0) : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A :=
  ⟨A.toContinuousLinearEquivOfDetNeZero hA, by ext; simp⟩

lemma lower_of_det (A : E →L[ℝ] E) (hA : A.det ≠ 0) : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨e, rfl⟩ := equivOfDet A hA
  refine ⟨(‖(e.symm : E →L[ℝ] E)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have := (e.symm : E →L[ℝ] E).le_opNorm (e v)
  simp at this
  simp only [ContinuousLinearEquiv.coe_coe]
  nlinarith [norm_nonneg (e v)]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma hasDeg_linear (A : E →L[ℝ] E) (hA : A.det ≠ 0) (z : E) {r : ℝ} (hr : 0 < r) :
    HasDeg μ (fun x => A (x - z)) (Metric.ball z r) (sg A.det) := by
  obtain ⟨c, hc, hlow⟩ := lower_of_det A hA
  have hcd : ContDiff ℝ 1 (fun x => A (x - z)) := A.contDiff.comp (contDiff_id.sub contDiff_const)
  have hder : ∀ x, HasFDerivAt (fun x => A (x - z)) A x := by
    intro x
    exact A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have hinj : Function.Injective (fun x => A (x - z)) := by
    intro x y hxy
    have h1 : A (x - y) = 0 := by
      have : A (x - z) = A (y - z) := hxy
      rw [show x - y = (x - z) - (y - z) by abel, map_sub, this, sub_self]
    have := hlow (x - y)
    rw [h1, norm_zero] at this
    have h3 : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  refine hasDeg_of_approx μ hcd.continuous Metric.isOpen_ball Metric.isBounded_ball (ε := c * r / 3) ?_ (by positivity)
    hcd (by intro x _; simp; positivity) (δ := c * r) (by positivity) ?_
  · intro x hx
    have := Metric.frontier_ball_subset_sphere hx
    rw [mem_sphere_iff_norm] at this
    have h2 := hlow (x - z)
    rw [this] at h2; linarith
  · intro φ hφ
    have h1 : ∀ x, fderiv ℝ (fun x => A (x - z)) x = A := fun x => (hder x).fderiv
    simp_rw [h1]
    have h2 := integral_image_eq_integral_abs_det_fderiv_smul μ (Metric.isOpen_ball (x := z) (ε := r)).measurableSet
      (fun x _ => (hder x).hasFDerivWithinAt) hinj.injOn φ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h2
    · rw [h2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      rw [← mul_assoc, sg_mul_abs hA, mul_comm]
    · intro y hy
      apply hφ
      by_contra hn
      push Not at hn
      obtain ⟨e, he⟩ := equivOfDet A hA
      apply hy
      have h3 : A (e.symm y) = y := by rw [← he]; simp
      refine ⟨z + e.symm y, ?_, by simp [h3]⟩
      have := hlow (e.symm y)
      rw [h3] at this
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      by_contra hn'
      push Not at hn'
      nlinarith

lemma local_deg {f : E → E} (hf : Continuous f) {z : E} {A : E →L[ℝ] E} (hd : HasFDerivAt f A z)
    (hA : A.det ≠ 0) (hz : f z = 0) :
    ∃ r₀ > 0, (∀ x, ‖x - z‖ ≤ r₀ → f x = 0 → x = z) ∧ ∀ r, 0 < r → r ≤ r₀ →
      HasDeg μ f (Metric.ball z r) (sg A.det) := by
  obtain ⟨c, hc, hlow⟩ := lower_of_det A hA
  have h1 := (hasFDerivAt_iff_isLittleO.1 hd).def (half_pos hc)
  obtain ⟨r₀, hr₀, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ x, ‖x - z‖ ≤ r₀ / 2 → ‖f x - A (x - z)‖ ≤ c / 2 * ‖x - z‖ := by
    intro x hx
    have := h2 x (by rw [mem_ball_iff_norm]; linarith)
    simpa [hz] using this
  refine ⟨r₀ / 2, half_pos hr₀, ?_, ?_⟩
  · intro x hx hx0
    have h4 := h3 x hx
    rw [hx0, zero_sub, norm_neg] at h4
    have h5 := hlow (x - z)
    have h6 : ‖x - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - z)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  · intro r hr hrr
    have := HasDeg.homotopy μ (H := fun t x => A (x - z) + t • (f x - A (x - z))) (Ω := Metric.ball z r)
      (by simp only [Function.uncurry_def]; fun_prop) Metric.isOpen_ball Metric.isBounded_ball ?_ (d := sg A.det) ?_
    · simpa using this
    · intro t ht x hx h0
      have hx' := Metric.frontier_ball_subset_sphere hx
      rw [mem_sphere_iff_norm] at hx'
      have h4 := h3 x (by linarith)
      have h5 := hlow (x - z)
      have h6 : ‖A (x - z)‖ = ‖t • (f x - A (x - z))‖ := by
        have := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        rwa [norm_neg] at this
      rw [norm_smul, Real.norm_of_nonneg ht.1] at h6
      rw [hx'] at h4 h5
      have : t * ‖f x - A (x - z)‖ ≤ 1 * (c / 2 * r) := by
        apply mul_le_mul ht.2 h4 (norm_nonneg _) (by norm_num)
      nlinarith
    · simpa using hasDeg_linear μ A hA z hr

theorem hasDeg_of_zeros {f : E → E} (hf : Continuous f) (s : E → ℤ) (Z : Finset E) :
    ∀ Ω : Set E, IsOpen Ω → Bornology.IsBounded Ω →
    (∀ z ∈ Z, z ∈ Ω ∧ f z = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A z ∧ A.det ≠ 0 ∧ sg A.det = s z) →
    (∀ x ∈ closure Ω, f x = 0 → x ∈ Z) → HasDeg μ f Ω (∑ z ∈ Z, s z) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro Ω hΩ hb _ h0
    simpa using hasDeg_zero μ hf hb (fun x hx h => by simpa using h0 x hx h) hΩ
  | insert z Z hz ih =>
    intro Ω hΩ hb hZ h0
    obtain ⟨hzΩ, hz0, A, hA, hAd, hAs⟩ := hZ z (Finset.mem_insert_self _ _)
    obtain ⟨r₀, hr₀, huniq, hdeg⟩ := local_deg μ hf hA hAd hz0
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hΩ z hzΩ
    let r := min r₀ (r₁ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hr₁)
    have h1 := hdeg r hr (min_le_left _ _)
    have hcb : Metric.closedBall z r ⊆ Ω := by
      refine subset_trans ?_ hball
      apply Metric.closedBall_subset_ball
      have := min_le_right r₀ (r₁ / 2)
      simp only [r]; linarith
    have hcu : ∀ x ∈ Metric.closedBall z r, f x = 0 → x = z := by
      intro x hx
      rw [mem_closedBall_iff_norm] at hx
      exact huniq x (hx.trans (min_le_left _ _))
    have h2 := ih (Ω \ Metric.closedBall z r) (hΩ.sdiff Metric.isClosed_closedBall) (hb.subset diff_subset) ?_ ?_
    · rw [Finset.sum_insert hz, ← hAs]
      refine HasDeg.add μ hf hb Metric.isOpen_ball (hΩ.sdiff Metric.isClosed_closedBall) hΩ
        (Metric.ball_subset_closedBall.trans hcb) diff_subset ?_ ?_ h1 h2
      · exact disjoint_left.2 fun x hx hx' => hx'.2 (Metric.ball_subset_closedBall hx)
      · intro x hx hx1 hx2 hx0
        by_cases hxb : x ∈ Metric.closedBall z r
        · have := hcu x hxb hx0
          subst this
          exact hx1 (Metric.mem_ball_self hr)
        · by_cases hxΩ : x ∈ Ω
          · exact hx2 ⟨hxΩ, hxb⟩
          · have := h0 x hx hx0
            exact hxΩ (hZ x this).1
    · intro w hw
      obtain ⟨hwΩ, hw0, hw'⟩ := hZ w (Finset.mem_insert_of_mem hw)
      refine ⟨⟨hwΩ, fun h => ?_⟩, hw0, hw'⟩
      have := hcu w h hw0
      subst this; exact hz hw
    · intro x hx hx0
      have h3 := h0 x (closure_mono diff_subset hx) hx0
      rcases Finset.mem_insert.1 h3 with rfl | h3
      · exfalso
        have : closure (Ω \ Metric.closedBall x r) ⊆ (Metric.ball x r)ᶜ := by
          apply closure_minimal _ Metric.isOpen_ball.isClosed_compl
          intro y hy hy'
          exact hy.2 (Metric.ball_subset_closedBall hy')
        exact this hx (Metric.mem_ball_self hr)
      · exact h3

theorem exists_deg {f : E → E} (hf : Continuous f) {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h0 : ∀ x ∈ frontier Ω, f x ≠ 0) : ∃ d : ℤ, HasDeg μ f Ω d := by
  classical
  have hfc : IsCompact (frontier Ω) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨m, hm, hlow⟩ := exists_lower hfc hf.continuousOn h0
  obtain ⟨g₁, hg₁, hg₁'⟩ := approx hf hb.isCompact_closure (ε := m / 32) (by positivity)
  have hdiff := hg₁.differentiable (by norm_num)
  have hS : μ (g₁ '' {x | (fderiv ℝ g₁ x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (hdiff x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx)
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ Metric.ball (0:E) (m / 32), c ∉ g₁ '' {x | (fderiv ℝ g₁ x).det = 0} := by
    by_contra hn
    push Not at hn
    have h1 : μ (Metric.ball (0:E) (m / 32)) ≤ 0 := hS ▸ measure_mono hn
    exact (Metric.measure_ball_pos μ (0:E) (by positivity : 0 < m / 32)).not_ge h1
  let g : E → E := fun x => g₁ x - c
  have hg : ContDiff ℝ 1 g := hg₁.sub contDiff_const
  have hc' : ‖c‖ < m / 32 := by simpa using hc
  have hgf : ∀ x ∈ closure Ω, ‖f x - g x‖ < m / 16 := by
    intro x hx
    have h1 := hg₁' x hx
    have h2 : f x - g x = -(g₁ x - f x) + c := by simp only [g]; abel
    rw [h2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg]; linarith
  have hgfr : ∀ x ∈ frontier Ω, m / 2 ≤ ‖g x‖ := by
    intro x hx
    have h1 := hlow x hx
    have h2 := hgf x (frontier_subset_closure hx)
    have h3 := norm_sub_norm_le (f x) (g x)
    linarith
  have hder : ∀ x, HasFDerivAt g (fderiv ℝ g₁ x) x := fun x => (hdiff x).hasFDerivAt.sub_const c
  have hreg : ∀ x, g x = 0 → (fderiv ℝ g₁ x).det ≠ 0 := by
    intro x hx hx'
    exact hcS ⟨x, hx', sub_eq_zero.1 hx⟩
  have hfin : (closure Ω ∩ {x | g x = 0}).Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hb.isCompact_closure inter_subset_left
    have hcl : IsClosed (closure Ω ∩ {x | g x = 0}) :=
      isClosed_closure.inter (isClosed_eq hg.continuous continuous_const)
    have hxg : g x = 0 := by
      have : x ∈ closure (closure Ω ∩ {x | g x = 0}) := mem_closure_iff_clusterPt.2 hacc.clusterPt
      rw [hcl.closure_eq] at this
      exact this.2
    obtain ⟨r₀, hr₀, huniq, -⟩ := local_deg μ hg.continuous (hder x) (hreg x hxg) hxg
    have h1 := accPt_iff_nhds.1 hacc (Metric.ball x r₀) (Metric.ball_mem_nhds x hr₀)
    obtain ⟨y, ⟨hy1, -, hy2⟩, hy3⟩ := h1
    exact hy3 (huniq y (by rw [mem_ball_iff_norm] at hy1; exact hy1.le) hy2)
  refine ⟨_, HasDeg.of_near μ hg.continuous hf hΩ hb (ε := m / 8) ?_ (by positivity) ?_
    (hasDeg_of_zeros μ hg.continuous (fun x => sg (fderiv ℝ g₁ x).det) hfin.toFinset Ω hΩ hb ?_ ?_)⟩
  · intro x hx; have := hgfr x hx; linarith
  · intro x hx; have := hgf x hx; linarith
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hx2 : g x = 0 := hx.2
    refine ⟨?_, hx2, _, hder x, hreg x hx2, rfl⟩
    by_contra hn
    have := hgfr x (by rw [frontier, hΩ.interior_eq]; exact ⟨hx.1, hn⟩)
    rw [hx2, norm_zero] at this; linarith
  · intro x hx hx0
    rw [Set.Finite.mem_toFinset]; exact ⟨hx, hx0⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma det_order3 (A : E →L[ℝ] E) (h : ∀ x, A (A (A x)) = x) : A.det = 1 := by
  have h1 : (A : E →ₗ[ℝ] E) * (A : E →ₗ[ℝ] E) * (A : E →ₗ[ℝ] E) = 1 := by
    ext x; simp [h]
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, map_mul, map_one] at h2
  have h3 : A.det * A.det * A.det = 1 := h2
  have h4 : (A.det - 1) * (A.det ^ 2 + A.det + 1) = 0 := by ring_nf; ring_nf at h3; linarith
  rcases mul_eq_zero.1 h4 with h | h
  · linarith
  · nlinarith [sq_nonneg (A.det + 1/2)]

theorem HasDeg.conj {f : E → E} {U : Set E} (hU : IsOpen U)
    (A B : E ≃L[ℝ] E) (hA : (A : E →L[ℝ] E).det = 1) (hB : (B : E →L[ℝ] E).det = 1)
    (hAB : ∀ x ∈ closure U, f (A x) = B (f x)) {d : ℤ} (H : HasDeg μ f U d) : HasDeg μ f (A '' U) d := by
  obtain ⟨ε, hε, H⟩ := H
  let C := ‖(B.symm : E →L[ℝ] E)‖ + 1
  have hC : 0 < C := by positivity
  have hBs : ∀ v, ‖B.symm v‖ ≤ C * ‖v‖ := fun v =>
    ((B.symm : E →L[ℝ] E).le_opNorm v).trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); simp [C])
  refine ⟨ε / C, by positivity, fun g hg hg' φ hφ => ?_⟩
  let g' : E → E := fun x => B.symm (g (A x))
  have hg1 : ContDiff ℝ 1 g' := B.symm.contDiff.comp (hg.comp A.contDiff)
  let φ' : C(E, ℝ) := φ.comp ⟨B, B.continuous⟩
  have h1 := H g' hg1 ?_ φ' ?_
  · have hdg : ∀ x, HasFDerivAt g' ((B.symm : E →L[ℝ] E).comp ((fderiv ℝ g (A x)).comp (A : E →L[ℝ] E))) x := by
      intro x
      have h2 := (hg.differentiable (by norm_num) (A x)).hasFDerivAt
      exact (B.symm : E →L[ℝ] E).hasFDerivAt.comp x (h2.comp x (A : E →L[ℝ] E).hasFDerivAt)
    have hBs1 : (B.symm : E →L[ℝ] E).det = 1 := by
      have := B.det_coe_symm
      rw [this, hB, inv_one]
    have hJ : ∀ x, (fderiv ℝ g' x).det = (fderiv ℝ g (A x)).det := by
      intro x
      rw [(hdg x).fderiv]
      have h3 : ∀ P Q : E →L[ℝ] E, (P.comp Q).det = P.det * Q.det := fun P Q =>
        LinearMap.det_comp (P : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E)
      rw [h3, h3, hBs1, hA]; ring
    have c1 := integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet
      (fun x _ => (A : E →L[ℝ] E).hasFDerivAt.hasFDerivWithinAt) A.injective.injOn
      (fun y => φ (g y) * (fderiv ℝ g y).det)
    have c2 := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
      (fun x _ => (B : E →L[ℝ] E).hasFDerivAt.hasFDerivWithinAt) B.injective.injOn φ
    simp only [hA, hB, abs_one, one_smul] at c1 c2
    have hBu : (B : E →L[ℝ] E) '' univ = univ := by simp
    rw [hBu, setIntegral_univ, setIntegral_univ] at c2
    have c1' : ∫ x in A '' U, φ (g x) * (fderiv ℝ g x).det ∂μ
      = ∫ x in U, φ (g (A x)) * (fderiv ℝ g (A x)).det ∂μ := c1
    rw [c1', c2]
    simp_rw [hJ] at h1
    have h5 : ∀ x, φ' (g' x) = φ (g (A x)) := fun x => by simp [φ', g']
    simp_rw [h5] at h1
    exact h1
  · intro x hx
    have h2 : g' x - f x = B.symm (g (A x) - f (A x)) := by
      rw [hAB x hx, map_sub, B.symm_apply_apply]
    rw [h2]
    have h3 : A x ∈ closure (A '' U) := image_closure_subset_closure_image A.continuous ⟨x, hx, rfl⟩
    have h4 := hg' _ h3
    rw [lt_div_iff₀ hC] at h4
    linarith [hBs (g (A x) - f (A x))]
  · intro y hy
    apply hφ
    have := hBs (B y)
    rw [B.symm_apply_apply] at this
    rw [div_le_iff₀ hC]
    simp only [ContinuousMap.coe_mk]
    linarith

end Deg2
end OMAX

/-! ### M3 -/
open Set Topology

namespace OMAX
section GP

def Lip {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) : Prop :=
  ∃ K, LipschitzWith K f

variable {X : Type*} [MetricSpace X] [CompactSpace X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma Lip.add {f g : X → W} (hf : Lip f) (hg : Lip g) : Lip fun x => f x + g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  exact ⟨_, hK.add hL⟩

lemma Lip.sum {ι : Type*} (s : Finset ι) {f : ι → X → W} (h : ∀ i ∈ s, Lip (f i)) :
    Lip fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using LipschitzWith.const (0:W)⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Lip.clm {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (A : W →L[ℝ] W') {f : X → W} (hf : Lip f) :
    Lip fun x => A (f x) := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨_, A.lipschitz.comp hK⟩

lemma Lip.comp {Z Y X' : Type*} [PseudoEMetricSpace X'] [PseudoEMetricSpace Z] [PseudoEMetricSpace Y] {f : Z → Y} (hf : Lip f)
    {g : X' → Z} (hg : Lip g) : Lip fun x => f (g x) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  exact ⟨_, hK.comp hL⟩

lemma Lip.smul_const {f : X → ℝ} (hf : Lip f) (w : W) : Lip fun x => f x • w :=
  Lip.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight w) hf

lemma Lip.mul {f g : X → ℝ} (hf : Lip f) (hg : Lip g) : Lip fun x => f x * g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuous.continuousOn
  refine ⟨Real.toNNReal (|A| * L + |B| * K), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have h1 := hK.dist_le_mul x y
  have h2 := hL.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  have h3 : |f x| ≤ |A| := (hA x (mem_univ _)).trans (le_abs_self _)
  have h4 : |g y| ≤ |B| := (hB y (mem_univ _)).trans (le_abs_self _)
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |A| * (L * dist x y) + (K * dist x y) * |B| := by gcongr
    _ = _ := by ring

def lipAlg : Subalgebra ℝ C(X, ℝ) where
  carrier := {φ | Lip φ}
  mul_mem' := by
    intro a b ha hb
    exact Lip.mul (X := X) (f := a) (g := b) ha hb
  add_mem' := by
    intro a b ha hb
    exact Lip.add (X := X) (f := a) (g := b) ha hb
  algebraMap_mem' := by
    intro r
    exact ⟨0, LipschitzWith.const r⟩

lemma lip_approx_real (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ g : X → ℝ, Lip g ∧ ∀ x, |g x - f x| ≤ ε := by
  have hsep : (lipAlg (X := X)).SeparatesPoints := by
    intro x y hxy
    refine ⟨fun z => dist z x, ⟨⟨fun z => dist z x, by fun_prop⟩, ⟨1, LipschitzWith.dist_left x⟩, rfl⟩, ?_⟩
    simp [Ne.symm hxy]
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints lipAlg hsep f ε hε
  refine ⟨g, g.2, fun x => ?_⟩
  exact (((g : C(X, ℝ)) - f).norm_coe_le_norm x).trans hg.le

variable [FiniteDimensional ℝ W]

lemma lip_approx {f : X → W} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → W, Lip g ∧ ∀ x, ‖g x - f x‖ ≤ ε := by
  let e := (Module.finBasis ℝ W).equivFunL
  let C := ‖(e.symm : (Fin (Module.finrank ℝ W) → ℝ) →L[ℝ] W)‖ + 1
  have hC : 0 < C := by positivity
  have h1 : ∀ i, ∃ g : X → ℝ, Lip g ∧ ∀ x, |g x - e (f x) i| ≤ ε / C := fun i =>
    lip_approx_real ⟨fun x => e (f x) i, by fun_prop⟩ (by positivity)
  choose g hg hg' using h1
  refine ⟨fun x => e.symm (fun i => g i x), ?_, ?_⟩
  · refine Lip.clm (e.symm : (Fin (Module.finrank ℝ W) → ℝ) →L[ℝ] W) ?_
    choose K hK using hg
    refine ⟨Finset.univ.sup K, fun x y => ?_⟩
    rw [edist_pi_le_iff]
    intro i
    refine (hK i x y).trans ?_
    gcongr
    exact Finset.le_sup (Finset.mem_univ i)
  · intro x
    have h2 : e.symm (fun i => g i x) - f x = e.symm ((fun i => g i x) - e (f x)) := by
      rw [map_sub, e.symm_apply_apply]
    rw [h2]
    have h3 : ‖(fun i => g i x) - e (f x)‖ ≤ ε / C := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; exact hg' i x
    refine ((e.symm : (Fin (Module.finrank ℝ W) → ℝ) →L[ℝ] W).le_opNorm _).trans ?_
    calc _ ≤ C * (ε / C) := by
          apply mul_le_mul _ h3 (norm_nonneg _) hC.le
          simp [C]
      _ = ε := by field_simp

/-- finite group acting on X by Lipschitz maps and on W by linear isometries -/
structure GAct (X W Γ : Type*) [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [Group Γ] where
  act : Γ → X → X
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  lip_act : ∀ g, Lip (act g)
  rho : Γ → W →L[ℝ] W
  one_rho : ∀ w, rho 1 w = w
  mul_rho : ∀ g h w, rho (g * h) w = rho g (rho h w)
  norm_rho : ∀ g w, ‖rho g w‖ = ‖w‖

variable {Γ : Type*} [Group Γ] [Fintype Γ] (S : GAct X W Γ)

def GAct.Equi (H : X → W) : Prop := ∀ g x, H (S.act g x) = S.rho g (H x)

omit [CompactSpace X] [FiniteDimensional ℝ W] [Fintype Γ] in
lemma GAct.lip_cont (g : Γ) : Continuous (S.act g) := by
  obtain ⟨K, hK⟩ := S.lip_act g; exact hK.continuous

/-- symmetrization -/
noncomputable def GAct.sym (f : X → W) (x : X) : W := ∑ g, S.rho g (f (S.act g⁻¹ x))

omit [CompactSpace X] [FiniteDimensional ℝ W] in
lemma GAct.sym_equi (f : X → W) : S.Equi (S.sym f) := by
  intro h x
  unfold GAct.sym
  rw [map_sum]
  refine ((Equiv.sum_comp (Equiv.mulLeft h) _).symm).trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.coe_mulLeft, S.mul_rho]
  rw [← S.mul_act]
  congr 4
  group

omit [FiniteDimensional ℝ W] in
lemma GAct.sym_lip {f : X → W} (hf : Lip f) : Lip (S.sym f) :=
  Lip.sum _ fun g _ => (hf.comp (S.lip_act g⁻¹)).clm (S.rho g)

omit [CompactSpace X] [FiniteDimensional ℝ W] in
lemma GAct.sym_norm {f : X → W} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c) (x : X) : ‖S.sym f x‖ ≤ Fintype.card Γ * c := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ g, ‖S.rho g (f (S.act g⁻¹ x))‖ ≤ ∑ _g : Γ, c := Finset.sum_le_sum fun g _ => by
        rw [S.norm_rho]; exact hf _
    _ = _ := by simp

omit [CompactSpace X] [FiniteDimensional ℝ W] in
lemma GAct.sym_of_equi {H : X → W} (hH : S.Equi H) (x : X) : S.sym H x = (Fintype.card Γ : ℝ) • H x := by
  unfold GAct.sym
  have : ∀ g, S.rho g (H (S.act g⁻¹ x)) = H x := by
    intro g
    rw [← hH g, ← S.mul_act, mul_inv_cancel, S.one_act]
  simp [this, Nat.cast_smul_eq_nsmul]

lemma GAct.approx {H : X → W} (hc : Continuous H) (hH : S.Equi H) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : X → W, Lip G ∧ S.Equi G ∧ ∀ x, ‖G x - H x‖ ≤ ε := by
  obtain ⟨g, hg, hg'⟩ := lip_approx hc hε
  have hcard : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  refine ⟨fun x => (Fintype.card Γ : ℝ)⁻¹ • S.sym g x, ?_, ?_, ?_⟩
  · exact Lip.clm ((Fintype.card Γ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ W) (S.sym_lip hg)
  · intro h x
    simp only [S.sym_equi g h x, map_smul]
  · intro x
    have h1 : S.sym (fun x => g x - H x) x = S.sym g x - S.sym H x := by
      simp [GAct.sym, Finset.sum_sub_distrib]
    have h2 := S.sym_norm hg' x
    rw [h1, S.sym_of_equi hH] at h2
    have h3 : (Fintype.card Γ : ℝ)⁻¹ • S.sym g x - H x
        = (Fintype.card Γ : ℝ)⁻¹ • (S.sym g x - (Fintype.card Γ : ℝ) • H x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
    rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hcard.le, inv_mul_le_iff₀ hcard]
    exact h2

omit [CompactSpace X] [FiniteDimensional ℝ W] in
lemma GAct.free_nbhd (x₀ : X) (h : ∀ g : Γ, g ≠ 1 → S.act g x₀ ≠ x₀) :
    ∃ r > 0, ∀ g : Γ, g ≠ 1 → ∀ y, dist y x₀ ≤ r → r < dist (S.act g y) x₀ := by
  have h1 : ∀ g : Γ, ∃ r > 0, g ≠ 1 → ∀ y, dist y x₀ ≤ r → r < dist (S.act g y) x₀ := by
    intro g
    by_cases hg : g = 1
    · exact ⟨1, one_pos, fun h => absurd hg h⟩
    · have hd : 0 < dist (S.act g x₀) x₀ := dist_pos.2 (h g hg)
      obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 (S.lip_cont g) x₀ _ (half_pos hd)
      refine ⟨min (δ / 2) (dist (S.act g x₀) x₀ / 2), by positivity, fun _ y hy => ?_⟩
      have h3 := h2 y (lt_of_le_of_lt (hy.trans (min_le_left _ _)) (half_lt_self hδ))
      have h4 := dist_triangle_left (S.act g x₀) x₀ (S.act g y)
      have h5 := min_le_right (δ / 2) (dist (S.act g x₀) x₀ / 2)
      linarith
  choose r hr h2 using h1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty r, ?_, ?_⟩
  · rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun g _ => hr g
  · intro g hg y hy
    have h3 := Finset.inf'_le r (Finset.mem_univ g)
    exact lt_of_le_of_lt h3 (h2 g hg y (hy.trans h3))

omit [CompactSpace X] in
lemma bump_lip (x₀ : X) {r : ℝ} (hr : 0 < r) : ∃ χ : X → ℝ, Lip χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, dist x x₀ ≤ r / 2 → χ x = 1) ∧ ∀ x, r ≤ dist x x₀ → χ x = 0 := by
  refine ⟨fun x => max 0 (min 1 (2 - 2 / r * dist x x₀)), ?_, ?_, ?_, ?_⟩
  · have h1 : LipschitzWith (Real.toNNReal (2 / r)) (fun x => 2 - 2 / r * dist x x₀) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have : 2 - 2 / r * dist x x₀ - (2 - 2 / r * dist y x₀) = 2 / r * (dist y x₀ - dist x x₀) := by ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_sub_comm]; exact abs_dist_sub_le x y x₀
    exact ⟨_, (h1.const_min 1).const_max 0⟩
  · intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro x hx
    have : 1 ≤ 2 - 2 / r * dist x x₀ := by
      have : 2 / r * dist x x₀ ≤ 2 / r * (r / 2) := by gcongr
      have h2 : 2 / r * (r / 2) = 1 := by field_simp
      linarith
    simp only [min_eq_left this]; norm_num
  · intro x hx
    have : 2 - 2 / r * dist x x₀ ≤ 0 := by
      have : 2 / r * r ≤ 2 / r * dist x x₀ := by gcongr
      have h2 : 2 / r * r = 2 := by field_simp
      linarith
    exact max_eq_left ((min_le_right _ _).trans this)

theorem GAct.general_position (hd : ∀ g : X → W, Lip g → Dense (range g)ᶜ)
    {H : X → W} (hc : Continuous H) (hH : S.Equi H)
    (hfree : ∀ x, H x = 0 → ∀ g : Γ, g ≠ 1 → S.act g x ≠ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ H' : X → W, Continuous H' ∧ S.Equi H' ∧ (∀ x, ‖H' x - H x‖ ≤ ε) ∧ (∀ x, H' x ≠ 0) ∧
      ∀ x, ε ≤ ‖H x‖ → H' x = H x := by
  classical
  -- free region
  obtain ⟨b, hb, hbε, hbfree⟩ : ∃ b > 0, b ≤ ε ∧ ∀ x, ‖H x‖ ≤ b → ∀ g : Γ, g ≠ 1 → S.act g x ≠ x := by
    have hN : IsClosed (⋃ g : Γ, ⋃ (_ : g ≠ 1), {x | S.act g x = x}) := by
      refine isClosed_iUnion_of_finite fun g => isClosed_iUnion_of_finite fun _ => ?_
      exact isClosed_eq (S.lip_cont g) continuous_id
    obtain ⟨m, hm, hlow⟩ := exists_lower hN.isCompact hc.continuousOn (fun x hx h0 => by
      simp only [mem_iUnion] at hx
      obtain ⟨g, hg, hx⟩ := hx
      exact hfree x h0 g hg hx)
    refine ⟨min ε (m / 2), by positivity, min_le_left _ _, fun x hx g hg hgx => ?_⟩
    have h1 := hlow x (by simp only [mem_iUnion]; exact ⟨g, hg, hgx⟩)
    have h2 := min_le_right ε (m / 2)
    linarith
  let F := {x | ‖H x‖ ≤ b}
  have hF : IsCompact F := (isClosed_le hc.norm continuous_const).isCompact
  have hr : ∀ x : X, ∃ r > 0, x ∈ F → ∀ g : Γ, g ≠ 1 → ∀ y, dist y x ≤ r → r < dist (S.act g y) x := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨r, hr, h⟩ := S.free_nbhd x (hbfree x hx)
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr hfr using hr
  obtain ⟨s, hsF, hscov⟩ := hF.elim_nhds_subcover (fun x => Metric.ball x (r x / 2))
    (fun x _ => Metric.ball_mem_nhds _ (half_pos (hr x)))
  obtain ⟨H₀, hH₀l, hH₀e, hH₀n⟩ := S.approx hc hH (ε := b / 8) (by positivity)
  have hcard : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have claim : ∀ t : Finset X, t ⊆ s → ∀ η > 0, ∃ G : X → W, Lip G ∧ S.Equi G ∧ (∀ x, ‖G x - H₀ x‖ ≤ η) ∧
      ∀ i ∈ t, ∀ x, dist x i ≤ r i / 2 → G x ≠ 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ η hη; exact ⟨H₀, hH₀l, hH₀e, fun x => by simpa using hη.le, by simp⟩
    | insert i t hi ih =>
      intro hts η hη
      obtain ⟨G, hGl, hGe, hGn, hG0⟩ := ih (fun x hx => hts (Finset.mem_insert_of_mem hx)) (η / 2) (half_pos hη)
      have hGc : Continuous G := by obtain ⟨K, hK⟩ := hGl; exact hK.continuous
      have hKt : IsCompact (⋃ j ∈ t, {x | dist x j ≤ r j / 2}) :=
        (isClosed_biUnion_finset fun j _ => isClosed_le (by fun_prop) continuous_const).isCompact
      obtain ⟨m, hm, hlow⟩ := exists_lower hKt hGc.continuousOn (fun x hx => by
        simp only [mem_iUnion] at hx
        obtain ⟨j, hj, hx⟩ := hx
        exact hG0 j hj x hx)
      have hiF : i ∈ F := hsF i (hts (Finset.mem_insert_self _ _))
      obtain ⟨χ, hχl, hχI, hχ1, hχ0⟩ := bump_lip i (hr i)
      let δ := min (η / 2) (m / 2) / Fintype.card Γ
      have hδ : 0 < δ := by positivity
      obtain ⟨c, hc1, hc2⟩ := (hd G hGl).exists_mem_open Metric.isOpen_ball ⟨(0:W), Metric.mem_ball_self hδ⟩
      have hcn : ‖c‖ < δ := by simpa using hc2
      let D := S.sym (fun x => χ x • (-c))
      have hDn : ∀ x, ‖D x‖ ≤ min (η / 2) (m / 2) := by
        intro x
        have := S.sym_norm (f := fun x => χ x • (-c)) (c := δ) (fun x => by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (hχI x).1]
          nlinarith [(hχI x).1, (hχI x).2, norm_nonneg c]) x
        refine this.trans (le_of_eq ?_)
        simp only [δ]; field_simp
      refine ⟨fun x => G x + D x, hGl.add (S.sym_lip (hχl.smul_const _)), ?_, ?_, ?_⟩
      · intro g x
        simp only [hGe g x, D, S.sym_equi _ g x, map_add]
      · intro x
        have h1 : G x + D x - H₀ x = (G x - H₀ x) + D x := by abel
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        linarith [hGn x, hDn x, min_le_left (η / 2) (m / 2)]
      · intro j hj x hx h0
        replace h0 : G x + D x = 0 := h0
        rcases Finset.mem_insert.1 hj with rfl | hj
        · have hDx : D x = -c := by
            simp only [D, GAct.sym]
            rw [Finset.sum_eq_single (1:Γ)]
            · rw [inv_one, S.one_act, S.one_rho, hχ1 x hx, one_smul]
            · intro g _ hg
              have h2 := hfr j hiF g⁻¹ (inv_ne_one.2 hg) x (hx.trans (by linarith [hr j]))
              rw [hχ0 _ h2.le, zero_smul, map_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hDx] at h0
          exact hc1 ⟨x, by rw [add_neg_eq_zero] at h0; exact h0⟩
        · have h1 := hlow x (by simp only [mem_iUnion]; exact ⟨j, hj, hx⟩)
          have h2 := hDn x
          have h3 : ‖G x‖ = ‖D x‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
          linarith [min_le_right (η / 2) (m / 2)]
  obtain ⟨G, hGl, hGe, hGn, hG0⟩ := claim s (Finset.Subset.refl _) (b / 8) (by positivity)
  have hGc : Continuous G := by obtain ⟨K, hK⟩ := hGl; exact hK.continuous
  have hGH : ∀ x, ‖G x - H x‖ ≤ b / 4 := by
    intro x
    have := norm_sub_le_norm_sub_add_norm_sub (G x) (H₀ x) (H x)
    linarith [hGn x, hH₀n x]
  let θ : X → ℝ := fun x => max 0 (min 1 (2 / b * ‖H x‖ - 1))
  have hθc : Continuous θ := by fun_prop
  have hθI : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdiff : ∀ x, G x + θ x • (H x - G x) - H x = (1 - θ x) • (G x - H x) := by intro x; module
  have hdn : ∀ x, ‖G x + θ x • (H x - G x) - H x‖ ≤ b / 4 := by
    intro x
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [(hθI x).2])]
    nlinarith [hGH x, (hθI x).1, (hθI x).2, norm_nonneg (G x - H x)]
  refine ⟨fun x => G x + θ x • (H x - G x), by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro g x
    have : θ (S.act g x) = θ x := by simp only [θ, hH g x, S.norm_rho]
    simp only [this, hH g x, hGe g x, map_add, map_smul, map_sub]
  · intro x; linarith [hdn x]
  · intro x h0
    replace h0 : G x + θ x • (H x - G x) = 0 := h0
    by_cases hx : ‖H x‖ ≤ b / 2
    · have h1 : θ x = 0 := by
        refine max_eq_left ((min_le_right _ _).trans ?_)
        have : 2 / b * ‖H x‖ ≤ 2 / b * (b / 2) := by gcongr
        have h2 : 2 / b * (b / 2) = 1 := by field_simp
        linarith
      rw [h1, zero_smul, add_zero] at h0
      have hxF : x ∈ F := by
        show ‖H x‖ ≤ b
        linarith
      have := hscov hxF
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, hxi⟩ := this
      exact hG0 i hi x (Metric.mem_ball.1 hxi).le h0
    · have h1 := hdn x
      rw [h0, zero_sub, norm_neg] at h1
      linarith
  · intro x hx
    have h1 : θ x = 1 := by
      have : 1 ≤ 2 / b * ‖H x‖ - 1 := by
        have : 2 / b * b ≤ 2 / b * ‖H x‖ := by gcongr; linarith
        have h2 : 2 / b * b = 2 := by field_simp
        linarith
      simp only [θ, min_eq_left this]; norm_num
    simp only [h1, one_smul, add_sub_cancel]

end GP
end OMAX

/-! ### M2 -/
open MeasureTheory Set Topology

namespace OMAX
section Mod3

abbrev C3 := Multiplicative (ZMod 3)

lemma c3_cases (g : C3) : g = 1 ∨ g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 2 := by
  revert g; decide

lemma iterate3 {α : Type*} {a : α → α} (h : ∀ x, a (a (a x)) = x) (g h' : C3) (x : α) :
    a^[(Multiplicative.toAdd (g * h')).val] x = a^[(Multiplicative.toAdd g).val] (a^[(Multiplicative.toAdd h').val] x) := by
  have v0 : (Multiplicative.toAdd (1 : C3)).val = 0 := by decide
  have v1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 := by decide
  have v2 : (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 := by decide
  have m11 : (Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 := by decide
  have m12 : (Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd 2 = 1 := by decide
  have m21 : (Multiplicative.ofAdd (2 : ZMod 3)) * Multiplicative.ofAdd 1 = 1 := by decide
  have m22 : (Multiplicative.ofAdd (2 : ZMod 3)) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 1 := by decide
  rcases c3_cases g with rfl | rfl | rfl <;> rcases c3_cases h' with rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, m11, m12, m21, m22, v0, v1, v2, Function.iterate_zero, id, Function.iterate_succ,
      Function.comp, h]

lemma iter_two {α : Type*} (a : α → α) (x : α) : a^[2] x = a (a x) := rfl

/-- action of the cyclic group of order 3 -/
def GAct.ofOrder3 {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : X → X) (ha : ∀ x, a (a (a x)) = x) (hl : Lip a) (B : W →L[ℝ] W) (hB : ∀ w, B (B (B w)) = w)
    (hn : ∀ w, ‖B w‖ = ‖w‖) : GAct X W C3 where
  act g x := a^[(Multiplicative.toAdd g).val] x
  one_act x := rfl
  mul_act g h x := iterate3 ha g h x
  lip_act g := by
    rcases c3_cases g with rfl | rfl | rfl
    · exact ⟨1, LipschitzWith.id⟩
    · exact hl
    · exact hl.comp hl
  rho g := B ^ (Multiplicative.toAdd g).val
  one_rho w := rfl
  mul_rho g h w := by
    simp only [ContinuousLinearMap.coe_pow']
    exact iterate3 hB g h w
  norm_rho g w := by
    rcases c3_cases g with rfl | rfl | rfl
    · rfl
    · exact hn w
    · exact (hn _).trans (hn w)

lemma GAct.ofOrder3_equi {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : X → X} {ha : ∀ x, a (a (a x)) = x} {hl : Lip a} {B : W →L[ℝ] W} {hB : ∀ w, B (B (B w)) = w}
    {hn : ∀ w, ‖B w‖ = ‖w‖} {H : X → W} : (GAct.ofOrder3 a ha hl B hB hn).Equi H ↔ ∀ x, H (a x) = B (H x) := by
  constructor
  · intro h x; exact h (Multiplicative.ofAdd 1) x
  · intro h g x
    rcases c3_cases g with rfl | rfl | rfl
    · rfl
    · exact h x
    · exact (h _).trans (congrArg B (h x))

lemma GAct.ofOrder3_free {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : X → X} {ha : ∀ x, a (a (a x)) = x} {hl : Lip a} {B : W →L[ℝ] W} {hB : ∀ w, B (B (B w)) = w}
    {hn : ∀ w, ‖B w‖ = ‖w‖} {x : X} (h : a x ≠ x) :
    ∀ g : C3, g ≠ 1 → (GAct.ofOrder3 a ha hl B hB hn).act g x ≠ x := by
  intro g hg
  rcases c3_cases g with rfl | rfl | rfl
  · exact absurd rfl hg
  · exact h
  · intro h2
    have h3 : a (a x) = x := h2
    have h4 := ha x
    rw [h3] at h4
    exact h h4

lemma dense_of_null {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hr : Module.finrank ℝ E = Module.finrank ℝ W) {O : Set E} (hO : μ O = 0)
    {g : O → W} (hg : Lip g) : Dense (range g)ᶜ := by
  borelize W
  obtain ⟨K, hK⟩ := hg
  have h1 : μH[(Module.finrank ℝ E : ℝ)] O = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ μ hO
  have h2 : μH[(Module.finrank ℝ E : ℝ)] (univ : Set O) = 0 := by
    have := (isometry_subtype_coe (s := O)).hausdorffMeasure_image (d := (Module.finrank ℝ E : ℝ))
      (Or.inl (Nat.cast_nonneg _)) univ
    rw [← this]; simpa using h1
  have h3 := hK.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _) univ
  rw [h2, mul_zero, image_univ, hr] at h3
  have h4 : μH[(Module.finrank ℝ W : ℝ)] (range g) = 0 := le_antisymm h3 zero_le
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null h4)

/-- bounded Tietze extension -/
lemma tietze_small {X W : Type*} [TopologicalSpace X] [NormalSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {O : Set X} (hO : IsClosed O) {g : O → W} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ x, ‖g x‖ ≤ ε) : ∃ G : X → W, Continuous G ∧ (∀ x : O, G x = g x) ∧ ∀ x, ‖G x‖ ≤ ε := by
  let e := (Module.finBasis ℝ W).equivFunL
  obtain ⟨G₀, hG₀⟩ := ContinuousMap.exists_restrict_eq hO (⟨fun x => e (g x), by fun_prop⟩ : C(O, Fin (Module.finrank ℝ W) → ℝ))
  let G₁ : X → W := fun x => e.symm (G₀ x)
  have h1 : ∀ x : O, G₁ x = g x := by
    intro x
    have := DFunLike.congr_fun hG₀ x
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at this
    simp only [G₁, this, e.symm_apply_apply]
  have h2 : Continuous G₁ := by fun_prop
  have hpos : ∀ x, 0 < max ε ‖G₁ x‖ := fun x => lt_max_of_lt_left hε
  refine ⟨fun x => (ε / max ε ‖G₁ x‖) • G₁ x, ?_, ?_, ?_⟩
  · refine Continuous.smul (continuous_const.div (by fun_prop) fun x => (hpos x).ne') h2
  · intro x
    simp only [h1]
    rw [max_eq_left (hn x), div_self hε.ne', one_smul]
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (hpos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma HasDeg.congr {f f' : E → E} {Ω : Set E} (h : ∀ x ∈ closure Ω, f x = f' x) {d : ℤ}
    (H : HasDeg μ f Ω d) : HasDeg μ f' Ω d := by
  obtain ⟨ε, hε, H⟩ := H
  exact ⟨ε, hε, fun g hg hg' => H g hg fun x hx => by rw [h x hx]; exact hg' x hx⟩

lemma mod3_aux (L : W ≃L[ℝ] E) (A : E ≃L[ℝ] E) (hA : ∀ x, A (A (A x)) = x) (B : W →L[ℝ] W)
    (hB : ∀ w, B (B (B w)) = w) (hBn : ∀ w, ‖B w‖ = ‖w‖) (r : E → ℝ) (s : Finset E) :
    (∀ i ∈ s, 0 < r i ∧ ∀ y ∈ Metric.closedBall i (r i), A y ∉ Metric.closedBall i (r i) ∧
      A (A y) ∉ Metric.closedBall i (r i)) →
    ∀ (U : Set E) (f : E → W), IsOpen U → Bornology.IsBounded U → (∀ x, A x ∈ U ↔ x ∈ U) → Continuous f →
      (∀ x, f (A x) = B (f x)) → (∀ x ∈ frontier U, f x ≠ 0) →
      (∀ x ∈ closure U, f x = 0 → ∃ i ∈ s, x ∈ Metric.ball i (r i) ∨ A x ∈ Metric.ball i (r i) ∨
        A (A x) ∈ Metric.ball i (r i)) →
      ∀ d : ℤ, HasDeg μ (fun x => L (f x)) U d → 3 ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ U f hU hb _ hf _ _ h0 d hd
    have h1 := hasDeg_zero μ (f := fun x => L (f x)) (by fun_prop) hb (fun x hx h => by
      have := h0 x hx (by simpa using h)
      simp at this) hU
    rw [hd.unique μ (by fun_prop) hb h1]; exact dvd_zero _
  | insert i s hi ih =>
    intro hgood U f hU hb hUA hf hfe hfr h0 d hd
    obtain ⟨hri, hgi⟩ := hgood i (Finset.mem_insert_self _ _)
    set ρ := r i
    set C := Metric.closedBall i ρ
    set V := Metric.ball i ρ
    have hVC : V ⊆ C := Metric.ball_subset_closedBall
    have hAc : Continuous A := A.continuous
    -- walls
    let O : Set E := {x | x ∈ Metric.sphere i ρ ∨ A x ∈ Metric.sphere i ρ ∨ A (A x) ∈ Metric.sphere i ρ}
    have hSC : Metric.sphere i ρ ⊆ C := Metric.sphere_subset_closedBall
    have hOcl : IsClosed O := (Metric.isClosed_sphere).union
      ((Metric.isClosed_sphere.preimage hAc).union (Metric.isClosed_sphere.preimage (hAc.comp hAc)))
    have hOcomp : IsCompact O := by
      have e1 : O = Metric.sphere i ρ ∪ (A '' (A '' Metric.sphere i ρ) ∪ A '' Metric.sphere i ρ) := by
        ext x
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨A (A x), ⟨A x, h, rfl⟩, hA x⟩)
          · exact Or.inr (Or.inr ⟨A (A x), h, hA x⟩)
        · rintro (h | ⟨_, ⟨y, h, rfl⟩, rfl⟩ | ⟨y, h, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl (by rw [hA]; exact h))
          · exact Or.inr (Or.inr (by rw [hA]; exact h))
      have hs := isCompact_sphere i ρ
      rw [e1]
      exact hs.union (((hs.image hAc).image hAc).union (hs.image hAc))
    have hOA : ∀ x, x ∈ O → A x ∈ O := by
      rintro x (h | h | h)
      · exact Or.inr (Or.inr (by rw [hA]; exact h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hdA : (A : E →L[ℝ] E).det = 1 := det_order3 (A : E →L[ℝ] E) hA
    have hOnull : μ O = 0 := by
      have hs : μ (Metric.sphere i ρ) = 0 := Measure.addHaar_sphere_of_ne_zero μ i hri.ne'
      have hp : ∀ T : Set E, μ T = 0 → μ (A ⁻¹' T) = 0 := by
        intro T hT
        have := Measure.addHaar_preimage_linearMap μ (f := ((A : E →L[ℝ] E) : E →ₗ[ℝ] E))
          (by change (A : E →L[ℝ] E).det ≠ 0; rw [hdA]; norm_num) T
        rw [hT, mul_zero] at this
        exact this
      exact measure_union_null hs (measure_union_null (hp _ hs) (hp _ (hp _ hs)))
    haveI : CompactSpace O := isCompact_iff_compactSpace.1 hOcomp
    -- action on O
    let a : O → O := fun x => ⟨A x, hOA x x.2⟩
    have ha : ∀ x, a (a (a x)) = x := fun x => Subtype.ext (hA x)
    have hal : Lip a := by
      refine ⟨_, LipschitzWith.subtype_mk (((A : E →L[ℝ] E).lipschitz).comp (LipschitzWith.subtype_val _)) _⟩
    let S := GAct.ofOrder3 a ha hal B hB hBn
    -- lower bounds
    let K := closure U \ ⋃ j ∈ insert i s, {x | x ∈ Metric.ball j (r j) ∨ A x ∈ Metric.ball j (r j) ∨
        A (A x) ∈ Metric.ball j (r j)}
    have hK : IsCompact K := by
      refine hb.isCompact_closure.diff (isOpen_biUnion fun j _ => ?_)
      exact Metric.isOpen_ball.union ((Metric.isOpen_ball.preimage hAc).union
        (Metric.isOpen_ball.preimage (hAc.comp hAc)))
    obtain ⟨m₁, hm₁, hl₁⟩ := exists_lower hK hf.continuousOn (fun x hx hx0 => by
      apply hx.2
      simp only [mem_iUnion]
      obtain ⟨j, hj, h⟩ := h0 x hx.1 hx0
      exact ⟨j, hj, h⟩)
    have hfc : IsCompact (frontier U) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
    obtain ⟨m₂, hm₂, hl₂⟩ := exists_lower hfc hf.continuousOn hfr
    let ε := min m₁ m₂ / 2
    have hε : 0 < ε := by positivity
    have hε₁ : ε < m₁ := by simp only [ε]; linarith [min_le_left m₁ m₂]
    have hε₂ : ε < m₂ := by simp only [ε]; linarith [min_le_right m₁ m₂]
    have hfreeO : ∀ x : O, a x ≠ x := by
      intro x hx
      have hx' : A x = x := congrArg Subtype.val hx
      have hxC : (x:E) ∈ C := by
        rcases x.2 with h | h | h
        · exact hSC h
        · rw [hx'] at h; exact hSC h
        · rw [hx', hx'] at h; exact hSC h
      exact (hgi x hxC).1 (by rw [hx']; exact hxC)
    obtain ⟨H', hH'c, hH'e, hH'n, hH'0, -⟩ := S.general_position
      (fun g hg => dense_of_null μ L.toLinearEquiv.finrank_eq.symm hOnull hg)
      (H := fun x : O => f x) (by fun_prop) (GAct.ofOrder3_equi.2 fun x => hfe x)
      (fun x _ => GAct.ofOrder3_free (hfreeO x)) hε
    have hH'e' : ∀ x, H' (a x) = B (H' x) := GAct.ofOrder3_equi.1 hH'e
    obtain ⟨δ₀, hδ₀c, hδ₀, hδ₀n⟩ := tietze_small hOcl (g := fun x : O => H' x - f x) (by fun_prop) hε hH'n
    let δ : E → W := fun x => (3⁻¹ : ℝ) • (δ₀ x + B (B (δ₀ (A x))) + B (δ₀ (A (A x))))
    have hδc : Continuous δ := by fun_prop
    have hδe : ∀ x, δ (A x) = B (δ x) := by
      intro x
      simp only [δ, map_smul, map_add, hA, hB]
      congr 1; abel
    have hδn : ∀ x, ‖δ x‖ ≤ ε := by
      intro x
      simp only [δ]
      rw [norm_smul]
      have h1 : ‖δ₀ x + B (B (δ₀ (A x))) + B (δ₀ (A (A x)))‖ ≤ 3 * ε := by
        refine (norm_add₃_le).trans ?_
        rw [hBn, hBn, hBn]
        linarith [hδ₀n x, hδ₀n (A x), hδ₀n (A (A x))]
      rw [Real.norm_of_nonneg (by norm_num)]
      linarith
    let f' : E → W := fun x => f x + δ x
    have hf'c : Continuous f' := hf.add hδc
    have hf'e : ∀ x, f' (A x) = B (f' x) := fun x => by simp only [f', hfe, hδe, map_add]
    have hf'O : ∀ x ∈ O, f' x ≠ 0 := by
      intro x hx
      have e0 : δ₀ x = H' ⟨x, hx⟩ - f x := hδ₀ ⟨x, hx⟩
      have e1 : δ₀ (A x) = B (δ₀ x) := by
        rw [e0, hδ₀ (a ⟨x, hx⟩), hH'e']
        simp only [a, hfe, map_sub]
      have e2 : δ₀ (A (A x)) = B (B (δ₀ x)) := by
        have h1 : δ₀ (A (A x)) = B (δ₀ (A x)) := by
          have h2 : δ₀ (A x) = H' (a ⟨x, hx⟩) - f (A x) := hδ₀ (a ⟨x, hx⟩)
          rw [h2, hδ₀ (a (a ⟨x, hx⟩)), hH'e']
          simp only [a, hfe, map_sub]
        rw [h1, e1]
      have e3 : δ x = δ₀ x := by
        simp only [δ, e1, e2, hB]
        module
      simp only [f', e3, e0, add_sub_cancel]
      exact hH'0 _
    have hf'K : ∀ x ∈ K, f' x ≠ 0 := by
      intro x hx h
      have h1 := hl₁ x hx
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
      linarith [hδn x]
    have hf'fr : ∀ x ∈ frontier U, f' x ≠ 0 := by
      intro x hx h
      have h1 := hl₂ x hx
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
      linarith [hδn x]
    have hL0 : ∀ w, L w = 0 ↔ w = 0 := fun w => L.map_eq_zero_iff
    have hd' : HasDeg μ (fun x => L (f' x)) U d := by
      have := HasDeg.homotopy μ (H := fun t x => L (f x + t • δ x)) (Ω := U)
        (by simp only [Function.uncurry_def]; fun_prop) hU hb ?_ (d := d) ?_
      · simpa only [one_smul] using this
      · intro t ht x hx h
        rw [hL0] at h
        have h1 := hl₂ x hx
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h1
        nlinarith [hδn x, ht.1, ht.2, norm_nonneg (δ x)]
      · simpa using hd
    have hLc : Continuous fun x => L (f' x) := by fun_prop
    -- pieces
    let V₀ := U ∩ V
    let V₁ := U ∩ A ⁻¹' V
    let V₂ := U ∩ A ⁻¹' (A ⁻¹' V)
    let U₃ := U \ (C ∪ (A ⁻¹' C ∪ A ⁻¹' (A ⁻¹' C)))
    have oV : IsOpen V := Metric.isOpen_ball
    have cC : IsClosed C := Metric.isClosed_closedBall
    have o0 : IsOpen V₀ := hU.inter oV
    have o1 : IsOpen V₁ := hU.inter (oV.preimage hAc)
    have o2 : IsOpen V₂ := hU.inter ((oV.preimage hAc).preimage hAc)
    have o3 : IsOpen U₃ := hU.sdiff (cC.union ((cC.preimage hAc).union ((cC.preimage hAc).preimage hAc)))
    have sphere_of : ∀ x, x ∈ C → x ∉ V → x ∈ Metric.sphere i ρ := by
      intro x hx hx'
      rw [mem_sphere_iff_norm]
      rw [mem_closedBall_iff_norm] at hx
      rw [mem_ball_iff_norm, not_lt] at hx'
      exact le_antisymm hx hx'
    have fr : ∀ x ∈ closure U, x ∉ U → f' x ≠ 0 := fun x hx hx' =>
      hf'fr x (by rw [frontier, hU.interior_eq]; exact ⟨hx, hx'⟩)
    have clV : closure V ⊆ C := closure_minimal hVC cC
    have q0 : ∀ x ∈ closure V₀, x ∉ V₀ → f' x ≠ 0 := by
      intro x hx hx'
      by_cases hxU : x ∈ U
      · refine hf'O x (Or.inl (sphere_of x (clV (closure_mono inter_subset_right hx)) fun h => hx' ⟨hxU, h⟩))
      · exact fr x (closure_mono inter_subset_left hx) hxU
    have q1 : ∀ x ∈ closure V₁, x ∉ V₁ → f' x ≠ 0 := by
      intro x hx hx'
      by_cases hxU : x ∈ U
      · have : x ∈ A ⁻¹' C := closure_minimal (preimage_mono hVC) (cC.preimage hAc) (closure_mono inter_subset_right hx)
        refine hf'O x (Or.inr (Or.inl (sphere_of _ this fun h => hx' ⟨hxU, h⟩)))
      · exact fr x (closure_mono inter_subset_left hx) hxU
    have q2 : ∀ x ∈ closure V₂, x ∉ V₂ → f' x ≠ 0 := by
      intro x hx hx'
      by_cases hxU : x ∈ U
      · have : x ∈ A ⁻¹' (A ⁻¹' C) := closure_minimal (preimage_mono (preimage_mono hVC))
          ((cC.preimage hAc).preimage hAc) (closure_mono inter_subset_right hx)
        refine hf'O x (Or.inr (Or.inr (sphere_of _ this fun h => hx' ⟨hxU, h⟩)))
      · exact fr x (closure_mono inter_subset_left hx) hxU
    have n3 : ∀ x ∈ closure U₃, x ∉ V ∧ A x ∉ V ∧ A (A x) ∉ V := by
      intro x hx
      have h1 : U₃ ⊆ (V ∪ (A ⁻¹' V ∪ A ⁻¹' (A ⁻¹' V)))ᶜ := by
        rintro y ⟨_, hy⟩ hy'
        rcases hy' with h | h | h
        · exact hy (Or.inl (hVC h))
        · exact hy (Or.inr (Or.inl (hVC h)))
        · exact hy (Or.inr (Or.inr (hVC h)))
      have h2 := closure_minimal h1 (oV.union ((oV.preimage hAc).union ((oV.preimage hAc).preimage hAc))).isClosed_compl hx
      exact ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr (Or.inl h)), fun h => h2 (Or.inr (Or.inr h))⟩
    have q3' : ∀ x ∈ closure U, x ∉ V₀ → x ∉ V₁ → x ∉ V₂ → x ∉ U₃ → f' x ≠ 0 := by
      intro x hx h0 h1 h2 h3
      by_cases hxU : x ∈ U
      · apply hf'O x
        by_contra hn
        apply h3
        refine ⟨hxU, ?_⟩
        rintro (h | h | h)
        · exact hn (Or.inl (sphere_of _ h fun h' => h0 ⟨hxU, h'⟩))
        · exact hn (Or.inr (Or.inl (sphere_of _ h fun h' => h1 ⟨hxU, h'⟩)))
        · exact hn (Or.inr (Or.inr (sphere_of _ h fun h' => h2 ⟨hxU, h'⟩)))
      · exact fr x hx hxU
    have frontier_of : ∀ {T : Set E}, IsOpen T → (∀ x ∈ closure T, x ∉ T → f' x ≠ 0) →
        ∀ x ∈ frontier T, L (f' x) ≠ 0 := by
      intro T hT h x hx h'
      rw [hL0] at h'
      rw [frontier, hT.interior_eq] at hx
      exact h x hx.1 hx.2 h'
    obtain ⟨d₀, hd₀⟩ := exists_deg μ hLc o0 (hb.subset inter_subset_left) (frontier_of o0 q0)
    obtain ⟨d₁, hd₁⟩ := exists_deg μ hLc o1 (hb.subset inter_subset_left) (frontier_of o1 q1)
    obtain ⟨d₂, hd₂⟩ := exists_deg μ hLc o2 (hb.subset inter_subset_left) (frontier_of o2 q2)
    have q3 : ∀ x ∈ closure U₃, x ∉ U₃ → f' x ≠ 0 := by
      intro x hx hx'
      obtain ⟨h1, h2, h3⟩ := n3 x hx
      exact q3' x (closure_mono diff_subset hx) (fun h => h1 h.2) (fun h => h2 h.2) (fun h => h3 h.2) hx'
    obtain ⟨d₃, hd₃⟩ := exists_deg μ hLc o3 (hb.subset diff_subset) (frontier_of o3 q3)
    have h3dvd : 3 ∣ d₃ := by
      refine ih (fun j hj => hgood j (Finset.mem_insert_of_mem hj)) U₃ f' o3 (hb.subset diff_subset) ?_ hf'c hf'e ?_ ?_ d₃ hd₃
      · intro x
        simp only [U₃, mem_diff, mem_union, mem_preimage, hUA, hA]
        tauto
      · intro x hx
        rw [frontier, o3.interior_eq] at hx
        exact q3 x hx.1 hx.2
      · intro x hx hx0
        obtain ⟨h1, h2, h3⟩ := n3 x hx
        by_contra hn
        refine hf'K x ⟨closure_mono diff_subset hx, ?_⟩ hx0
        simp only [mem_iUnion]
        rintro ⟨j, hj, h⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rcases h with h | h | h
          · exact h1 h
          · exact h2 h
          · exact h3 h
        · exact hn ⟨j, hj, h⟩
    -- conjugation
    let Be : W ≃L[ℝ] W := ContinuousLinearEquiv.equivOfInverse B (B.comp B) hB hB
    let B' : E ≃L[ℝ] E := (L.symm.trans Be).trans L
    have hB'v : ∀ x, B' (L x) = L (B x) := by
      intro x
      change L (B (L.symm (L x))) = L (B x)
      rw [L.symm_apply_apply]
    have hdB : (B' : E →L[ℝ] E).det = 1 := by
      apply det_order3
      intro x
      obtain ⟨w, rfl⟩ := L.surjective x
      simp only [ContinuousLinearEquiv.coe_coe, hB'v, hB]
    have hAB : ∀ x, L (f' (A x)) = B' (L (f' x)) := by intro x; rw [hB'v, hf'e]
    have e01 : d₀ = d₁ := by
      have h1 := HasDeg.conj μ o1 A B' hdA hdB (fun x _ => hAB x) hd₁
      have h2 : A '' V₁ = V₀ := by
        ext x
        constructor
        · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
          exact ⟨(hUA y).2 hy, hy'⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨A (A x), ⟨(hUA _).2 ((hUA _).2 hx), ?_⟩, hA x⟩
          show A (A (A x)) ∈ V
          rw [hA]; exact hx'
      rw [h2] at h1
      exact hd₀.unique μ hLc (hb.subset inter_subset_left) h1
    have e12 : d₁ = d₂ := by
      have h1 := HasDeg.conj μ o2 A B' hdA hdB (fun x _ => hAB x) hd₂
      have h2 : A '' V₂ = V₁ := by
        ext x
        constructor
        · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
          exact ⟨(hUA y).2 hy, hy'⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨A (A x), ⟨(hUA _).2 ((hUA _).2 hx), ?_⟩, hA x⟩
          show A (A (A (A x))) ∈ V
          rw [hA]; exact hx'
      rw [h2] at h1
      exact hd₁.unique μ hLc (hb.subset inter_subset_left) h1
    -- disjointness
    have j01 : Disjoint V₀ V₁ := disjoint_left.2 fun x h h' => (hgi x (hVC h.2)).1 (hVC h'.2)
    have j02 : Disjoint V₀ V₂ := disjoint_left.2 fun x h h' => (hgi x (hVC h.2)).2 (hVC h'.2)
    have j12 : Disjoint V₁ V₂ := disjoint_left.2 fun x h h' => (hgi (A x) (hVC h.2)).1 (hVC h'.2)
    have a01 : HasDeg μ (fun x => L (f' x)) (V₀ ∪ V₁) (d₀ + d₁) := by
      refine HasDeg.add μ hLc (hb.subset (union_subset inter_subset_left inter_subset_left)) o0 o1 (o0.union o1)
        subset_union_left subset_union_right j01 ?_ hd₀ hd₁
      intro x hx h1 h2 h
      rw [hL0] at h
      rw [closure_union] at hx
      rcases hx with hx | hx
      · exact q0 x hx h1 h
      · exact q1 x hx h2 h
    have a012 : HasDeg μ (fun x => L (f' x)) ((V₀ ∪ V₁) ∪ V₂) (d₀ + d₁ + d₂) := by
      refine HasDeg.add μ hLc (hb.subset (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left))
        (o0.union o1) o2 ((o0.union o1).union o2) subset_union_left subset_union_right (j02.union_left j12) ?_ a01 hd₂
      intro x hx h1 h2 h
      rw [hL0] at h
      rw [closure_union, closure_union] at hx
      rcases hx with (hx | hx) | hx
      · exact q0 x hx (fun h' => h1 (Or.inl h')) h
      · exact q1 x hx (fun h' => h1 (Or.inr h')) h
      · exact q2 x hx h2 h
    have atot : HasDeg μ (fun x => L (f' x)) U (d₀ + d₁ + d₂ + d₃) := by
      refine HasDeg.add μ hLc hb ((o0.union o1).union o2) o3 hU
        (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left) diff_subset ?_ ?_ a012 hd₃
      · refine disjoint_left.2 ?_
        rintro x ((h | h) | h) h'
        · exact h'.2 (Or.inl (hVC h.2))
        · exact h'.2 (Or.inr (Or.inl (hVC h.2)))
        · exact h'.2 (Or.inr (Or.inr (hVC h.2)))
      · intro x hx h1 h2 h
        rw [hL0] at h
        exact q3' x hx (fun h' => h1 (Or.inl (Or.inl h'))) (fun h' => h1 (Or.inl (Or.inr h'))) (fun h' => h1 (Or.inr h')) h2 h
    have := hd'.unique μ hLc hb atot
    omega

theorem mod3 (L : W ≃L[ℝ] E) (A : E ≃L[ℝ] E) (hA : ∀ x, A (A (A x)) = x) (B : W →L[ℝ] W)
    (hB : ∀ w, B (B (B w)) = w) (hBn : ∀ w, ‖B w‖ = ‖w‖) {U : Set E} {f : E → W} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hUA : ∀ x, A x ∈ U ↔ x ∈ U) (hf : Continuous f)
    (hfe : ∀ x ∈ closure U, f (A x) = B (f x)) (hfr : ∀ x ∈ frontier U, f x ≠ 0)
    (hfree : ∀ x ∈ closure U, f x = 0 → A x ≠ x) {d : ℤ} (hd : HasDeg μ (fun x => L (f x)) U d) : 3 ∣ d := by
  classical
  let f' : E → W := fun x => (3⁻¹ : ℝ) • (f x + B (B (f (A x))) + B (f (A (A x))))
  have hf'c : Continuous f' := by fun_prop
  have hclA : ∀ x ∈ closure U, A x ∈ closure U := by
    intro x hx
    have h1 : A '' U ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact (hUA y).2 hy
    exact closure_mono h1 (image_closure_subset_closure_image A.continuous ⟨x, hx, rfl⟩)
  have hf'f : ∀ x ∈ closure U, f' x = f x := by
    intro x hx
    simp only [f']
    rw [hfe _ (hclA x hx), hfe x hx, hB]
    module
  have hf'e : ∀ x, f' (A x) = B (f' x) := by
    intro x
    simp only [f', map_smul, map_add, hA, hB]
    congr 1; abel
  have hal : Lip A := ⟨_, (A : E →L[ℝ] E).lipschitz⟩
  let S := GAct.ofOrder3 (W := W) A hA hal B hB hBn
  have hr : ∀ x : E, ∃ r > 0, A x ≠ x → ∀ y ∈ Metric.closedBall x r, A y ∉ Metric.closedBall x r ∧
      A (A y) ∉ Metric.closedBall x r := by
    intro x
    by_cases hx : A x ≠ x
    · obtain ⟨r, hr, h⟩ := S.free_nbhd x (GAct.ofOrder3_free hx)
      refine ⟨r, hr, fun _ y hy => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · exact (h (Multiplicative.ofAdd 1) (by decide) y hy).not_ge h'
      · exact (h (Multiplicative.ofAdd 2) (by decide) y hy).not_ge h'
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr hgood using hr
  have hZ : IsCompact (closure U ∩ {x | f x = 0}) :=
    hb.isCompact_closure.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨s, hs, hcov⟩ := hZ.elim_nhds_subcover (fun x => Metric.ball x (r x)) (fun x _ => Metric.ball_mem_nhds x (hr x))
  refine mod3_aux μ L A hA B hB hBn r s (fun i hi => ⟨hr i, hgood i (hfree i (hs i hi).1 (hs i hi).2)⟩) U f' hU hb hUA
    hf'c hf'e ?_ ?_ d (hd.congr μ fun x hx => by rw [hf'f x hx])
  · intro x hx
    rw [hf'f x (frontier_subset_closure hx)]; exact hfr x hx
  · intro x hx hx0
    rw [hf'f x hx] at hx0
    have := hcov ⟨hx, hx0⟩
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, Or.inl h⟩

end Mod3
end OMAX

/-! ### M4a -/
open MeasureTheory Set Topology

namespace OMAX
section M4a

abbrev Fb := (Fin 9 → ℂ) × (Fin 4 → ℂ)
abbrev Sr (P : Type*) := (Fin 3 → P × (Fin 4 → ℂ)) × (Fin 3 → ℂ)
abbrev Tg := Fin 3 → Fb

/-- the cone over the six dimensional complex -/
def Cone : Set (Fin 4 → ℂ) := {μ | (μ 3) ^ 3 = ((‖μ 3‖ ^ 3 : ℝ) : ℂ)}

noncomputable def bw (w : ℂ) : Fb →L[ℝ] Fb :=
  ContinuousLinearMap.prodMap ((w • ContinuousLinearMap.id ℂ (Fin 9 → ℂ)).restrictScalars ℝ)
    (ContinuousLinearMap.id ℝ (Fin 4 → ℂ))

lemma bw_apply (w : ℂ) (x : Fb) : bw w x = (w • x.1, x.2) := rfl

structure SData (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (w : ℂ) where
  s : P → (Fin 4 → ℂ) → (Fin 9 → ℂ)
  m : P → (Fin 8 → ℂ)
  cont : ContinuousOn (Function.uncurry s) (univ ×ˢ Cone)
  equi : ∀ z, ∀ μ ∈ Cone, s z (w • μ) = w • s z μ
  zero : ∀ z, ∀ μ ∈ Cone, μ ≠ 0 → s z μ = 0 → z = 0 ∧ μ 0 = 0
  form : ∀ z (a : ℂ) (ρ : ℝ), 0 ≤ ρ → s z ![a, 0, 0, (ρ : ℂ)] = Fin.cons a (fun j => (ρ : ℂ) * m z j)
  reg : ∃ (J : P ≃L[ℝ] (Fin 8 → ℂ)) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ ∀ δ > 0, ∃ c : Fin 8 → ℂ, ‖c‖ < δ ∧
    ∃ Z : Finset P, Z.card = 4 ∧ (∀ z, m z = c ↔ z ∈ Z) ∧ ∀ z ∈ Z, ‖z‖ < 1 ∧ ∃ D : P →L[ℝ] (Fin 8 → ℂ),
      HasFDerivAt m D z ∧ ((J.symm : (Fin 8 → ℂ) →L[ℝ] P).comp D).det ≠ 0 ∧
        sg ((J.symm : (Fin 8 → ℂ) →L[ℝ] P).comp D).det = σ

structure TData (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (w : ℂ) where
  T : (Fin 4 → ℂ) → P × (Fin 4 → ℂ) → Fb
  c : (Fin 4 → ℂ) → Fb
  contT : Continuous (Function.uncurry T)
  contc : Continuous c
  add : ∀ μ x y, T μ (x + y) = T μ x + T μ y
  smul : ∀ μ (r : ℝ) x, T μ (r • x) = r • T μ x
  equiT : ∀ μ x, T (w • μ) x = bw w (T μ x)
  equic : ∀ μ, c (w • μ) = bw w (c μ)
  inj : ∀ μ, μ ≠ 0 → ∀ x (r : ℝ), T μ x + r • c μ = 0 → x = 0 ∧ r = 0

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℂ} (D : SData P w) (E : TData P w)

def vec4 (u : Fin 3 → ℂ) (ρ : ℝ) : Fin 4 → ℂ := ![u 0, u 1, u 2, (ρ : ℂ)]

lemma vec4_mem (u : Fin 3 → ℂ) {ρ : ℝ} (h : 0 ≤ ρ) : vec4 u ρ ∈ Cone := by
  show ((ρ : ℂ)) ^ 3 = ((‖(ρ : ℂ)‖ ^ 3 : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg h]; push_cast; rfl

lemma vec4_eq_zero {u : Fin 3 → ℂ} {ρ : ℝ} (h : vec4 u ρ = 0) : u = 0 ∧ ρ = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [vec4] at h0 h1 h2 h3
  refine ⟨?_, h3⟩
  ext i; fin_cases i <;> simp [h0, h1, h2]

lemma vec4_smul (w : ℂ) (u : Fin 3 → ℂ) : vec4 (w • u) 0 = w • vec4 u 0 := by
  ext i; fin_cases i <;> simp [vec4]

lemma vec4_cont {X : Type*} [TopologicalSpace X] {u : X → Fin 3 → ℂ} {ρ : X → ℝ} (hu : Continuous u)
    (hρ : Continuous ρ) : Continuous fun x => vec4 (u x) (ρ x) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_pi_iff.1 hu 0
  · exact continuous_pi_iff.1 hu 1
  · exact continuous_pi_iff.1 hu 2
  · exact Complex.continuous_ofReal.comp hρ

/-- stabilized map -/
def SData.hs (x : P × (Fin 4 → ℂ)) (μ : Fin 4 → ℂ) : Fb := (D.s x.1 μ, x.2)

lemma SData.hs_cont {X : Type*} [TopologicalSpace X] {x : X → P × (Fin 4 → ℂ)} {μ : X → Fin 4 → ℂ}
    (hx : Continuous x) (hμ : Continuous μ) (hm : ∀ a, μ a ∈ Cone) : Continuous fun a => D.hs (x a) (μ a) := by
  refine Continuous.prodMk ?_ (continuous_snd.comp hx)
  exact D.cont.comp_continuous ((continuous_fst.comp hx).prodMk hμ) fun a => ⟨mem_univ _, hm a⟩

lemma SData.hs_zero {x : P × (Fin 4 → ℂ)} {μ : Fin 4 → ℂ} (hμ : μ ∈ Cone) (h0 : μ ≠ 0) (h : D.hs x μ = 0) :
    x = 0 ∧ μ 0 = 0 := by
  have h1 : D.s x.1 μ = 0 := congrArg Prod.fst h
  have h2 : x.2 = 0 := congrArg Prod.snd h
  obtain ⟨h3, h4⟩ := D.zero _ _ hμ h0 h1
  exact ⟨Prod.ext h3 h2, h4⟩

lemma SData.hs_equi (x : P × (Fin 4 → ℂ)) {μ : Fin 4 → ℂ} (hμ : μ ∈ Cone) :
    D.hs x (w • μ) = bw w (D.hs x μ) := by
  rw [bw_apply]; exact Prod.ext (D.equi _ _ hμ) rfl

/-- path of matrices from 1 to the cyclic shift by i -/
def gt (t : ℝ) (i : Fin 3) (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun k => (1 - t : ℂ) * u k + (t : ℂ) * u (k + i)

lemma gt_smul (t : ℝ) (i : Fin 3) (w : ℂ) (u : Fin 3 → ℂ) : gt t i (w • u) = w • gt t i u := by
  ext k; simp [gt]; ring

lemma gt_eq_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {i : Fin 3} {u : Fin 3 → ℂ} (h : gt t i u = 0) : u = 0 := by
  have hk : ∀ k, (1 - t : ℂ) * u k + (t : ℂ) * u (k + i) = 0 := fun k => congrFun h k
  have key : ∀ k, (((1 - t) ^ 3 + t ^ 3 : ℝ) : ℂ) * u k = 0 := by
    intro k
    have a := hk k
    have b := hk (k + i)
    have c := hk (k + i + i)
    have e : ∀ k i : Fin 3, k + i + i + i = k := by decide
    replace e := e k i
    rw [e] at c
    push_cast
    linear_combination (1 - t : ℂ) ^ 2 * a - (1 - t : ℂ) * t * b + (t:ℂ) ^ 2 * c
  have hp : (0:ℝ) < (1 - t) ^ 3 + t ^ 3 := by nlinarith [sq_nonneg (t - 1/2)]
  ext k
  rcases mul_eq_zero.1 (key k) with h | h
  · exact absurd (Complex.ofReal_eq_zero.1 h) hp.ne'
  · simpa using h

noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)
lemma clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_one {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by simp [clamp, min_eq_left h]
lemma clamp_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma clamp_cont : Continuous clamp := by unfold clamp; fun_prop

noncomputable def rh (u : Fin 3 → ℂ) : ℝ := max 0 (1 - ‖u‖)
lemma rh_nonneg (u : Fin 3 → ℂ) : 0 ≤ rh u := le_max_left _ _
lemma rh_cont : Continuous rh := by unfold rh; fun_prop

lemma hat_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : Fin 3) (u : Fin 3 → ℂ) : vec4 (gt t i u) (rh u) ≠ 0 := by
  intro h
  obtain ⟨h2, h3⟩ := vec4_eq_zero h
  have := gt_eq_zero h0 h1 h2
  subst this
  simp [rh] at h3

noncomputable def SData.Fam (t : ℝ) (x : Sr P) : Tg := fun i => D.hs (x.1 i) (vec4 (gt t i x.2) (rh x.2))

lemma gt_zero (i : Fin 3) (u : Fin 3 → ℂ) : gt 0 i u = u := by ext k; simp [gt]
lemma gt_one (i : Fin 3) (u : Fin 3 → ℂ) : gt 1 i u = fun k => u (k + i) := by ext k; simp [gt]

noncomputable def hat (u : Fin 3 → ℂ) : Fin 4 → ℂ := vec4 u (rh u)
lemma hat_ne' (u : Fin 3 → ℂ) : hat u ≠ 0 := by
  have := hat_ne 0 le_rfl zero_le_one 0 u
  rwa [gt_zero] at this
lemma hat_mem (u : Fin 3 → ℂ) : hat u ∈ Cone := vec4_mem _ (rh_nonneg _)
lemma hat_cont : Continuous hat := vec4_cont continuous_id rh_cont

noncomputable def avg (Z : Fin 3 → P × (Fin 4 → ℂ)) : P × (Fin 4 → ℂ) := (3⁻¹ : ℝ) • ∑ i, Z i

noncomputable def Fz (x : Sr P) : Tg := fun i => D.hs (avg x.1) (hat x.2) + E.T (hat x.2) (x.1 i - avg x.1)

def kap (i : Fin 3) : ℝ := ![1, -1, 0] i

noncomputable def corr (x : Sr P) : Tg := fun i => kap i • E.c (hat x.2)

noncomputable def Gab (a b τ : ℝ) (x : Sr P) : Tg :=
  (1 - τ) • ((1 - b) • D.Fam a x + b • Fz D E x) + τ • (Fz D E x + corr E x)

lemma TData.T_zero (μ : Fin 4 → ℂ) : E.T μ 0 = 0 := by
  have := E.smul μ 0 0
  simpa using this

lemma sum_sub_avg (Z : Fin 3 → P × (Fin 4 → ℂ)) : (Z 0 - avg Z) + (Z 1 - avg Z) + (Z 2 - avg Z) = 0 := by
  simp only [avg, Fin.sum_univ_three]; module

lemma Fz_zero {x : Sr P} {τ : ℝ} (h : Fz D E x + τ • corr E x = 0) : x.1 = 0 ∧ τ = 0 := by
  have h' : ∀ i, D.hs (avg x.1) (hat x.2) + E.T (hat x.2) (x.1 i - avg x.1) + (τ * kap i) • E.c (hat x.2) = 0 := by
    intro i
    have := congrFun h i
    simpa [Fz, corr, smul_smul] using this
  have hsum : (3:ℝ) • D.hs (avg x.1) (hat x.2) = 0 := by
    have h1 : E.T (hat x.2) ((x.1 0 - avg x.1) + (x.1 1 - avg x.1) + (x.1 2 - avg x.1)) = 0 := by
      rw [sum_sub_avg, E.T_zero]
    rw [E.add, E.add] at h1
    have k0 : kap 0 = 1 := rfl
    have k1 : kap 1 = -1 := rfl
    have k2 : kap 2 = 0 := rfl
    have e0 := h' 0
    have e1 := h' 1
    have e2 := h' 2
    rw [k0] at e0; rw [k1] at e1; rw [k2] at e2
    have := congrArg₂ (· + ·) (congrArg₂ (· + ·) e0 e1) e2
    simp only [add_zero] at this
    rw [← this]
    rw [show (3:ℝ) • D.hs (avg x.1) (hat x.2) = (3:ℝ) • D.hs (avg x.1) (hat x.2) +
      (E.T (hat x.2) (x.1 0 - avg x.1) + E.T (hat x.2) (x.1 1 - avg x.1) + E.T (hat x.2) (x.1 2 - avg x.1)) by
        rw [h1, add_zero]]
    module
  have hs0 : D.hs (avg x.1) (hat x.2) = 0 := by
    rcases smul_eq_zero.1 hsum with h | h
    · norm_num at h
    · exact h
  obtain ⟨hav, -⟩ := D.hs_zero (hat_mem _) (hat_ne' _) hs0
  have hall : ∀ i, x.1 i = 0 ∧ τ * kap i = 0 := by
    intro i
    have := h' i
    rw [hs0, zero_add, hav, sub_zero] at this
    exact E.inj _ (hat_ne' _) _ _ this
  refine ⟨funext fun i => (hall i).1, ?_⟩
  have := (hall 0).2
  simpa [kap] using this

lemma Fam_zero {x : Sr P} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : D.Fam t x = 0) :
    x.1 = 0 ∧ ∀ i, gt t i x.2 0 = 0 := by
  have : ∀ i, x.1 i = 0 ∧ gt t i x.2 0 = 0 := fun i =>
    D.hs_zero (vec4_mem _ (rh_nonneg _)) (hat_ne t h0 h1 i x.2) (congrFun h i)
  exact ⟨funext fun i => (this i).1, fun i => (this i).2⟩

lemma Fam_one_zero {x : Sr P} (h : D.Fam 1 x = 0) : x = 0 := by
  obtain ⟨h1, h2⟩ := Fam_zero D zero_le_one le_rfl h
  refine Prod.ext h1 (funext fun i => ?_)
  have := h2 i
  rw [gt_one] at this
  simpa using this

lemma diag_val {x : Sr P} (z : P × (Fin 4 → ℂ)) (hx : ∀ i, x.1 i = z) (b : ℝ) :
    Gab D E 0 b 0 x = fun _ => D.hs z (hat x.2) := by
  have ha : avg x.1 = z := by
    simp only [avg, Fin.sum_univ_three, hx]; module
  ext1 i
  simp only [Gab, SData.Fam, Fz, Pi.add_apply, Pi.smul_apply, hx, ha, sub_self, E.T_zero, gt_zero, hat]
  module

/-! continuity -/
lemma Fam_cont {X : Type*} [TopologicalSpace X] {t : X → ℝ} {x : X → Sr P} (ht : Continuous t)
    (hx : Continuous x) : Continuous fun a => D.Fam (t a) (x a) := by
  refine continuous_pi fun i => ?_
  refine D.hs_cont (by fun_prop) (vec4_cont ?_ (rh_cont.comp (by fun_prop))) (fun a => vec4_mem _ (rh_nonneg _))
  unfold gt; fun_prop

lemma avg_cont : Continuous (avg (P := P)) := by unfold avg; fun_prop

lemma Fz_cont : Continuous (Fz D E) := by
  refine continuous_pi fun i => ?_
  refine Continuous.add ?_ ?_
  · exact D.hs_cont (avg_cont.comp continuous_fst) (hat_cont.comp continuous_snd) fun a => hat_mem _
  · exact E.contT.comp ((hat_cont.comp continuous_snd).prodMk
      (((continuous_apply i).comp continuous_fst).sub (avg_cont.comp continuous_fst)))

lemma corr_cont : Continuous (corr (P := P) E) := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun x : Sr P => E.c (hat x.2) := E.contc.comp (hat_cont.comp continuous_snd)
  exact h.const_smul (kap i)

lemma Gab_cont {X : Type*} [TopologicalSpace X] {a b τ : X → ℝ} {x : X → Sr P} (ha : Continuous a)
    (hb : Continuous b) (hτ : Continuous τ) (hx : Continuous x) :
    Continuous fun y => Gab D E (a y) (b y) (τ y) (x y) := by
  have h1 := Fam_cont D ha hx
  have h2 := (Fz_cont D E).comp hx
  have h3 := (corr_cont (P := P) E).comp hx
  unfold Gab
  simp only [Function.comp_def] at h2 h3
  fun_prop

/-! symmetries -/
def shift (x : Sr P) : Sr P := (fun i => x.1 (i + 1), x.2)
def rot (w : ℂ) (x : Sr P) : Sr P := (x.1, w • x.2)

lemma avg_shift (Z : Fin 3 → P × (Fin 4 → ℂ)) : avg (fun i => Z (i + 1)) = avg Z := by
  simp only [avg, Fin.sum_univ_three]
  have h1 : (0 : Fin 3) + 1 = 1 := rfl
  have h2 : (1 : Fin 3) + 1 = 2 := rfl
  have h3 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h1, h2, h3]; congr 1; abel

lemma Gab_shift (b : ℝ) (x : Sr P) : Gab D E 0 b 0 (shift x) = fun i => Gab D E 0 b 0 x (i + 1) := by
  ext1 i
  simp only [Gab, SData.Fam, Fz, Pi.add_apply, Pi.smul_apply, shift, avg_shift, gt_zero, zero_smul, add_zero, Pi.zero_apply]

lemma rh_big {u : Fin 3 → ℂ} (h : 1 ≤ ‖u‖) : rh u = 0 := max_eq_left (by linarith)

lemma norm_w {w : ℂ} (hw : w ^ 3 = 1) : ‖w‖ = 1 := by
  have h1 : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).1 h1

lemma Gab_rot (hw : w ^ 3 = 1) (a b τ : ℝ) {x : Sr P} (hx : 1 ≤ ‖x.2‖) :
    Gab D E a b τ (rot w x) = fun i => bw w (Gab D E a b τ x i) := by
  have hx' : 1 ≤ ‖w • x.2‖ := by rw [norm_smul, norm_w hw, one_mul]; exact hx
  have hhat : hat (w • x.2) = w • hat x.2 := by
    unfold hat; rw [rh_big hx, rh_big hx', vec4_smul]
  ext1 i
  have e1 : D.Fam a (rot w x) i = bw w (D.Fam a x i) := by
    simp only [SData.Fam, rot, rh_big hx, rh_big hx', gt_smul, vec4_smul]
    exact D.hs_equi _ (vec4_mem _ le_rfl)
  have e2 : Fz D E (rot w x) i = bw w (Fz D E x i) := by
    simp only [Fz, rot, hhat, map_add]
    rw [D.hs_equi _ (hat_mem _), E.equiT]
  have e3 : corr E (rot w x) i = bw w (corr E x i) := by
    simp only [corr, rot, hhat, E.equic, map_smul]
  simp only [Gab, Pi.add_apply, Pi.smul_apply, e1, e2, e3, map_add, map_smul]

end M4a
end OMAX

/-! ### M4b -/
open MeasureTheory Set Topology

namespace OMAX
section Prep

lemma sg_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sg (a * b) = sg a * sg b := by
  have h1 := sg_mul_abs ha
  have h2 := sg_mul_abs hb
  have h3 := sg_mul_abs (mul_ne_zero ha hb)
  have : (sg (a * b) : ℝ) = sg a * sg b := by
    apply mul_right_cancel₀ (abs_ne_zero.2 (mul_ne_zero ha hb))
    rw [h3, abs_mul]
    calc a * b = (sg a * |a|) * (sg b * |b|) := by rw [h1, h2]
      _ = _ := by ring
  exact_mod_cast this

lemma norm_shift {V : Type*} [NormedAddCommGroup V] (y : Fin 3 → V) : ‖fun i => y (i + 1)‖ = ‖y‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; exact norm_le_pi_norm y (i + 1)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have := norm_le_pi_norm (fun i => y (i + 1)) (i - 1)
    simpa using this

lemma shift3 (i : Fin 3) : i + 1 + 1 + 1 = i := by revert i; decide

/-- product of commuting actions -/
def GAct.prod {X W Γ₁ Γ₂ : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [Group Γ₁] [Group Γ₂]
    (S₁ : GAct X W Γ₁) (S₂ : GAct X W Γ₂) (ha : ∀ g h x, S₁.act g (S₂.act h x) = S₂.act h (S₁.act g x))
    (hr : ∀ g h x, S₁.rho g (S₂.rho h x) = S₂.rho h (S₁.rho g x)) : GAct X W (Γ₁ × Γ₂) where
  act g x := S₁.act g.1 (S₂.act g.2 x)
  one_act x := by simp [S₁.one_act, S₂.one_act]
  mul_act g h x := by simp only [Prod.fst_mul, Prod.snd_mul, S₁.mul_act, S₂.mul_act, ha]
  lip_act g := (S₁.lip_act g.1).comp (S₂.lip_act g.2)
  rho g := (S₁.rho g.1).comp (S₂.rho g.2)
  one_rho x := by simp [S₁.one_rho, S₂.one_rho]
  mul_rho g h x := by simp only [Prod.fst_mul, Prod.snd_mul, S₁.mul_rho, S₂.mul_rho, hr, ContinuousLinearMap.comp_apply]
  norm_rho g x := by simp only [ContinuousLinearMap.comp_apply, S₁.norm_rho, S₂.norm_rho]

/-- restriction to an invariant subset -/
def GAct.restrict {X W Γ : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [Group Γ]
    (S : GAct X W Γ) (Y : Set X) (hY : ∀ g, ∀ x ∈ Y, S.act g x ∈ Y) : GAct Y W Γ where
  act g x := ⟨S.act g x, hY g x x.2⟩
  one_act x := Subtype.ext (S.one_act x)
  mul_act g h x := Subtype.ext (S.mul_act g h x)
  lip_act g := by
    obtain ⟨K, hK⟩ := S.lip_act g
    exact ⟨_, LipschitzWith.subtype_mk (hK.comp (LipschitzWith.subtype_val _)) _⟩
  rho := S.rho
  one_rho := S.one_rho
  mul_rho := S.mul_rho
  norm_rho := S.norm_rho

lemma ofOrder3_mem {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : X → X} {ha : ∀ x, a (a (a x)) = x} {hl : Lip a} {B : W →L[ℝ] W} {hB : ∀ w, B (B (B w)) = w}
    {hn : ∀ w, ‖B w‖ = ‖w‖} {Y : Set X} (h : ∀ x ∈ Y, a x ∈ Y) (g : C3) :
    ∀ x ∈ Y, (GAct.ofOrder3 a ha hl B hB hn).act g x ∈ Y := by
  intro x hx
  rcases c3_cases g with rfl | rfl | rfl
  · exact hx
  · exact h x hx
  · exact h _ (h x hx)

lemma ofOrder3_equiOn {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : X → X} {ha : ∀ x, a (a (a x)) = x} {hl : Lip a} {B : W →L[ℝ] W} {hB : ∀ w, B (B (B w)) = w}
    {hn : ∀ w, ‖B w‖ = ‖w‖} {Y : Set X} (h : ∀ x ∈ Y, a x ∈ Y) {H : X → W} (hH : ∀ x ∈ Y, H (a x) = B (H x)) (g : C3) :
    ∀ x ∈ Y, H ((GAct.ofOrder3 a ha hl B hB hn).act g x) = (GAct.ofOrder3 a ha hl B hB hn).rho g (H x) := by
  intro x hx
  rcases c3_cases g with rfl | rfl | rfl
  · rfl
  · exact hH x hx
  · exact (hH _ (h x hx)).trans (congrArg B (hH x hx))

def ord3E {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E →L[ℝ] E) (h : ∀ x, a (a (a x)) = x) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse a (a.comp a) h h

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def shiftL : Sr P →L[ℝ] Sr P :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + 1)) (ContinuousLinearMap.id ℝ _)

noncomputable def rotL (w : ℂ) : Sr P →L[ℝ] Sr P :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _) ((w • ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).restrictScalars ℝ)

noncomputable def shiftT : Tg →L[ℝ] Tg := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + 1)
noncomputable def rotT (w : ℂ) : Tg →L[ℝ] Tg := ContinuousLinearMap.pi fun i => (bw w).comp (ContinuousLinearMap.proj i)

variable {P}
lemma shiftL_apply (x : Sr P) : shiftL P x = shift x := rfl
lemma rotL_apply (w : ℂ) (x : Sr P) : rotL P w x = rot w x := rfl
lemma shiftT_apply (y : Tg) : shiftT y = fun i => y (i + 1) := rfl
lemma rotT_apply (w : ℂ) (y : Tg) : rotT w y = fun i => bw w (y i) := rfl

lemma shiftL3 (x : Sr P) : shiftL P (shiftL P (shiftL P x)) = x := by
  simp only [shiftL_apply, shift, shift3]
lemma shiftT3 (x : Tg) : shiftT (shiftT (shiftT x)) = x := by
  simp only [shiftT_apply, shift3]
lemma smul3 {w : ℂ} (hw : w ^ 3 = 1) {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) : w • w • w • v = v := by
  rw [smul_smul, smul_smul, ← pow_two, ← pow_succ, hw, one_smul]
lemma rotL3 {w : ℂ} (hw : w ^ 3 = 1) (x : Sr P) : rotL P w (rotL P w (rotL P w x)) = x := by
  simp only [rotL_apply, rot, smul3 hw]
lemma rotT3 {w : ℂ} (hw : w ^ 3 = 1) (x : Tg) : rotT w (rotT w (rotT w x)) = x := by
  simp only [rotT_apply, bw_apply, smul3 hw]
lemma bw_norm {w : ℂ} (hw : w ^ 3 = 1) (x : Fb) : ‖bw w x‖ = ‖x‖ := by
  rw [bw_apply, Prod.norm_def, Prod.norm_def, norm_smul, norm_w hw, one_mul]
lemma rotT_norm {w : ℂ} (hw : w ^ 3 = 1) (y : Tg) : ‖rotT w y‖ = ‖y‖ := by
  rw [rotT_apply]
  simp only [Pi.norm_def, nnnorm]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Subtype.ext (bw_norm hw (y i))
lemma shiftT_norm (y : Tg) : ‖shiftT y‖ = ‖y‖ := norm_shift y

/-- the full symmetry group -/
noncomputable def bigS {w : ℂ} (hw : w ^ 3 = 1) : GAct (Sr P) Tg (C3 × C3) :=
  GAct.prod (GAct.ofOrder3 (shiftL P) shiftL3 ⟨_, (shiftL P).lipschitz⟩ shiftT shiftT3 shiftT_norm)
    (GAct.ofOrder3 (rotL P w) (rotL3 hw) ⟨_, (rotL P w).lipschitz⟩ (rotT w) (rotT3 hw) (rotT_norm hw))
    (by
      intro g h x
      rcases c3_cases g with rfl | rfl | rfl <;> rcases c3_cases h with rfl | rfl | rfl <;> rfl)
    (by
      intro g h x
      rcases c3_cases g with rfl | rfl | rfl <;> rcases c3_cases h with rfl | rfl | rfl <;> rfl)

variable [FiniteDimensional ℝ P]

/-- linear identification of target and source -/
noncomputable def Lq (J : P ≃L[ℝ] (Fin 8 → ℂ)) : Tg ≃ₗ[ℝ] Sr P where
  toFun y := (fun i => (J.symm (Fin.tail (y i).1), (y i).2), fun i => (y i).1 0)
  invFun x := fun i => (Fin.cons (x.2 i) (J (x.1 i).1), (x.1 i).2)
  map_add' y y' := by
    refine Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl
    exact J.symm.map_add (Fin.tail (y i).1) (Fin.tail (y' i).1)
  map_smul' r y := by
    refine Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl
    exact J.symm.map_smul r (Fin.tail (y i).1)
  left_inv y := by
    refine funext fun i => Prod.ext ?_ rfl
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact Fin.cons_self_tail _
  right_inv x := by
    refine Prod.ext (funext fun i => Prod.ext ?_ rfl) ?_
    · simp only [Fin.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
    · funext i; simp

variable {w : ℂ} (D : SData P w)

omit [FiniteDimensional ℝ P] in
lemma SData.m_eq (z : P) : ∀ j, D.m z j = D.s z ![0, 0, 0, 1] (Fin.succ j) := by
  intro j
  have := D.form z 0 1 zero_le_one
  rw [Complex.ofReal_one] at this
  rw [this]; simp

omit [FiniteDimensional ℝ P] in
lemma cone_const : (![0, 0, 0, 1] : Fin 4 → ℂ) ∈ Cone := by
  show (1:ℂ) ^ 3 = ((‖(1:ℂ)‖ ^ 3 : ℝ) : ℂ)
  simp

omit [FiniteDimensional ℝ P] in
lemma SData.m_cont : Continuous D.m := by
  refine continuous_pi fun j => ?_
  simp_rw [D.m_eq]
  refine (continuous_apply (Fin.succ j)).comp ?_
  exact D.cont.comp_continuous (f := fun z : P => (z, (![0, 0, 0, 1] : Fin 4 → ℂ))) (by fun_prop)
    fun z => ⟨mem_univ _, cone_const⟩

omit [FiniteDimensional ℝ P] in
lemma SData.m_zero {z : P} (h : D.m z = 0) : z = 0 := by
  refine (D.zero z ![0, 0, 0, 1] cone_const ?_ ?_).1
  · intro h; have := congrFun h 3; simp at this
  · have := D.form z 0 1 zero_le_one
    rw [Complex.ofReal_one] at this
    rw [this, h]
    ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- product model of the isolated zero -/
def SData.f0 (x : Sr P) : Tg := fun i => (Fin.cons (x.2 i) (D.m (x.1 i).1), (x.1 i).2)

lemma f0_deg [MeasurableSpace (Sr P)] [BorelSpace (Sr P)] (μ : Measure (Sr P)) [μ.IsAddHaarMeasure] :
    ∃ (L : Tg ≃L[ℝ] Sr P) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      HasDeg μ (fun x => L (D.f0 x)) (Metric.ball 0 1 ×ˢ Metric.ball 0 1) (64 * σ ^ 3) := by
  classical
  obtain ⟨J, σ, hσ, hreg⟩ := D.reg
  let L : Tg ≃L[ℝ] Sr P := (Lq J).toContinuousLinearEquiv
  have hL : ∀ y, L y = (fun i => (J.symm (Fin.tail (y i).1), (y i).2), fun i => (y i).1 0) := fun _ => rfl
  refine ⟨L, σ, hσ, ?_⟩
  set U : Set (Sr P) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hb : Bornology.IsBounded U := Metric.isBounded_ball.prod Metric.isBounded_ball
  have hmc := D.m_cont
  have hf0c : Continuous D.f0 := by
    refine continuous_pi fun i => Continuous.prodMk ?_ (by fun_prop)
    refine continuous_pi fun j => Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp (hmc.comp (by fun_prop))
  have hf00 : ∀ x, D.f0 x = 0 → x = 0 := by
    intro x h
    have h1 : ∀ i, (Fin.cons (x.2 i) (D.m (x.1 i).1) : Fin 9 → ℂ) = 0 ∧ (x.1 i).2 = 0 := fun i =>
      ⟨congrArg Prod.fst (congrFun h i), congrArg Prod.snd (congrFun h i)⟩
    refine Prod.ext (funext fun i => Prod.ext (D.m_zero ?_) (h1 i).2) (funext fun i => ?_)
    · funext j; exact congrFun (h1 i).1 (Fin.succ j)
    · exact congrFun (h1 i).1 0
  have h0U : (0 : Sr P) ∈ U := ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩
  have hfrc : IsCompact (frontier U) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨ε, hε, hlow⟩ := exists_lower hfrc hf0c.continuousOn (fun x hx h => by
    rw [hf00 x h, frontier, hU.interior_eq] at hx
    exact hx.2 h0U)
  obtain ⟨c, hc, Z, hZc, hZ, hZD⟩ := hreg ε hε
  let C : Tg := fun _ => (Fin.cons 0 c, 0)
  have hCn : ‖C‖ < ε := by
    rw [pi_norm_lt_iff hε]
    intro i
    rw [Prod.norm_def]
    refine max_lt ?_ (by show ‖(0 : Fin 4 → ℂ)‖ < ε; simpa using hε)
    rw [pi_norm_lt_iff hε]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · show ‖(0:ℂ)‖ < ε; simpa using hε
    · show ‖c j‖ < ε; exact (norm_le_pi_norm c j).trans_lt hc
  have hzero : ∀ x, L (D.f0 x - C) = 0 ↔ (∀ i, (x.1 i).1 ∈ Z ∧ (x.1 i).2 = 0) ∧ x.2 = 0 := by
    intro x
    rw [L.map_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h
      have h1 : ∀ i, (Fin.cons (x.2 i) (D.m (x.1 i).1) : Fin 9 → ℂ) = Fin.cons 0 c ∧ (x.1 i).2 = 0 := fun i =>
        ⟨congrArg Prod.fst (congrFun h i), congrArg Prod.snd (congrFun h i)⟩
      refine ⟨fun i => ⟨(hZ _).1 (funext fun j => ?_), (h1 i).2⟩, funext fun i => ?_⟩
      · exact congrFun (h1 i).1 (Fin.succ j)
      · exact congrFun (h1 i).1 0
    · rintro ⟨h1, h2⟩
      refine funext fun i => Prod.ext ?_ (h1 i).2
      simp only [SData.f0, C, h2, (hZ _).2 (h1 i).1]; rfl
  let em : (Fin 3 → P) → Sr P := fun z => (fun i => (z i, 0), 0)
  have hem : Function.Injective em := by
    intro z z' h
    funext i
    exact congrArg Prod.fst (congrFun (congrArg Prod.fst h) i)
  let ZZ : Finset (Sr P) := (Fintype.piFinset fun _ : Fin 3 => Z).image em
  have hZZ : ∀ x, x ∈ ZZ ↔ L (D.f0 x - C) = 0 := by
    intro x
    rw [hzero]
    simp only [ZZ, Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨fun i => ⟨hz i, rfl⟩, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (x.1 i).1, fun i => (h1 i).1, Prod.ext (funext fun i => Prod.ext rfl (h1 i).2.symm) h2.symm⟩
  have hcard : ZZ.card = 64 := by
    rw [Finset.card_image_of_injective _ hem, Fintype.card_piFinset_const, hZc]; rfl
  have hc1 : Continuous fun x => L (D.f0 x - C) := by fun_prop
  have hnf : ∀ x ∈ frontier U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → D.f0 x - t • C ≠ 0 := by
    intro x hx t h0 h1 h
    have h2 := hlow x hx
    rw [sub_eq_zero.1 h, norm_smul, Real.norm_of_nonneg h0] at h2
    nlinarith [norm_nonneg C]
  have hd := hasDeg_of_zeros μ hc1 (fun _ => σ ^ 3) ZZ U hU hb ?_ ?_
  · rw [Finset.sum_const, hcard] at hd
    have := HasDeg.homotopy μ (H := fun t x => L (D.f0 x - (1 - t) • C)) (Ω := U)
      (by simp only [Function.uncurry_def]; fun_prop) hU hb ?_ (d := 64 • σ ^ 3) (by simpa using hd)
    · simpa using this
    · intro t ht x hx h
      rw [L.map_eq_zero_iff] at h
      exact hnf x hx (1 - t) (by linarith [ht.2]) (by linarith [ht.1]) h
  · intro x hx
    have hx0 := (hZZ x).1 hx
    obtain ⟨h1, h2⟩ := (hzero x).1 hx0
    refine ⟨?_, hx0, ?_⟩
    · have hnx : ∀ i, ‖x.1 i‖ < 1 := by
        intro i
        rw [Prod.norm_def, (h1 i).2, norm_zero]
        exact max_lt (hZD _ (h1 i).1).1 one_pos
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]; exact hnx
      · rw [h2]; exact Metric.mem_ball_self one_pos
    · choose! A hA using fun z hz => (hZD z hz).2
      let Js : (Fin 8 → ℂ) →L[ℝ] P := J.symm
      let B : Sr P →L[ℝ] Sr P := ContinuousLinearMap.prodMap
        (ContinuousLinearMap.piMap fun i : Fin 3 => ContinuousLinearMap.prodMap (Js.comp (A (x.1 i).1)) (ContinuousLinearMap.id ℝ (Fin 4 → ℂ)))
        (ContinuousLinearMap.id ℝ (Fin 3 → ℂ))
      have hfeq : (fun x : Sr P => L (D.f0 x - C)) = fun x => ((fun i => (J.symm (D.m (x.1 i).1 - c), (x.1 i).2 - 0), fun i => x.2 i - 0) : Sr P) := rfl
      have hdet : B.det = ∏ i, (Js.comp (A (x.1 i).1)).det := by
        show LinearMap.det (B : Sr P →ₗ[ℝ] Sr P) = _
        have e1 : (B : Sr P →ₗ[ℝ] Sr P) = LinearMap.prodMap
          (LinearMap.piMap fun i : Fin 3 => LinearMap.prodMap (Js.comp (A (x.1 i).1) : P →ₗ[ℝ] P) (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℝ] _))
          (LinearMap.id : (Fin 3 → ℂ) →ₗ[ℝ] _) := rfl
        rw [e1, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
        have e2 := LinearMap.det_pi (R := ℝ) (fun i : Fin 3 => LinearMap.prodMap (Js.comp (A (x.1 i).1) : P →ₗ[ℝ] P) (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℝ] _))
        refine Eq.trans ?_ (e2.trans ?_)
        · rfl
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
      have hne := fun i => (hA _ (h1 i).1).2.1
      have hsg := fun i => (hA _ (h1 i).1).2.2
      refine ⟨B, ?_, ?_, ?_⟩
      · rw [hfeq]
        refine HasFDerivAt.prodMk ?_ ?_
        · rw [hasFDerivAt_pi']
          intro i
          refine (HasFDerivAt.congr_fderiv (HasFDerivAt.prodMk (f₂' := (ContinuousLinearMap.snd ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))) (f₁' := Js.comp ((A (x.1 i).1).comp ((ContinuousLinearMap.fst ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))))) ?_ ?_) rfl)
          · have h3 := (hA _ (h1 i).1).1
            have h4 : HasFDerivAt (fun x : Sr P => (x.1 i).1) ((ContinuousLinearMap.fst ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))) x :=
              ((ContinuousLinearMap.fst ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))).hasFDerivAt
            exact Js.hasFDerivAt.comp x ((h3.comp x h4).sub_const c)
          · have h4 : HasFDerivAt (fun x : Sr P => (x.1 i).2) ((ContinuousLinearMap.snd ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))) x :=
              ((ContinuousLinearMap.snd ℝ P (Fin 4 → ℂ)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => P × (Fin 4 → ℂ)) i).comp (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℂ)))).hasFDerivAt
            exact h4.sub_const _
        · have h4 : HasFDerivAt (fun x : Sr P => x.2) (ContinuousLinearMap.snd ℝ (Fin 3 → P × (Fin 4 → ℂ)) (Fin 3 → ℂ)) x :=
            hasFDerivAt_snd
          exact h4.sub_const (0 : Fin 3 → ℂ)
      · rw [hdet]; exact Finset.prod_ne_zero_iff.2 fun i _ => hne i
      · rw [hdet, Fin.prod_univ_three, sg_mul (mul_ne_zero (hne 0) (hne 1)) (hne 2), sg_mul (hne 0) (hne 1), hsg 0, hsg 1, hsg 2]
        ring
  · intro x _ hx
    exact (hZZ x).2 hx

end Prep
end OMAX

/-! ### M4c -/
open MeasureTheory Set Topology

namespace OMAX
section M4c

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℂ} (D : SData P w) (E : TData P w)

noncomputable def GG (σ : ℝ) (x : Sr P) : Tg :=
  Gab D E (clamp (2 - ‖x.1‖)) (clamp (‖x.1‖ - 2)) (max σ (clamp (‖x.2‖ - 1))) x

lemma GG_cont {X : Type*} [TopologicalSpace X] {σ : X → ℝ} {x : X → Sr P} (hσ : Continuous σ) (hx : Continuous x) :
    Continuous fun a => GG D E (σ a) (x a) := by
  unfold GG
  exact Gab_cont D E (clamp_cont.comp (by fun_prop)) (clamp_cont.comp (by fun_prop))
    (hσ.max (clamp_cont.comp (by fun_prop))) hx

/-- region where the map is nonzero -/
def Kall (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : Set (Sr P) :=
  {x | ‖x.1‖ ≤ 4 ∧ ‖x.2‖ ≤ 3 ∧ ((‖x.1‖ = 4 ∨ ‖x.2‖ = 3) ∨ (‖x.2‖ ≤ 1 ∧ 1 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2) ∨
    (‖x.2‖ ≤ 1 ∧ 3 ≤ ‖x.1‖) ∨ (‖x.2‖ = 1 ∧ ‖x.1‖ ≤ 2) ∨
    (‖x.2‖ ≤ 1 ∧ 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ ∀ i, x.1 i = x.1 0))}

lemma Kall_closed : IsClosed (Kall P) := by
  have h1 : Continuous fun x : Sr P => ‖x.1‖ := by fun_prop
  have h2 : Continuous fun x : Sr P => ‖x.2‖ := by fun_prop
  have h3 : ∀ i, Continuous fun x : Sr P => x.1 i := fun i => by fun_prop
  refine (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter ?_)
  refine ((isClosed_eq h1 continuous_const).union (isClosed_eq h2 continuous_const)).union ?_
  refine IsClosed.union ((isClosed_le h2 continuous_const).inter ((isClosed_le continuous_const h1).inter
    (isClosed_le h1 continuous_const))) ?_
  refine IsClosed.union ((isClosed_le h2 continuous_const).inter (isClosed_le continuous_const h1)) ?_
  refine IsClosed.union ((isClosed_eq h2 continuous_const).inter (isClosed_le h1 continuous_const)) ?_
  refine (isClosed_le h2 continuous_const).inter ((isClosed_le continuous_const h1).inter
    ((isClosed_le h1 continuous_const).inter ?_))
  have e : {x : Sr P | ∀ i, x.1 i = x.1 0} = ⋂ i, {x | x.1 i = x.1 0} := by ext x; simp
  have h4 : IsClosed {x : Sr P | ∀ i, x.1 i = x.1 0} := by
    rw [e]; exact isClosed_iInter fun i => isClosed_eq (h3 i) (h3 0)
  exact h4

lemma Kall_compact [FiniteDimensional ℝ P] : IsCompact (Kall P) := by
  haveI : ProperSpace (Sr P) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded Kall_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Sr P)) (r := 4)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le hx.1 (hx.2.1.trans (by norm_num))

lemma GG_one_ne (x : Sr P) : GG D E 1 x ≠ 0 := by
  intro h
  have h1 : max 1 (clamp (‖x.2‖ - 1)) = 1 := max_eq_left (clamp_mem _).2
  simp only [GG, h1, Gab, sub_self, zero_smul, one_smul, zero_add] at h
  have := Fz_zero D E (τ := 1) (x := x) (by simpa using h)
  exact one_ne_zero this.2

lemma GG_edge {σ : ℝ} {x : Sr P} (hx : ‖x.1‖ = 4 ∨ ‖x.2‖ = 3) (h1 : σ ≤ 1) : GG D E σ x ≠ 0 := by
  rcases hx with hx | hx
  · intro h
    have h2 : clamp (‖x.1‖ - 2) = 1 := clamp_one (by rw [hx]; norm_num)
    simp only [GG, h2, Gab, sub_self, zero_smul, one_smul, zero_add] at h
    have h3 := Fz_zero D E (τ := max σ (clamp (‖x.2‖ - 1))) (x := x) (by rw [← h]; module)
    rw [h3.1, norm_zero] at hx; norm_num at hx
  · have h2 : clamp (‖x.2‖ - 1) = 1 := clamp_one (by rw [hx]; norm_num)
    have := GG_one_ne D E x
    unfold GG at this ⊢
    rw [h2] at this ⊢
    rw [max_eq_right h1]; rwa [max_self] at this

lemma GG_Kall {x : Sr P} (hx : x ∈ Kall P) : GG D E 0 x ≠ 0 := by
  obtain ⟨-, -, hx | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩⟩ := hx
  · exact GG_edge D E hx zero_le_one
  all_goals
    intro h
    have ht : max 0 (clamp (‖x.2‖ - 1)) = 0 := by rw [clamp_zero (by linarith)]; exact max_self 0
  · have hb : clamp (‖x.1‖ - 2) = 0 := clamp_zero (by linarith)
    simp only [GG, ht, hb, Gab, sub_zero, zero_smul, one_smul, add_zero] at h
    have := (Fam_zero D (clamp_mem _).1 (clamp_mem _).2 h).1
    rw [this, norm_zero] at h2; linarith
  · have hb : clamp (‖x.1‖ - 2) = 1 := clamp_one (by linarith)
    simp only [GG, ht, hb, Gab, sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add] at h
    have := (Fz_zero D E (τ := 0) (x := x) (by simpa using h)).1
    rw [this, norm_zero] at h2; linarith
  · have hb : clamp (‖x.1‖ - 2) = 0 := clamp_zero (by linarith)
    simp only [GG, ht, hb, Gab, sub_zero, zero_smul, one_smul, add_zero] at h
    have h3 := (Fam_zero D (clamp_mem _).1 (clamp_mem _).2 h).1
    rw [h3, norm_zero, clamp_one (by norm_num)] at h
    have := Fam_one_zero D h
    rw [this] at h1; simp at h1
  · have ha : clamp (2 - ‖x.1‖) = 0 := clamp_zero (by linarith)
    rw [GG, ht, ha, diag_val D E (x.1 0) h4] at h
    have h5 := (D.hs_zero (hat_mem _) (hat_ne' _) (congrFun h 0)).1
    have : x.1 = 0 := funext fun i => (h4 i).trans h5
    rw [this, norm_zero] at h2; linarith

/-- the wall -/
def Wall (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : Set (Sr P) :=
  {x | 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ ‖x.2‖ = 1}

lemma norm_rot (hw : w ^ 3 = 1) (x : Sr P) : ‖(rot w x).2‖ = ‖x.2‖ := by
  simp only [rot, norm_smul, norm_w hw, one_mul]
lemma norm_shift1 (x : Sr P) : ‖(shift x).1‖ = ‖x.1‖ := norm_shift x.1

lemma GG_shift {x : Sr P} (h1 : 2 ≤ ‖x.1‖) (h2 : ‖x.2‖ ≤ 1) : GG D E 0 (shift x) = shiftT (GG D E 0 x) := by
  have ht : max 0 (clamp (‖x.2‖ - 1)) = 0 := by rw [clamp_zero (by linarith)]; exact max_self 0
  have ht' : max 0 (clamp (‖(shift x).2‖ - 1)) = 0 := ht
  have ha : clamp (2 - ‖x.1‖) = 0 := clamp_zero (by linarith)
  rw [GG, GG, ht, ht', norm_shift1, ha, Gab_shift]; rfl

lemma GG_rot (hw : w ^ 3 = 1) {x : Sr P} (h2 : 1 ≤ ‖x.2‖) (σ : ℝ) : GG D E σ (rot w x) = rotT w (GG D E σ x) := by
  rw [GG, norm_rot hw, Gab_rot D E hw _ _ _ h2]; rfl

lemma bigS_equi (hw : w ^ 3 = 1) {δ : Sr P → Tg} (h : (bigS hw).Equi δ) :
    (∀ x, δ (shift x) = shiftT (δ x)) ∧ ∀ x, δ (rot w x) = rotT w (δ x) := by
  constructor
  · intro x; exact h (Multiplicative.ofAdd 1, 1) x
  · intro x; exact h (1, Multiplicative.ofAdd 1) x

lemma wall_mem (hw : w ^ 3 = 1) (g : C3 × C3) : ∀ x ∈ Wall P, (bigS hw).act g x ∈ Wall P := by
  have h1 : ∀ x ∈ Wall P, shiftL P x ∈ Wall P := fun x hx => by
    show 2 ≤ ‖(shift x).1‖ ∧ ‖(shift x).1‖ ≤ 3 ∧ ‖x.2‖ = 1
    rw [norm_shift1]; exact hx
  have h2 : ∀ x ∈ Wall P, rotL P w x ∈ Wall P := fun x hx => by
    show 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ ‖(rot w x).2‖ = 1
    have := norm_rot (P := P) hw x
    rw [this]; exact hx
  intro x hx
  exact ofOrder3_mem (ha := shiftL3) (hl := ⟨_, (shiftL P).lipschitz⟩) (hB := shiftT3) (hn := shiftT_norm) h1 g.1 _
    (ofOrder3_mem (ha := rotL3 hw) (hl := ⟨_, (rotL P w).lipschitz⟩) (hB := rotT3 hw) (hn := rotT_norm hw) h2 g.2 x hx)

lemma wall_equi (hw : w ^ 3 = 1) (g : C3 × C3) : ∀ x ∈ Wall P,
    GG D E 0 ((bigS hw).act g x) = (bigS (P := P) hw).rho g (GG D E 0 x) := by
  have h1 : ∀ x ∈ Wall P, shiftL P x ∈ Wall P := fun x hx => wall_mem hw (Multiplicative.ofAdd 1, 1) x hx
  have h2 : ∀ x ∈ Wall P, rotL P w x ∈ Wall P := fun x hx => wall_mem hw (1, Multiplicative.ofAdd 1) x hx
  intro x hx
  have a1 := ofOrder3_equiOn (ha := shiftL3) (hl := ⟨_, (shiftL P).lipschitz⟩) (hB := shiftT3) (hn := shiftT_norm)
    h1 (H := GG D E 0) (fun x hx => GG_shift D E hx.1 hx.2.2.le) g.1 _
    (ofOrder3_mem (ha := rotL3 hw) (hl := ⟨_, (rotL P w).lipschitz⟩) (hB := rotT3 hw) (hn := rotT_norm hw) h2 g.2 x hx)
  have a2 := ofOrder3_equiOn (ha := rotL3 hw) (hl := ⟨_, (rotL P w).lipschitz⟩) (hB := rotT3 hw) (hn := rotT_norm hw)
    h2 (H := GG D E 0) (fun x hx => GG_rot D E hw hx.2.2.ge 0) g.2 x hx
  exact a1.trans (congrArg _ a2)

lemma shift_free {x : Sr P} (h : (shift x).1 = x.1) : ∀ i, x.1 i = x.1 0 := by
  have h1 : ∀ i, x.1 (i + 1) = x.1 i := fun i => congrFun h i
  intro i
  fin_cases i
  · rfl
  · exact h1 0
  · exact (h1 1).trans (h1 0)

lemma rot_free (hw1 : w ≠ 1) {x : Sr P} (h : w • x.2 = x.2) : x.2 = 0 := by
  have : (w - 1) • x.2 = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw1)

lemma wall_free (hw : w ^ 3 = 1) (hw1 : w ≠ 1) {x : Sr P} (hx : x ∈ Wall P) (h0 : GG D E 0 x = 0) (g : C3 × C3)
    (hg : g ≠ 1) : (bigS hw).act g x ≠ x := by
  have hx2 : x.2 ≠ 0 := fun h => by have := hx.2.2; rw [h, norm_zero] at this; exact zero_ne_one this
  have hd : (shift x).1 ≠ x.1 := fun h => by
    refine GG_Kall D E (x := x) ⟨by linarith [hx.2.1], by linarith [hx.2.2], ?_⟩ h0
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx.2.2.le, hx.1, hx.2.1, shift_free h⟩)))
  have hd2 : (shift (shift x)).1 ≠ x.1 := fun h => hd (by
    funext i
    have := congrFun h (i + 1)
    show x.1 (i + 1) = x.1 i
    rw [← this]
    show x.1 (i + 1 + 1 + 1) = _
    rw [shift3])
  have hr : w • x.2 ≠ x.2 := fun h => hx2 (rot_free hw1 h)
  have hr2 : w • w • x.2 ≠ x.2 := fun h => hr (by
    have := congrArg (w • ·) h
    simp only [smul3 hw] at this
    exact this.symm)
  obtain ⟨g1, g2⟩ := g
  intro h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  rcases c3_cases g1 with rfl | rfl | rfl <;> rcases c3_cases g2 with rfl | rfl | rfl
  · exact hg rfl
  · exact hr e2
  · exact hr2 e2
  · exact hd e1
  · exact hd e1
  · exact hd e1
  · exact hd2 e1
  · exact hd2 e1
  · exact hd2 e1

end M4c
end OMAX

/-! ### M4d -/
open MeasureTheory Set Topology

namespace OMAX
section M4d

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {w : ℂ} (D : SData P w) (E : TData P w)

/-- the equivariant correction -/
lemma exists_delta [MeasurableSpace P] [BorelSpace P] (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (L : Tg ≃L[ℝ] Sr P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Sr P → Tg, Continuous δ ∧ (∀ x, δ (shift x) = shiftT (δ x)) ∧ (∀ x, δ (rot w x) = rotT w (δ x)) ∧
      (∀ x, ‖δ x‖ ≤ ε) ∧ ∀ x ∈ Wall P, GG D E 0 x + δ x ≠ 0 := by
  classical
  haveI : ProperSpace P := FiniteDimensional.proper ℝ _
  haveI : ProperSpace (Sr P) := FiniteDimensional.proper ℝ _
  have hcl : IsClosed (Wall P) := by
    have h1 : Continuous fun x : Sr P => ‖x.1‖ := by fun_prop
    have h2 : Continuous fun x : Sr P => ‖x.2‖ := by fun_prop
    exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter (isClosed_eq h2 continuous_const))
  have hcp : IsCompact (Wall P) := by
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_closedBall (x := (0 : Sr P)) (r := 4)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hx.2.1.trans (by norm_num)) (hx.2.2.le.trans (by norm_num))
  haveI : CompactSpace (Wall P) := isCompact_iff_compactSpace.1 hcp
  let S : GAct (Wall P) Tg (C3 × C3) := (bigS hw).restrict (Wall P) (wall_mem hw)
  have hGc : Continuous fun x : Sr P => GG D E 0 x := GG_cont D E continuous_const continuous_id
  let μ : Measure (Sr P) := (Measure.addHaar : Measure (Fin 3 → P × (Fin 4 → ℂ))).prod (Measure.addHaar : Measure (Fin 3 → ℂ))
  have hnull : μ (Wall P) = 0 := by
    have h1 : Wall P ⊆ univ ×ˢ Metric.sphere (0 : Fin 3 → ℂ) 1 := fun x hx => ⟨mem_univ _, by
      rw [mem_sphere_zero_iff_norm]; exact hx.2.2⟩
    refine measure_mono_null h1 ?_
    rw [Measure.prod_prod, Measure.addHaar_sphere, mul_zero]
  haveI : BorelSpace (Sr P) := Prod.borelSpace
  haveI : μ.IsAddHaarMeasure := by
    haveI : ProperSpace (Fin 3 → P × (Fin 4 → ℂ)) := FiniteDimensional.proper ℝ _
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hdense : ∀ g : Wall P → Tg, Lip g → Dense (range g)ᶜ := fun g hg =>
    dense_of_null μ L.toLinearEquiv.finrank_eq.symm hnull hg
  obtain ⟨H', hH'c, hH'e, hH'n, hH'0, -⟩ := S.general_position hdense (H := fun x => GG D E 0 x)
    (hGc.comp continuous_subtype_val) (fun g x => wall_equi D E hw g x x.2)
    (fun x hx g hg h => wall_free D E hw hw1 x.2 hx g hg (congrArg Subtype.val h)) hε
  have hcard : (Fintype.card (C3 × C3) : ℝ) = 9 := by
    have : Fintype.card (C3 × C3) = 9 := by decide
    rw [this]; norm_num
  obtain ⟨δ₀, hδc, hδe, hδn⟩ := tietze_small hcl (g := fun x : Wall P => H' x - GG D E 0 x)
    (hH'c.sub (hGc.comp continuous_subtype_val)) hε hH'n
  have hSc : Continuous ((bigS (P := P) hw).sym δ₀) := by
    unfold GAct.sym
    exact continuous_finsetSum _ fun g _ => ((bigS (P := P) hw).rho g).continuous.comp (hδc.comp ((bigS (P := P) hw).lip_cont _))
  obtain ⟨he1, he2⟩ := bigS_equi hw ((bigS (P := P) hw).sym_equi δ₀)
  refine ⟨fun x => (9⁻¹ : ℝ) • (bigS hw).sym δ₀ x, hSc.const_smul (9⁻¹ : ℝ), ?_, ?_, ?_, ?_⟩
  · intro x; simp only [he1, map_smul]
  · intro x; simp only [he2, map_smul]
  · intro x
    have := (bigS hw).sym_norm hδn x
    rw [hcard] at this
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 9)]
    linarith
  · intro x hx
    have h1 : (bigS hw).sym δ₀ x = ∑ _g : C3 × C3, (H' ⟨x, hx⟩ - GG D E 0 x) := by
      unfold GAct.sym
      refine Finset.sum_congr rfl fun g _ => ?_
      have h2 := hδe (S.act g⁻¹ ⟨x, hx⟩)
      rw [hH'e g⁻¹ ⟨x, hx⟩] at h2
      have h3 : GG D E 0 ((S.act g⁻¹ ⟨x, hx⟩ : Wall P) : Sr P) = S.rho g⁻¹ (GG D E 0 x) := wall_equi D E hw g⁻¹ x hx
      rw [h3, ← map_sub] at h2
      have h4 : δ₀ ((bigS hw).act g⁻¹ x) = (bigS (P := P) hw).rho g⁻¹ (H' ⟨x, hx⟩ - GG D E 0 x) := h2
      rw [h4, ← GAct.mul_rho, mul_inv_cancel, GAct.one_rho]
    simp only [h1, Finset.sum_const, Finset.card_univ]
    have h5 : (9⁻¹ : ℝ) • (Fintype.card (C3 × C3) • (H' ⟨x, hx⟩ - GG D E 0 x)) = H' ⟨x, hx⟩ - GG D E 0 x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul]; norm_num
    rw [h5, add_sub_cancel]
    exact hH'0 _

/-- homotopy used near the isolated zero -/
noncomputable def SData.fh (t : ℝ) (x : Sr P) : Tg := fun i =>
  D.hs (x.1 i) (vec4 (fun k => if k = 0 then x.2 i else (clamp t : ℂ) * x.2 (k + i)) ((1 - clamp t) + clamp t * rh x.2))

omit [FiniteDimensional ℝ P] in
lemma fh_nn (t : ℝ) (u : Fin 3 → ℂ) : 0 ≤ (1 - clamp t) + clamp t * rh u :=
  add_nonneg (by linarith [(clamp_mem t).2]) (mul_nonneg (clamp_mem t).1 (rh_nonneg u))

omit [FiniteDimensional ℝ P] in
lemma fh_cont : Continuous (Function.uncurry D.fh) := by
  refine continuous_pi fun i => ?_
  have hc : Continuous fun p : ℝ × Sr P => clamp p.1 := clamp_cont.comp continuous_fst
  have hr : Continuous fun p : ℝ × Sr P => rh p.2.2 := rh_cont.comp (by fun_prop)
  refine D.hs_cont (by fun_prop) (vec4_cont ?_ (by fun_prop)) (fun a => vec4_mem _ (fh_nn _ _))
  refine continuous_pi fun k => ?_
  by_cases hk : k = 0
  · simp only [hk, if_true]; fun_prop
  · simp only [hk, if_false]; fun_prop

omit [FiniteDimensional ℝ P] in
lemma fh_zero {t : ℝ} {x : Sr P} (h : D.fh t x = 0) : x = 0 := by
  have h1 : ∀ i, x.1 i = 0 ∧ x.2 i = 0 := by
    intro i
    have := D.hs_zero (vec4_mem _ (fh_nn t x.2)) ?_ (congrFun h i)
    · exact this
    · intro h0
      obtain ⟨h2, h3⟩ := vec4_eq_zero h0
      have h4 : clamp t = 1 := by
        have := mul_nonneg (clamp_mem t).1 (rh_nonneg x.2)
        linarith [(clamp_mem t).2]
      have h5 : x.2 = 0 := by
        funext j
        have h6 := congrFun h2 (j - i)
        by_cases hj : j - i = 0
        · rw [if_pos hj] at h6
          have : j = i := sub_eq_zero.1 hj
          rw [this]; exact h6
        · rw [if_neg hj, h4] at h6
          simpa using h6
      rw [h4, h5] at h3
      simp [rh] at h3
  exact Prod.ext (funext fun i => (h1 i).1) (funext fun i => (h1 i).2)

omit [FiniteDimensional ℝ P] in
lemma fh_start (x : Sr P) : D.fh 0 x = D.f0 x := by
  funext i
  have h0 : clamp 0 = 0 := clamp_zero le_rfl
  have h1 : vec4 (fun k => if k = 0 then x.2 i else (clamp 0 : ℂ) * x.2 (k + i)) ((1 - clamp 0) + clamp 0 * rh x.2)
      = ![x.2 i, 0, 0, ((1:ℝ):ℂ)] := by
    ext k; fin_cases k <;> simp [vec4, h0]
  unfold SData.fh SData.hs
  rw [h1, D.form _ _ _ zero_le_one]
  simp [SData.f0]

omit [FiniteDimensional ℝ P] in
lemma fh_end (x : Sr P) : D.fh 1 x = D.Fam 1 x := by
  funext i
  have h0 : clamp 1 = 1 := clamp_one le_rfl
  unfold SData.fh SData.Fam
  rw [gt_one, h0]
  congr 2
  · funext k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  · ring

theorem main_contra (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (D : SData P w) (E : TData P w) : False := by
  classical
  letI : MeasurableSpace P := borel P
  haveI : BorelSpace P := ⟨rfl⟩
  haveI : ProperSpace P := FiniteDimensional.proper ℝ _
  haveI : BorelSpace (Sr P) := inferInstance
  let μ : Measure (Sr P) := Measure.addHaar
  obtain ⟨L, σ, hσ, hd0⟩ := f0_deg D μ
  have hG : Continuous fun p : ℝ × Sr P => GG D E p.1 p.2 := GG_cont D E continuous_fst continuous_snd
  have hG0 : Continuous fun x => GG D E 0 x := GG_cont D E continuous_const continuous_id
  obtain ⟨ε, hε, hlow⟩ := exists_lower Kall_compact hG0.continuousOn (fun x hx => GG_Kall D E hx)
  obtain ⟨δ, hδc, hδ1, hδ2, hδn, hδw⟩ := exists_delta D E hw hw1 L (half_pos hε)
  let F : Sr P → Tg := fun x => GG D E 0 x + δ x
  have hFc : Continuous F := hG0.add hδc
  have hKt : ∀ x ∈ Kall P, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → GG D E 0 x + t • δ x ≠ 0 := by
    intro x hx t h0 h1 h
    have h2 := hlow x hx
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg h0] at h2
    have h3 := hδn x
    nlinarith [norm_nonneg (δ x)]
  have hK : ∀ x ∈ Kall P, F x ≠ 0 := fun x hx h => hKt x hx 1 zero_le_one le_rfl (by rw [one_smul]; exact h)
  let U0 : Set (Sr P) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  let U1 : Set (Sr P) := {x | 2 < ‖x.1‖ ∧ ‖x.1‖ < 3 ∧ ‖x.2‖ < 1}
  let U2 : Set (Sr P) := {x | ‖x.1‖ < 4 ∧ 1 < ‖x.2‖ ∧ ‖x.2‖ < 3}
  let Ω : Set (Sr P) := {x | ‖x.1‖ < 4 ∧ ‖x.2‖ < 3}
  have n1 : Continuous fun x : Sr P => ‖x.1‖ := by fun_prop
  have n2 : Continuous fun x : Sr P => ‖x.2‖ := by fun_prop
  have hU0 : IsOpen U0 := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU1 : IsOpen U1 := (isOpen_lt continuous_const n1).inter ((isOpen_lt n1 continuous_const).inter (isOpen_lt n2 continuous_const))
  have hU2 : IsOpen U2 := (isOpen_lt n1 continuous_const).inter ((isOpen_lt continuous_const n2).inter (isOpen_lt n2 continuous_const))
  have hΩ : IsOpen Ω := (isOpen_lt n1 continuous_const).inter (isOpen_lt n2 continuous_const)
  have m0 : ∀ x, x ∈ U0 ↔ ‖x.1‖ < 1 ∧ ‖x.2‖ < 1 := fun x => by
    show x.1 ∈ Metric.ball 0 1 ∧ x.2 ∈ Metric.ball 0 1 ↔ _
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
  have hbΩ : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_closedBall (x := (0 : Sr P)) (r := 4)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hx.1.le (hx.2.le.trans (by norm_num))
  have s0 : U0 ⊆ Ω := fun x hx => ⟨((m0 x).1 hx).1.trans (by norm_num), ((m0 x).1 hx).2.trans (by norm_num)⟩
  have s1 : U1 ⊆ Ω := fun x hx => ⟨hx.2.1.trans (by norm_num), hx.2.2.trans (by norm_num)⟩
  have s2 : U2 ⊆ Ω := fun x hx => ⟨hx.1, hx.2.2⟩
  have c0 : ∀ x ∈ closure U0, ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1 := fun x hx =>
    closure_minimal (t := {x : Sr P | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}) (fun x hx => ⟨((m0 x).1 hx).1.le, ((m0 x).1 hx).2.le⟩)
      ((isClosed_le n1 continuous_const).inter (isClosed_le n2 continuous_const)) hx
  have c1 : ∀ x ∈ closure U1, 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ ‖x.2‖ ≤ 1 := fun x hx =>
    closure_minimal (t := {x : Sr P | 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ ‖x.2‖ ≤ 1}) (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      ((isClosed_le continuous_const n1).inter ((isClosed_le n1 continuous_const).inter (isClosed_le n2 continuous_const))) hx
  have c2 : ∀ x ∈ closure U2, ‖x.1‖ ≤ 4 ∧ 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 3 := fun x hx =>
    closure_minimal (t := {x : Sr P | ‖x.1‖ ≤ 4 ∧ 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 3}) (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      ((isClosed_le n1 continuous_const).inter ((isClosed_le continuous_const n2).inter (isClosed_le n2 continuous_const))) hx
  have cΩ : ∀ x ∈ closure Ω, ‖x.1‖ ≤ 4 ∧ ‖x.2‖ ≤ 3 := fun x hx =>
    closure_minimal (t := {x : Sr P | ‖x.1‖ ≤ 4 ∧ ‖x.2‖ ≤ 3}) (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le n1 continuous_const).inter (isClosed_le n2 continuous_const)) hx
  have hfr : ∀ {U : Set (Sr P)}, IsOpen U → ∀ x ∈ frontier U, x ∈ closure U ∧ x ∉ U := fun hU x hx => by
    rwa [frontier, hU.interior_eq] at hx
  -- everything outside the three open pieces is nonzero
  have hcov : ∀ x ∈ closure Ω, x ∉ U0 → x ∉ U1 → x ∉ U2 → F x ≠ 0 := by
    intro x hx h0 h1 h2
    obtain ⟨a1, a2⟩ := cΩ x hx
    rw [m0] at h0
    have h1' : ¬ (2 < ‖x.1‖ ∧ ‖x.1‖ < 3 ∧ ‖x.2‖ < 1) := h1
    have h2' : ¬ (‖x.1‖ < 4 ∧ 1 < ‖x.2‖ ∧ ‖x.2‖ < 3) := h2
    rcases lt_trichotomy ‖x.2‖ 1 with hc | hc | hc
    · have b1 : 1 ≤ ‖x.1‖ := by by_contra hh; exact h0 ⟨not_le.1 hh, hc⟩
      rcases le_or_gt ‖x.1‖ 2 with hd | hd
      · exact hK x ⟨a1, a2, Or.inr (Or.inl ⟨hc.le, b1, hd⟩)⟩
      · have : 3 ≤ ‖x.1‖ := by by_contra hh; exact h1' ⟨hd, not_le.1 hh, hc⟩
        exact hK x ⟨a1, a2, Or.inr (Or.inr (Or.inl ⟨hc.le, this⟩))⟩
    · rcases le_or_gt ‖x.1‖ 2 with hd | hd
      · exact hK x ⟨a1, a2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hd⟩)))⟩
      · rcases le_or_gt ‖x.1‖ 3 with he | he
        · exact hδw x ⟨hd.le, he, hc⟩
        · exact hK x ⟨a1, a2, Or.inr (Or.inr (Or.inl ⟨hc.le, he.le⟩))⟩
    · refine hK x ⟨a1, a2, Or.inl ?_⟩
      by_contra hh
      push Not at hh
      exact h2' ⟨lt_of_le_of_ne a1 hh.1, hc, lt_of_le_of_ne a2 hh.2⟩
  have hedge : ∀ x ∈ frontier Ω, ‖x.1‖ = 4 ∨ ‖x.2‖ = 3 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfr hΩ x hx
    obtain ⟨a1, a2⟩ := cΩ x h1
    by_contra hh
    push Not at hh
    exact h2 ⟨lt_of_le_of_ne a1 hh.1, lt_of_le_of_ne a2 hh.2⟩
  -- total degree
  have hdΩ : HasDeg μ (fun x => L (F x)) Ω 0 := by
    have e1 : HasDeg μ (fun x => L (GG D E 1 x)) Ω 0 :=
      hasDeg_zero μ (L.continuous.comp (GG_cont D E continuous_const continuous_id)) hbΩ
        (fun x _ h => GG_one_ne D E x ((L.map_eq_zero_iff).1 h)) hΩ
    have e2 : HasDeg μ (fun x => L (GG D E 0 x)) Ω 0 := by
      have := HasDeg.homotopy μ (H := fun t x => L (GG D E (1 - t) x))
        (L.continuous.comp (GG_cont D E (by fun_prop) continuous_snd)) hΩ hbΩ
        (fun t ht x hx h => GG_edge D E (hedge x hx) (by linarith [ht.1]) ((L.map_eq_zero_iff).1 h)) (d := 0) (by simpa using e1)
      simpa using this
    have := HasDeg.homotopy μ (H := fun t x => L (GG D E 0 x + t • δ x)) (by simp only [Function.uncurry_def]; fun_prop) hΩ hbΩ
      (fun t ht x hx h => hKt x ⟨(cΩ x (hfr hΩ x hx).1).1, (cΩ x (hfr hΩ x hx).1).2, Or.inl (hedge x hx)⟩ t ht.1 ht.2
        ((L.map_eq_zero_iff).1 h)) (d := 0) (by simpa using e2)
    simp only [one_smul] at this
    exact this
  -- isolated zero
  have hdU0 : HasDeg μ (fun x => L (F x)) U0 (64 * σ ^ 3) := by
    have hb0 := hbΩ.subset s0
    have h0U : (0 : Sr P) ∈ U0 := (m0 0).2 (by simp)
    have e1 : HasDeg μ (fun x => L (D.fh 1 x)) U0 (64 * σ ^ 3) := by
      refine HasDeg.homotopy μ (H := fun t x => L (D.fh t x)) (L.continuous.comp (fh_cont D)) hU0 hb0 ?_ ?_
      · intro t _ x hx h
        have := fh_zero D ((L.map_eq_zero_iff).1 h)
        rw [this] at hx
        exact (hfr hU0 0 hx).2 h0U
      · simp only [fh_start]; exact hd0
    have e2 : HasDeg μ (fun x => L (GG D E 0 x)) U0 (64 * σ ^ 3) := by
      refine HasDeg.congr μ (fun x hx => ?_) e1
      obtain ⟨h1, h2⟩ := c0 x hx
      have ht : max 0 (clamp (‖x.2‖ - 1)) = 0 := by rw [clamp_zero (by linarith)]; exact max_self 0
      have hb : clamp (‖x.1‖ - 2) = 0 := clamp_zero (by linarith)
      have ha : clamp (2 - ‖x.1‖) = 1 := clamp_one (by linarith)
      simp only [fh_end, GG, ht, hb, ha, Gab, sub_zero, zero_smul, one_smul, add_zero]
    have := HasDeg.homotopy μ (H := fun t x => L (GG D E 0 x + t • δ x)) (by simp only [Function.uncurry_def]; fun_prop) hU0 hb0
      (fun t ht x hx h => hKt x ?_ t ht.1 ht.2 ((L.map_eq_zero_iff).1 h)) (d := 64 * σ ^ 3) (by simpa using e2)
    · simp only [one_smul] at this
      exact this
    · obtain ⟨h1, h2⟩ := hfr hU0 x hx
      obtain ⟨a1, a2⟩ := c0 x h1
      refine ⟨by linarith, by linarith, ?_⟩
      rcases a1.lt_or_eq with hc | hc
      · have : ‖x.2‖ = 1 := by
          by_contra hh; exact h2 ((m0 x).2 ⟨hc, lt_of_le_of_ne a2 hh⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨this, by linarith⟩)))
      · exact Or.inr (Or.inl ⟨a2, hc.ge, by linarith⟩)
  have hLF : Continuous fun x => L (F x) := L.continuous.comp hFc
  have hf1 : ∀ x ∈ frontier U1, F x ≠ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfr hU1 x hx
    obtain ⟨a1, a2, a3⟩ := c1 x h1
    refine hcov x (closure_mono s1 h1) (fun h => ?_) h2 (fun h => ?_)
    · have := ((m0 x).1 h).1; linarith
    · have := h.2.1; linarith
  have hf2 : ∀ x ∈ frontier U2, F x ≠ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfr hU2 x hx
    obtain ⟨a1, a2, a3⟩ := c2 x h1
    refine hcov x (closure_mono s2 h1) (fun h => ?_) (fun h => ?_) h2
    · have := ((m0 x).1 h).2; linarith
    · have := h.2.2; linarith
  have hb1 := hbΩ.subset s1
  have hb2 := hbΩ.subset s2
  obtain ⟨d1, hd1⟩ := exists_deg μ hLF hU1 hb1 (fun x hx h => hf1 x hx ((L.map_eq_zero_iff).1 h))
  obtain ⟨d2, hd2⟩ := exists_deg μ hLF hU2 hb2 (fun x hx h => hf2 x hx ((L.map_eq_zero_iff).1 h))
  have h3d1 : 3 ∣ d1 := by
    refine mod3 μ L (ord3E (shiftL P) shiftL3) shiftL3 shiftT shiftT3 shiftT_norm hU1 hb1 ?_ hFc ?_ hf1 ?_ hd1
    · intro x
      show (2 < ‖(shift x).1‖ ∧ ‖(shift x).1‖ < 3 ∧ ‖x.2‖ < 1) ↔ _
      rw [norm_shift1]; rfl
    · intro x hx
      obtain ⟨a1, a2, a3⟩ := c1 x hx
      show GG D E 0 (shift x) + δ (shift x) = shiftT (GG D E 0 x + δ x)
      rw [GG_shift D E a1 a3, hδ1, map_add]
    · intro x hx h0 h
      obtain ⟨a1, a2, a3⟩ := c1 x hx
      exact hK x ⟨by linarith, by linarith, Or.inr (Or.inr (Or.inr (Or.inr ⟨a3, a1, a2, shift_free (congrArg Prod.fst h)⟩)))⟩ h0
  have h3d2 : 3 ∣ d2 := by
    refine mod3 μ L (ord3E (rotL P w) (rotL3 hw)) (rotL3 hw) (rotT w) (rotT3 hw) (rotT_norm hw) hU2 hb2 ?_ hFc ?_ hf2 ?_ hd2
    · intro x
      show (‖x.1‖ < 4 ∧ 1 < ‖(rot w x).2‖ ∧ ‖(rot w x).2‖ < 3) ↔ _
      rw [norm_rot hw x]; rfl
    · intro x hx
      obtain ⟨a1, a2, a3⟩ := c2 x hx
      show GG D E 0 (rot w x) + δ (rot w x) = rotT w (GG D E 0 x + δ x)
      rw [GG_rot D E hw a2, hδ2, map_add]
    · intro x hx h0 h
      obtain ⟨a1, a2, a3⟩ := c2 x hx
      have := rot_free hw1 (congrArg Prod.snd h)
      rw [this, norm_zero] at a2; linarith
  have hd12 : HasDeg μ (fun x => L (F x)) (U1 ∪ U2) (d1 + d2) := by
    refine HasDeg.add μ hLF (hb1.union hb2) hU1 hU2 (hU1.union hU2) subset_union_left subset_union_right ?_ ?_ hd1 hd2
    · rw [Set.disjoint_left]; intro x h1 h2; have := h1.2.2; have := h2.2.1; linarith
    · intro x hx h1 h2 h
      have h' := (L.map_eq_zero_iff).1 h
      rw [closure_union] at hx
      rcases hx with hx | hx
      · exact hf1 x (by rw [frontier, hU1.interior_eq]; exact ⟨hx, h1⟩) h'
      · exact hf2 x (by rw [frontier, hU2.interior_eq]; exact ⟨hx, h2⟩) h'
  have hd012 : HasDeg μ (fun x => L (F x)) Ω (64 * σ ^ 3 + (d1 + d2)) := by
    refine HasDeg.add μ hLF hbΩ hU0 (hU1.union hU2) hΩ s0 (union_subset s1 s2) ?_ ?_ hdU0 hd12
    · rw [Set.disjoint_left]; intro x h1 h2
      have := (m0 x).1 h1
      rcases h2 with h2 | h2
      · have := h2.1; linarith
      · have := h2.2.1; linarith
    · intro x hx h1 h2 h
      exact hcov x hx h1 (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h)) ((L.map_eq_zero_iff).1 h)
  have hfin := hd012.unique μ hLF hbΩ hdΩ
  rcases hσ with rfl | rfl
  · omega
  · norm_num at hfin; omega

end M4d
end OMAX

/-! ### M5 -/
open MeasureTheory Set Topology

namespace OMAX
section M5
open ComplexConjugate

abbrev HA := ℝ × ℝ × ℂ × ℂ

/-- quaternion hermitian matrix acting on C^4 -/
noncomputable def Am (l : Fin 4 → ℂ) (A : HA) : Fin 4 → ℂ :=
  ![A.1 * l 0 + A.2.2.1 * l 2 - conj A.2.2.2 * l 3,
    A.1 * l 1 + A.2.2.2 * l 2 + conj A.2.2.1 * l 3,
    conj A.2.2.1 * l 0 + conj A.2.2.2 * l 1 + A.2.1 * l 2,
    - A.2.2.2 * l 0 + A.2.2.1 * l 1 + A.2.1 * l 3]

noncomputable def hn (l : Fin 4 → ℂ) : ℂ := conj (l 0) * l 0 + conj (l 1) * l 1 + conj (l 2) * l 2 + conj (l 3) * l 3
noncomputable def hp (l m : Fin 4 → ℂ) : ℂ := conj (l 0) * m 0 + conj (l 1) * m 1 + conj (l 2) * m 2 + conj (l 3) * m 3
noncomputable def Sm (l : Fin 4 → ℂ) (A : HA) : ℂ := hn l * (A.1 + A.2.1) - hp l (Am l A)
noncomputable def Jm (l : Fin 4 → ℂ) : Fin 4 → ℂ := ![-conj (l 1), conj (l 0), -conj (l 3), conj (l 2)]

noncomputable def EE (l : Fin 4 → ℂ) (A : HA) (q : ℂ) : Fin 4 → ℂ := fun k =>
  2 * Am l A k + Sm l A * Complex.I * l k + q * Jm l k

lemma Am_add (l : Fin 4 → ℂ) (A B : HA) : Am l (A + B) = Am l A + Am l B := by
  ext k; fin_cases k <;> simp [Am] <;> ring
lemma Am_smul (l : Fin 4 → ℂ) (r : ℝ) (A : HA) : Am l (r • A) = r • Am l A := by
  ext k; fin_cases k <;> simp [Am] <;> ring
lemma Sm_add (l : Fin 4 → ℂ) (A B : HA) : Sm l (A + B) = Sm l A + Sm l B := by
  simp only [Sm, Am_add, hp, Pi.add_apply, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]; ring
lemma Sm_smul (l : Fin 4 → ℂ) (r : ℝ) (A : HA) : Sm l (r • A) = r * Sm l A := by
  simp only [Sm, Am_smul, hp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]; ring
lemma EE_add (l : Fin 4 → ℂ) (A B : HA) (q q' : ℂ) : EE l (A + B) (q + q') = EE l A q + EE l B q' := by
  ext k; simp only [EE, Am_add, Sm_add, Pi.add_apply]; ring
lemma EE_smul (l : Fin 4 → ℂ) (r : ℝ) (A : HA) (q : ℂ) : EE l (r • A) (r * q) = r • EE l A q := by
  ext k; simp only [EE, Am_smul, Sm_smul, Pi.smul_apply, Complex.real_smul]; ring

lemma hn_smul {w : ℂ} (hw : conj w * w = 1) (l : Fin 4 → ℂ) : hn (w • l) = hn l := by
  simp only [hn, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (conj (l 0) * l 0 + conj (l 1) * l 1 + conj (l 2) * l 2 + conj (l 3) * l 3) * hw
lemma Am_lsmul (w : ℂ) (l : Fin 4 → ℂ) (A : HA) : Am (w • l) A = w • Am l A := by
  ext k; fin_cases k <;> simp [Am] <;> ring
lemma Sm_lsmul {w : ℂ} (hw : conj w * w = 1) (l : Fin 4 → ℂ) (A : HA) : Sm (w • l) A = Sm l A := by
  simp only [Sm, hn_smul hw, Am_lsmul, hp, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination -(conj (l 0) * Am l A 0 + conj (l 1) * Am l A 1 + conj (l 2) * Am l A 2 + conj (l 3) * Am l A 3) * hw
lemma Jm_lsmul (w : ℂ) (l : Fin 4 → ℂ) : Jm (w • l) = conj w • Jm l := by
  ext k; fin_cases k <;> simp [Jm]

lemma EE_lsmul {w : ℂ} (hw : conj w * w = 1) (h2 : conj w * conj w = w) (l : Fin 4 → ℂ) (A : HA) (q : ℂ) :
    EE (w • l) A (conj w * q) = w • EE l A q := by
  ext k
  simp only [EE, Am_lsmul, Sm_lsmul hw, Jm_lsmul, Pi.smul_apply, smul_eq_mul]
  linear_combination q * Jm l k * h2

lemma hn_ne {l : Fin 4 → ℂ} (hl : l ≠ 0) : hn l ≠ 0 := by
  intro h
  have h1 : hn l = ((Complex.normSq (l 0) + Complex.normSq (l 1) + Complex.normSq (l 2) + Complex.normSq (l 3) : ℝ) : ℂ) := by
    simp only [hn, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
  rw [h1, Complex.ofReal_eq_zero] at h
  have a0 := Complex.normSq_nonneg (l 0)
  have a1 := Complex.normSq_nonneg (l 1)
  have a2 := Complex.normSq_nonneg (l 2)
  have a3 := Complex.normSq_nonneg (l 3)
  refine hl (funext fun k => ?_)
  fin_cases k <;> refine Complex.normSq_eq_zero.1 ?_ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma EE_inj {l : Fin 4 → ℂ} (hl : l ≠ 0) {A : HA} {q : ℂ} (h : EE l A q = 0) : A = 0 ∧ q = 0 := by
  have hN := hn_ne hl
  obtain ⟨a, d, p, r⟩ := A
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have hNc : conj (hn l) = hn l := by simp [hn]; ring
  have hHc : conj (hp l (Am l (a, d, p, r))) = hp l (Am l (a, d, p, r)) := by simp [hp, Am]; ring
  have hSc : conj (Sm l (a, d, p, r)) = Sm l (a, d, p, r) := by
    rw [Sm, map_sub, map_mul, hNc, hHc]; simp
  have k1 : 2 * hp l (Am l (a, d, p, r)) + Sm l (a, d, p, r) * Complex.I * hn l = 0 := by
    simp only [EE, Pi.zero_apply, Jm, Matrix.cons_val] at e0 e1 e2 e3
    simp only [hp, hn]
    linear_combination conj (l 0) * e0 + conj (l 1) * e1 + conj (l 2) * e2 + conj (l 3) * e3
  have k2 : 2 * hp l (Am l (a, d, p, r)) - Sm l (a, d, p, r) * Complex.I * hn l = 0 := by
    have := congrArg conj k1
    simp only [map_add, map_mul, hNc, hHc, hSc, Complex.conj_I, map_zero, Complex.conj_ofNat] at this
    linear_combination this
  have hH : hp l (Am l (a, d, p, r)) = 0 := by linear_combination (k1 + k2) / 4
  have hS : Sm l (a, d, p, r) = 0 := by
    have : Sm l (a, d, p, r) * (Complex.I * hn l) = 0 := by linear_combination (k1 - k2) / 2
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero Complex.I_ne_zero hN)
  have htr : (a : ℂ) + d = 0 := by
    have := hS
    rw [Sm, hH, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hN
  simp only [EE, Pi.zero_apply, hS, zero_mul, add_zero, Jm, Am, Matrix.cons_val] at e0 e1 e2 e3
  have hq : q = 0 := by
    have : q * hn l = 0 := by
      simp only [hn]
      linear_combination - l 1 * e0 + l 0 * e1 - l 3 * e2 + l 2 * e3
    exact (mul_eq_zero.1 this).resolve_right hN
  refine ⟨?_, hq⟩
  subst hq
  have hd : (d : ℂ) = -a := by linear_combination htr
  rw [hd] at e2 e3
  have hM : ∀ k, ((a : ℂ) * a + conj p * p + conj r * r) * l k = 0 := by
    intro k
    fin_cases k
    · show _ * l 0 = 0; linear_combination (a * e0 + p * e2 - conj r * e3) / 2
    · show _ * l 1 = 0; linear_combination (a * e1 + r * e2 + conj p * e3) / 2
    · show _ * l 2 = 0; linear_combination (conj p * e0 + conj r * e1 - a * e2) / 2
    · show _ * l 3 = 0; linear_combination (- r * e0 + p * e1 - a * e3) / 2
  have hM0 : (a : ℂ) * a + conj p * p + conj r * r = 0 := by
    by_contra hh
    exact hl (funext fun k => (mul_eq_zero.1 (hM k)).resolve_left hh)
  have hR : a * a + Complex.normSq p + Complex.normSq r = 0 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at hM0
    exact_mod_cast hM0
  have p0 := Complex.normSq_nonneg p
  have r0 := Complex.normSq_nonneg r
  have ha : a = 0 := by nlinarith [mul_self_nonneg a]
  have hp0 : p = 0 := Complex.normSq_eq_zero.1 (by nlinarith [mul_self_nonneg a])
  have hr0 : r = 0 := Complex.normSq_eq_zero.1 (by nlinarith [mul_self_nonneg a])
  have hd0 : d = 0 := by rw [ha] at hd; simpa using hd
  rw [ha, hp0, hr0, hd0]; rfl

abbrev HP := HA × HA × HA

noncomputable def Tx (l : Fin 4 → ℂ) (x : HP × (Fin 4 → ℂ)) : Fin 4 → ℂ := EE l x.1.2.2 (hp l x.2)

noncomputable def Tf (l : Fin 4 → ℂ) (x : HP × (Fin 4 → ℂ)) : Fb :=
  (![EE l x.1.1 (conj (Tx l x 0)) 0, EE l x.1.1 (conj (Tx l x 0)) 1, EE l x.1.1 (conj (Tx l x 0)) 2, EE l x.1.1 (conj (Tx l x 0)) 3,
    EE l x.1.2.1 (conj (Tx l x 1)) 0, EE l x.1.2.1 (conj (Tx l x 1)) 1, EE l x.1.2.1 (conj (Tx l x 1)) 2, EE l x.1.2.1 (conj (Tx l x 1)) 3,
    Tx l x 2], fun k => hn l * x.2 k - l k * hp l x.2 + conj (Tx l x 3) * l k)

lemma hp_add (l m n : Fin 4 → ℂ) : hp l (m + n) = hp l m + hp l n := by simp only [hp, Pi.add_apply]; ring
lemma hp_smul (l m : Fin 4 → ℂ) (r : ℝ) : hp l (r • m) = r * hp l m := by
  simp only [hp, Pi.smul_apply, Complex.real_smul]; ring
lemma Tx_add (l : Fin 4 → ℂ) (x y : HP × (Fin 4 → ℂ)) : Tx l (x + y) = Tx l x + Tx l y := by
  simp only [Tx, Prod.fst_add, Prod.snd_add, hp_add, EE_add]
lemma Tx_smul (l : Fin 4 → ℂ) (r : ℝ) (x : HP × (Fin 4 → ℂ)) : Tx l (r • x) = r • Tx l x := by
  simp only [Tx, Prod.smul_fst, Prod.smul_snd, hp_smul, EE_smul]

lemma Tf_add (l : Fin 4 → ℂ) (x y : HP × (Fin 4 → ℂ)) : Tf l (x + y) = Tf l x + Tf l y := by
  refine Prod.ext ?_ ?_
  · funext k
    simp only [Tf, Tx_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, EE_add]
    fin_cases k <;> rfl
  · funext k
    simp only [Tf, Tx_add, Prod.snd_add, Pi.add_apply, map_add, hp_add]; ring

lemma Tf_smul (l : Fin 4 → ℂ) (r : ℝ) (x : HP × (Fin 4 → ℂ)) : Tf l (r • x) = r • Tf l x := by
  refine Prod.ext ?_ ?_
  · funext k
    simp only [Tf, Tx_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, EE_smul]
    fin_cases k <;> simp
  · funext k
    simp only [Tf, Tx_smul, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hp_smul]; ring

lemma Tx_lsmul {w : ℂ} (hw : conj w * w = 1) (h2 : conj w * conj w = w) (l : Fin 4 → ℂ) (x : HP × (Fin 4 → ℂ)) :
    Tx (w • l) x = w • Tx l x := by
  have : hp (w • l) x.2 = conj w * hp l x.2 := by simp only [hp, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  rw [Tx, this, EE_lsmul hw h2, Tx]

lemma Tf_lsmul {w : ℂ} (hw : conj w * w = 1) (h2 : conj w * conj w = w) (l : Fin 4 → ℂ) (x : HP × (Fin 4 → ℂ)) :
    Tf (w • l) x = bw w (Tf l x) := by
  have h3 : hp (w • l) x.2 = conj w * hp l x.2 := by simp only [hp, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  rw [bw_apply]
  refine Prod.ext ?_ ?_
  · funext k
    simp only [Tf, Tx_lsmul hw h2, Pi.smul_apply, smul_eq_mul, map_mul, EE_lsmul hw h2]
    fin_cases k <;> simp
  · funext k
    simp only [Tf, Tx_lsmul hw h2, Pi.smul_apply, smul_eq_mul, map_mul, hn_smul hw, h3]
    linear_combination (- l k * hp l x.2 + conj (Tx l x 3) * l k) * hw

lemma Tf_inj {l : Fin 4 → ℂ} (hl : l ≠ 0) {x : HP × (Fin 4 → ℂ)} (h : Tf l x = 0) : x = 0 := by
  have hN := hn_ne hl
  have h1 := fun k => congrFun (congrArg Prod.fst h) k
  have h2 := fun k => congrFun (congrArg Prod.snd h) k
  obtain ⟨a1, x0⟩ := EE_inj hl (A := x.1.1) (q := conj (Tx l x 0)) (by
    funext k; fin_cases k
    · exact h1 0
    · exact h1 1
    · exact h1 2
    · exact h1 3)
  obtain ⟨a2, x1⟩ := EE_inj hl (A := x.1.2.1) (q := conj (Tx l x 1)) (by
    funext k; fin_cases k
    · exact h1 4
    · exact h1 5
    · exact h1 6
    · exact h1 7)
  have x2 : Tx l x 2 = 0 := h1 8
  have h2' : ∀ k, hn l * x.2 k - l k * hp l x.2 + conj (Tx l x 3) * l k = 0 := h2
  have x3 : conj (Tx l x 3) = 0 := by
    have : conj (Tx l x 3) * hn l = 0 := by
      have a := h2' 0
      have b := h2' 1
      have c := h2' 2
      have d := h2' 3
      simp only [hn, hp] at a b c d ⊢
      linear_combination conj (l 0) * a + conj (l 1) * b + conj (l 2) * c + conj (l 3) * d
    exact (mul_eq_zero.1 this).resolve_right hN
  obtain ⟨a3, hq⟩ := EE_inj hl (A := x.1.2.2) (q := hp l x.2) (by
    funext k; fin_cases k
    · exact (map_eq_zero _).1 x0
    · exact (map_eq_zero _).1 x1
    · exact x2
    · exact (map_eq_zero _).1 x3)
  refine Prod.ext (Prod.ext a1 (Prod.ext a2 a3)) (funext fun k => ?_)
  have := h2' k
  rw [hq, x3, mul_zero, sub_zero, zero_mul, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hN

lemma Am_cont {X : Type*} [TopologicalSpace X] {l : X → Fin 4 → ℂ} {A : X → HA} (hl : Continuous l) (hA : Continuous A) :
    Continuous fun x => Am (l x) (A x) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [Am, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

lemma hp_cont {X : Type*} [TopologicalSpace X] {l m : X → Fin 4 → ℂ} (hl : Continuous l) (hm : Continuous m) :
    Continuous fun x => hp (l x) (m x) := by unfold hp; fun_prop
lemma hn_cont {X : Type*} [TopologicalSpace X] {l : X → Fin 4 → ℂ} (hl : Continuous l) :
    Continuous fun x => hn (l x) := by unfold hn; fun_prop

lemma EE_cont {X : Type*} [TopologicalSpace X] {l : X → Fin 4 → ℂ} {A : X → HA} {q : X → ℂ} (hl : Continuous l)
    (hA : Continuous A) (hq : Continuous q) : Continuous fun x => EE (l x) (A x) (q x) := by
  have h1 := Am_cont hl hA
  have h2 := hp_cont hl h1
  have h3 := hn_cont hl
  refine continuous_pi fun k => ?_
  have h4 : Continuous fun x => Jm (l x) k := by
    fin_cases k <;> simp only [Jm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  unfold EE Sm
  fun_prop

lemma Tx_cont {X : Type*} [TopologicalSpace X] {l : X → Fin 4 → ℂ} {x : X → HP × (Fin 4 → ℂ)} (hl : Continuous l)
    (hx : Continuous x) : Continuous fun y => Tx (l y) (x y) := by
  unfold Tx
  exact EE_cont hl (by fun_prop) (hp_cont hl (by fun_prop))

lemma Tf_cont {X : Type*} [TopologicalSpace X] {l : X → Fin 4 → ℂ} {x : X → HP × (Fin 4 → ℂ)} (hl : Continuous l)
    (hx : Continuous x) : Continuous fun y => Tf (l y) (x y) := by
  have h1 := Tx_cont hl hx
  have h2 := hp_cont hl (continuous_snd.comp hx)
  have h3 := hn_cont hl
  have h4 := EE_cont hl (A := fun y => (x y).1.1) (by fun_prop) (q := fun y => conj (Tx (l y) (x y) 0)) (by fun_prop)
  have h5 := EE_cont hl (A := fun y => (x y).1.2.1) (by fun_prop) (q := fun y => conj (Tx (l y) (x y) 1)) (by fun_prop)
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · exact (continuous_apply 0).comp h4
    · exact (continuous_apply 1).comp h4
    · exact (continuous_apply 2).comp h4
    · exact (continuous_apply 3).comp h4
    · exact (continuous_apply 0).comp h5
    · exact (continuous_apply 1).comp h5
    · exact (continuous_apply 2).comp h5
    · exact (continuous_apply 3).comp h5
    · exact (continuous_apply 2).comp h1
  · refine continuous_pi fun k => ?_
    simp only [Function.comp_def] at h2
    fun_prop

theorem exists_TData {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hP : Module.finrank ℝ P = 16) {w : ℂ} (hw : w ^ 3 = 1) : Nonempty (TData P w) := by
  have hcw : conj w * w = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_w hw]; norm_num
  have hcw2 : conj w * conj w = w := by
    linear_combination (conj w * conj w) * (-hw) + (conj w * w * w + w) * hcw
  let e : P ≃ₗ[ℝ] (HA × HA × ℂ × ℂ) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_prod, hP, Module.finrank_self, Complex.finrank_real_complex])
  let e' : P ≃L[ℝ] (HA × HA × ℂ × ℂ) := e.toContinuousLinearEquiv
  let ψ : P → ℝ → HP := fun x r => ((e' x).1, (e' x).2.1, (r, 0, (e' x).2.2))
  have hadd : ∀ x y r s, ψ (x + y) (r + s) = ψ x r + ψ y s := by
    intro x y r s; simp only [ψ, map_add]; ext <;> simp
  have hsm : ∀ (t : ℝ) x r, ψ (t • x) (t * r) = t • ψ x r := by
    intro t x r; simp only [ψ, map_smul]; ext <;> simp
  refine ⟨{ T := fun l x => Tf l (ψ x.1 0, x.2)
            c := fun l => Tf l (ψ 0 1, 0)
            contT := ?_
            contc := Tf_cont continuous_id continuous_const
            add := ?_
            smul := ?_
            equiT := fun l x => Tf_lsmul hcw hcw2 l _
            equic := fun l => Tf_lsmul hcw hcw2 l _
            inj := ?_ }⟩
  · refine Tf_cont (l := fun p : (Fin 4 → ℂ) × (P × (Fin 4 → ℂ)) => p.1) continuous_fst ?_
    simp only [ψ]; fun_prop
  · intro l x y
    rw [← Tf_add]
    have := hadd x.1 y.1 0 0
    rw [add_zero] at this
    rw [Prod.fst_add, this]; rfl
  · intro l r x
    rw [← Tf_smul]
    have := hsm r x.1 0
    rw [mul_zero] at this
    rw [Prod.smul_fst, this]; rfl
  · intro l hl x r h
    rw [← Tf_smul, ← Tf_add] at h
    have h1 := Tf_inj hl h
    have h2 := congrArg Prod.fst h1
    have h3 : ψ x.1 0 + r • ψ 0 1 = ψ x.1 r := by
      rw [← hsm, ← hadd]; simp
    have h4 : ψ x.1 r = 0 := h3.symm.trans h2
    have q1 : (e' x.1).1 = 0 := congrArg (fun z : HP => z.1) h4
    have q2 : (e' x.1).2.1 = 0 := congrArg (fun z : HP => z.2.1) h4
    have q3 : (e' x.1).2.2 = 0 := congrArg (fun z : HP => z.2.2.2.2) h4
    have h5 : e' x.1 = 0 := Prod.ext q1 (Prod.ext q2 q3)
    have h6 : x.2 + r • (0 : Fin 4 → ℂ) = 0 := congrArg Prod.snd h1
    refine ⟨Prod.ext ((e'.map_eq_zero_iff).1 h5) (by simpa using h6), congrArg (fun z => z.2.2.1) h4⟩

end M5
end OMAX

/-! ### M6a -/
open MeasureTheory Set Topology

namespace OMAX
section Center
open CliffordAlgebra

variable {n : ℕ}
abbrev Ex (n : ℕ) := CliffordAlgebra (0 : QuadraticForm ℝ (Fin n → ℝ))

noncomputable def ei (i : Fin n) : Fin n → ℝ := Pi.single i 1
def di (i : Fin n) : Module.Dual ℝ (Fin n → ℝ) := LinearMap.proj i

lemma di_ei (i j : Fin n) : di i (ei j) = if j = i then 1 else 0 := by
  simp [di, ei, Pi.single_apply, eq_comm]

noncomputable def Pp (i : Fin n) : Ex n →ₗ[ℝ] Ex n := (contractLeft (di i)).comp (LinearMap.mulLeft ℝ (ι _ (ei i)))

lemma Pp_apply (i : Fin n) (x : Ex n) : Pp i x = contractLeft (di i) (ι _ (ei i) * x) := rfl

lemma Pp_self (i : Fin n) (x : Ex n) : Pp i (ι _ (ei i) * x) = 0 := by
  rw [Pp_apply, ← mul_assoc, ι_sq_scalar]; simp

lemma Pp_ne {i j : Fin n} (h : j ≠ i) (x : Ex n) : Pp i (ι _ (ei j) * x) = ι _ (ei j) * Pp i x := by
  have h1 : ι (0 : QuadraticForm ℝ (Fin n → ℝ)) (ei i) * ι _ (ei j) = - (ι _ (ei j) * ι _ (ei i)) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap]; simp [QuadraticMap.polar]
  rw [Pp_apply, ← mul_assoc, h1, neg_mul, map_neg, mul_assoc, contractLeft_ι_mul, di_ei, if_neg h, Pp_apply]
  simp

lemma Pp_alg (i : Fin n) (r : ℝ) : Pp i (algebraMap ℝ _ r) = algebraMap ℝ _ r := by
  rw [Pp_apply, contractLeft_mul_algebraMap, contractLeft_ι, di_ei, if_pos rfl, map_one, one_mul]

lemma Pp_fix {i : Fin n} {x : Ex n} (h : contractLeft (di i) x = 0) : Pp i x = x := by
  rw [Pp_apply, contractLeft_ι_mul, h, di_ei, if_pos rfl]; simp

noncomputable def FF (l : List (Fin n)) : Ex n →ₗ[ℝ] Ex n := l.foldr (fun i f => (Pp i).comp f) LinearMap.id

lemma FF_cons (i : Fin n) (l : List (Fin n)) (x : Ex n) : FF (i :: l) x = Pp i (FF l x) := rfl

lemma FF_mul (l : List (Fin n)) (j : Fin n) (x : Ex n) :
    FF l (ι _ (ei j) * x) = if j ∈ l then 0 else ι _ (ei j) * FF l x := by
  induction l with
  | nil => simp [FF]
  | cons i l ih =>
    rw [FF_cons, ih, FF_cons]
    by_cases h : j ∈ l
    · simp [h]
    · by_cases h2 : j = i
      · subst h2; simp [h, Pp_self]
      · simp [h, h2, Pp_ne h2]

lemma FF_scalar (x : Ex n) : ∃ r : ℝ, FF (List.finRange n) x = algebraMap ℝ _ r := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine ⟨r, ?_⟩
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons i l ih => rw [FF_cons, ih, Pp_alg]
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
  | ι_mul x m _ =>
    refine ⟨0, ?_⟩
    have hm : m = ∑ j, m j • ei j := by
      funext k; simp [ei, Finset.sum_apply, Pi.single_apply]
    rw [hm, map_sum, Finset.sum_mul, map_sum, map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, FF_mul, if_pos (List.mem_finRange j), smul_zero]

lemma FF_fix {x : Ex n} (h : ∀ i, contractLeft (di i) x = 0) (l : List (Fin n)) : FF l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [FF_cons, ih, Pp_fix (h i)]

lemma scalar_of_contract {Q : QuadraticForm ℝ (Fin n → ℝ)} {c : CliffordAlgebra Q}
    (h : ∀ i, contractLeft (di i) c = 0) : ∃ r : ℝ, c = algebraMap ℝ _ r := by
  have hB : (QuadraticMap.associated (-Q) : LinearMap.BilinForm ℝ (Fin n → ℝ)).toQuadraticMap = 0 - Q :=
    changeForm.associated_neg_proof
  have h2 : ∀ i, contractLeft (di i) (changeForm hB c) = 0 := by
    intro i; rw [← changeForm_contractLeft, h i, map_zero]
  obtain ⟨r, hr⟩ := FF_scalar (changeForm hB c)
  rw [FF_fix h2] at hr
  refine ⟨r, ?_⟩
  have h3 := changeForm_changeForm hB (changeForm.neg_proof hB) c
  have h4 : changeForm (changeForm.neg_proof hB) (changeForm hB c) = c := (changeFormEquiv hB).symm_apply_apply c
  rw [← h4, hr, changeForm_algebraMap]

lemma comm_contract {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) (v : M) (c : CliffordAlgebra Q) :
    ι Q v * c - involute c * ι Q v = contractLeft (Q.polarBilin v) c := by
  induction c using CliffordAlgebra.left_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; noncomm_ring
  | ι_mul x m hx =>
    rw [contractLeft_ι_mul, ← hx, map_mul, involute_ι]
    have h1 : ι Q v * ι Q m = algebraMap ℝ _ (Q.polarBilin v m) - ι Q m * ι Q v := by
      rw [eq_sub_iff_add_eq, ι_mul_ι_add_swap]; rfl
    rw [← mul_assoc, h1, Algebra.smul_def]; noncomm_ring

end Center

open OMA.S_mo_359188 in
/-- an even element commuting with all vectors is a scalar -/
lemma center9 {c : CliffordAlgebra Q} (he : CliffordAlgebra.involute c = c)
    (hc : ∀ v, CliffordAlgebra.ι Q v * c = c * CliffordAlgebra.ι Q v) : ∃ r : ℝ, c = algebraMap ℝ _ r := by
  refine scalar_of_contract fun i => ?_
  have h := comm_contract Q (ei i) c
  rw [he, hc, sub_self] at h
  have h2 : Q.polarBilin (ei i) = (2:ℝ) • di i := by
    ext j
    simp [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply, di, ei, Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul]
    rcases eq_or_ne i j with rfl | h3
    · norm_num
    · simp [h3, h3.symm]
  rw [h2, map_smul, LinearMap.smul_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero

end OMAX

/-! ### M6b -/
open MeasureTheory Set Topology

namespace OMAX
section Octo
open OMA.S_mo_359188 Quaternion
open scoped Quaternion

def oc (x : Oct) : Oct := (star x.1, -x.2)
noncomputable def ip (x y : Oct) : ℝ := x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK +
  (x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK)
noncomputable def o1 : Oct := (1, 0)

lemma oct_ext {x y : Oct} (h1 : x.1.re = y.1.re) (h2 : x.1.imI = y.1.imI) (h3 : x.1.imJ = y.1.imJ) (h4 : x.1.imK = y.1.imK)
    (h5 : x.2.re = y.2.re) (h6 : x.2.imI = y.2.imI) (h7 : x.2.imJ = y.2.imJ) (h8 : x.2.imK = y.2.imK) : x = y :=
  Prod.ext (QuaternionAlgebra.ext h1 h2 h3 h4) (QuaternionAlgebra.ext h5 h6 h7 h8)

lemma mul_oc_left (y p : Oct) : octMul y (octMul (oc y) p) = ip y y • p := by
  apply oct_ext <;> simp [octMul, oc, ip] <;> ring
lemma oc_mul_left (y p : Oct) : octMul (oc y) (octMul y p) = ip y y • p := by
  apply oct_ext <;> simp [octMul, oc, ip] <;> ring
lemma mul_oc_right (y p : Oct) : octMul (octMul p (oc y)) y = ip y y • p := by
  apply oct_ext <;> simp [octMul, oc, ip] <;> ring
lemma oc_mul (x y : Oct) : oc (octMul x y) = octMul (oc y) (oc x) := by
  apply oct_ext <;> simp [octMul, oc] <;> ring
lemma oc_oc (x : Oct) : oc (oc x) = x := by
  apply oct_ext <;> simp [oc]
lemma mul_add' (x y z : Oct) : octMul x (y + z) = octMul x y + octMul x z := by
  apply oct_ext <;> simp [octMul] <;> ring
lemma add_mul' (x y z : Oct) : octMul (x + y) z = octMul x z + octMul y z := by
  apply oct_ext <;> simp [octMul] <;> ring
lemma smul_mul' (r : ℝ) (x y : Oct) : octMul (r • x) y = r • octMul x y := by
  apply oct_ext <;> simp [octMul] <;> ring
lemma mul_smul' (r : ℝ) (x y : Oct) : octMul x (r • y) = r • octMul x y := by
  apply oct_ext <;> simp [octMul] <;> ring
lemma ip_mul (x y : Oct) : ip (octMul x y) (octMul x y) = ip x x * ip y y := by
  simp [octMul, ip]; ring
lemma ip_mul_left (x y z : Oct) : ip (octMul x y) z = ip y (octMul (oc x) z) := by
  simp [octMul, ip, oc]; ring
lemma ip_mul_right (x y z : Oct) : ip (octMul x y) z = ip x (octMul z (oc y)) := by
  simp [octMul, ip, oc]; ring
lemma ip_comm (x y : Oct) : ip x y = ip y x := by simp only [ip]; ring
lemma ip_oc (x y : Oct) : ip (oc x) (oc y) = ip x y := by simp [ip, oc]
lemma mul_o1 (x : Oct) : octMul x o1 = x := by apply oct_ext <;> simp [octMul, o1]
lemma o1_mul (x : Oct) : octMul o1 x = x := by apply oct_ext <;> simp [octMul, o1]
lemma oc_o1 : oc o1 = o1 := by apply oct_ext <;> simp [oc, o1]
lemma ip_o1 (x : Oct) : ip x o1 = x.1.re := by simp [ip, o1]
lemma oc_add (x y : Oct) : oc (x + y) = oc x + oc y := by apply oct_ext <;> simp [oc] <;> ring
lemma oc_smul (r : ℝ) (y : Oct) : oc (r • y) = r • oc y := by apply oct_ext <;> simp [oc]
lemma oc_neg (y : Oct) : oc (-y) = - oc y := by apply oct_ext <;> simp [oc]
lemma mul_neg' (x y : Oct) : octMul x (-y) = - octMul x y := by apply oct_ext <;> simp [octMul] <;> ring
lemma neg_mul' (x y : Oct) : octMul (-x) y = - octMul x y := by apply oct_ext <;> simp [octMul] <;> ring
lemma oc_im {x : Oct} (h : ip x o1 = 0) : oc x = -x := by
  rw [ip_o1] at h; apply oct_ext <;> simp [oc, h]
lemma ip_add_left (x y z : Oct) : ip (x + y) z = ip x z + ip y z := by simp [ip]; ring
lemma ip_smul_left (r : ℝ) (x z : Oct) : ip (r • x) z = r * ip x z := by simp [ip]; ring
lemma ip_neg_left (x z : Oct) : ip (-x) z = - ip x z := by simp [ip]; ring
lemma ip_add_right (x y z : Oct) : ip z (x + y) = ip z x + ip z y := by simp [ip]; ring
lemma ip_smul_right (r : ℝ) (x z : Oct) : ip z (r • x) = r * ip z x := by simp [ip]; ring
lemma ip_neg_right (x z : Oct) : ip z (-x) = - ip z x := by simp [ip]; ring
lemma ip_self_nonneg (x : Oct) : 0 ≤ ip x x := by
  unfold ip
  nlinarith [mul_self_nonneg x.1.re, mul_self_nonneg x.1.imI, mul_self_nonneg x.1.imJ, mul_self_nonneg x.1.imK,
      mul_self_nonneg x.2.re, mul_self_nonneg x.2.imI, mul_self_nonneg x.2.imJ, mul_self_nonneg x.2.imK]
lemma ip_self_eq {x : Oct} (h : ip x x = 0) : x = 0 := by
  unfold ip at h
  apply oct_ext <;> simp only [Prod.fst_zero, Prod.snd_zero, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;>
    refine mul_self_eq_zero.1 (le_antisymm ?_ (mul_self_nonneg _)) <;>
    nlinarith [mul_self_nonneg x.1.re, mul_self_nonneg x.1.imI, mul_self_nonneg x.1.imJ, mul_self_nonneg x.1.imK,
      mul_self_nonneg x.2.re, mul_self_nonneg x.2.imI, mul_self_nonneg x.2.imJ, mul_self_nonneg x.2.imK]

/-- vectors of R^9 -/
def vv (r : ℝ) (x : Oct) : V := ![r, x.1.re, x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK]
def oo (v : V) : Oct := (⟨v 1, v 2, v 3, v 4⟩, ⟨v 5, v 6, v 7, v 8⟩)
lemma vv_oo (v : V) : vv (v 0) (oo v) = v := by
  funext i; fin_cases i <;> rfl
lemma vv_0 (r : ℝ) (x : Oct) : vv r x 0 = r := rfl
lemma oo_vv (r : ℝ) (x : Oct) : oo (vv r x) = x := by apply oct_ext <;> rfl
lemma vec_eq (r : ℝ) (x : Oct) : vec r x = CliffordAlgebra.ι Q (vv r x) := rfl
lemma vv_add (r s : ℝ) (x y : Oct) : vv r x + vv s y = vv (r + s) (x + y) := by
  funext i; fin_cases i <;> simp [vv]
lemma vv_smul (r s : ℝ) (x : Oct) : s • vv r x = vv (s * r) (s • x) := by
  funext i; fin_cases i <;> simp [vv]

noncomputable def bb (v u : V) : ℝ := v 0 * u 0 + ip (oo v) (oo u)
lemma bb_vv (r s : ℝ) (x y : Oct) : bb (vv r x) (vv s y) = r * s + ip x y := by simp [bb, oo_vv, vv_0]
lemma Q_eq (v : V) : Q v = bb v v := by
  simp [Q, QuadraticMap.weightedSumSquares_apply, bb, ip, oo, Fin.sum_univ_succ]; ring_nf
lemma polar_eq (v u : V) : QuadraticMap.polar Q v u = 2 * bb v u := by
  simp only [QuadraticMap.polar, Q_eq, bb, ip, oo, Pi.add_apply]; ring

/-- reflection-type action of a vector -/
noncomputable def Rf (v u : V) : V := (2 * bb v u) • v - u

lemma iota_conj {v : V} (hv : bb v v = 1) (u : V) :
    CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v = CliffordAlgebra.ι Q (Rf v u) := by
  have h1 : CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v = algebraMap ℝ _ (2 * bb v u) - CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u := by
    rw [eq_sub_iff_add_eq, CliffordAlgebra.ι_mul_ι_add_swap, ← polar_eq, QuadraticMap.polar_comm]
  have h2 : CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v = 1 := by rw [CliffordAlgebra.ι_sq_scalar, Q_eq, hv, map_one]
  rw [mul_assoc, h1, mul_sub, ← mul_assoc, h2, one_mul, Rf, map_sub, map_smul, Algebra.smul_def, Algebra.commutes]

/-! the spin representation -/
abbrev Sp := Oct × Oct

noncomputable def gam : V →ₗ[ℝ] Sp →ₗ[ℝ] Sp :=
  LinearMap.mk₂ ℝ (fun v s => (v 0 • s.1 + octMul (oo v) s.2, octMul (oc (oo v)) s.1 - v 0 • s.2))
    (by
      intro v w s
      have : oo (v + w) = oo v + oo w := by apply oct_ext <;> rfl
      simp only [this, add_mul', oc_add, Pi.add_apply, add_smul]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel)
    (by
      intro c v s
      have : oo (c • v) = c • oo v := by apply oct_ext <;> rfl
      simp only [this, smul_mul', oc_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub])
    (by
      intro v s t
      simp only [mul_add', Prod.fst_add, Prod.snd_add, smul_add]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel)
    (by
      intro c v s
      simp only [mul_smul', Prod.smul_fst, Prod.smul_snd]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub, smul_comm c])

lemma gam_vv (r : ℝ) (y : Oct) (s : Sp) : gam (vv r y) s = (r • s.1 + octMul y s.2, octMul (oc y) s.1 - r • s.2) := by
  show (vv r y 0 • s.1 + octMul (oo (vv r y)) s.2, octMul (oc (oo (vv r y))) s.1 - vv r y 0 • s.2) = _
  rw [vv_0, oo_vv]

lemma gam_sq (v : V) (s : Sp) : gam v (gam v s) = Q v • s := by
  rw [← vv_oo v, gam_vv, gam_vv, Q_eq, bb_vv]
  refine Prod.ext ?_ ?_
  · simp only [smul_add, mul_smul', Prod.smul_fst, sub_eq_add_neg, mul_add', mul_neg', mul_oc_left, add_smul, mul_smul, Prod.fst_add]; abel
  · simp only [smul_sub, mul_smul', Prod.smul_snd, sub_eq_add_neg, mul_add', mul_neg', oc_mul_left, add_smul, mul_smul, smul_add, smul_neg, Prod.snd_add]; abel

noncomputable def gamC : V →ₗ[ℝ] (Sp →L[ℝ] Sp) :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Sp) (F' := Sp)).toLinearMap.comp gam

lemma gamC_apply (v : V) (s : Sp) : gamC v s = gam v s := rfl

noncomputable def rho : CliffordAlgebra Q →ₐ[ℝ] (Sp →L[ℝ] Sp) :=
  CliffordAlgebra.lift Q ⟨gamC, by
    intro v
    refine ContinuousLinearMap.ext fun s => ?_
    show gam v (gam v s) = _
    rw [gam_sq]; rfl⟩

lemma rho_iota (v : V) : rho (CliffordAlgebra.ι Q v) = gamC v := CliffordAlgebra.lift_ι_apply _ _ _

lemma rho_vec (r : ℝ) (y : Oct) (s : Sp) : rho (CliffordAlgebra.ι Q (vv r y)) s = (r • s.1 + octMul y s.2, octMul (oc y) s.1 - r • s.2) := by
  rw [rho_iota, gamC_apply, gam_vv]

noncomputable def psi : Sp := (o1, 0)

end Octo
end OMAX

/-! ### M6c -/
open MeasureTheory Set Topology

namespace OMAX
section Spin
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

noncomputable instance topCl : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ _
instance modCl : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩
instance addCl : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd ℝ _

lemma lin_cont {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul ℝ M]
    (f : CliffordAlgebra Q →ₗ[ℝ] M) : Continuous f := IsModuleTopology.continuous_of_linearMap f

lemma cont_iota_mul {X : Type*} [TopologicalSpace X] {v : X → V} {F : X → CliffordAlgebra Q} (hv : Continuous v)
    (hF : Continuous F) : Continuous fun x => ι Q (v x) * F x := by
  have h : ∀ x, ι Q (v x) * F x = ∑ i, v x i • (LinearMap.mulLeft ℝ (ι Q (Pi.single i 1)) (F x)) := by
    intro x
    conv_lhs => rw [show v x = ∑ i, v x i • (Pi.single i 1 : V) by
      funext k; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc]; rfl
  simp only [h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp hv).smul ((lin_cont _).comp hF)

lemma iota_sq {v : V} (hv : bb v v = 1) : ι Q v * ι Q v = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, Q_eq, hv, map_one]

lemma spin_mem {v w : V} (hv : bb v v = 1) (hw : bb w w = 1) : ι Q v * ι Q w ∈ spinGroup Q := by
  have hs : star (ι Q v * ι Q w) = ι Q w * ι Q v := by
    rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
  have h1 : ι Q v * ι Q w * (ι Q w * ι Q v) = 1 := by
    rw [mul_assoc, ← mul_assoc (ι Q w), iota_sq hw, one_mul, iota_sq hv]
  have h2 : ι Q w * ι Q v * (ι Q v * ι Q w) = 1 := by
    rw [mul_assoc, ← mul_assoc (ι Q v), iota_sq hv, one_mul, iota_sq hw]
  let uv : (CliffordAlgebra Q)ˣ := ⟨ι Q v, ι Q v, iota_sq hv, iota_sq hv⟩
  let uw : (CliffordAlgebra Q)ˣ := ⟨ι Q w, ι Q w, iota_sq hw, iota_sq hw⟩
  rw [spinGroup.mem_iff]
  refine ⟨⟨⟨uv * uw, ?_, rfl⟩, ?_⟩, ?_⟩
  · exact mul_mem (Subgroup.subset_closure ⟨v, rfl⟩) (Subgroup.subset_closure ⟨w, rfl⟩)
  · exact Unitary.mem_iff.2 ⟨by rw [hs]; exact h2, by rw [hs]; exact h1⟩
  · exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q v w

open Classical in
/-- product of two unit vectors -/
noncomputable def sp2 (v w : V) : Spin9 := if h : bb v v = 1 ∧ bb w w = 1 then ⟨_, spin_mem h.1 h.2⟩ else 1

lemma sp2_val {v w : V} (hv : bb v v = 1) (hw : bb w w = 1) : (sp2 v w).val = ι Q v * ι Q w := by
  rw [sp2, dif_pos ⟨hv, hw⟩]

lemma inv_val (g : Spin9) : (g⁻¹).val = star g.val := rfl

lemma sp2_inv {v w : V} (hv : bb v v = 1) (hw : bb w w = 1) : (sp2 v w)⁻¹ = sp2 w v := by
  apply Subtype.ext
  rw [inv_val, sp2_val hv hw, sp2_val hw hv, star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]

lemma sp2_self {v : V} (hv : bb v v = 1) : sp2 v v = 1 := by
  apply Subtype.ext; rw [sp2_val hv hv, iota_sq hv]; rfl

lemma sp2_mul_cont {X : Type*} [TopologicalSpace X] {v w : X → V} {F : X → Spin9} (hv : Continuous v)
    (hw : Continuous w) (hF : Continuous F) (hv1 : ∀ x, bb (v x) (v x) = 1) (hw1 : ∀ x, bb (w x) (w x) = 1) :
    Continuous fun x => sp2 (v x) (w x) * F x := by
  rw [continuous_induced_rng]
  have : (Subtype.val ∘ fun x => sp2 (v x) (w x) * F x) = fun x => ι Q (v x) * (ι Q (w x) * (F x).val) := by
    funext x
    show (sp2 (v x) (w x)).val * (F x).val = _
    rw [sp2_val (hv1 x) (hw1 x), mul_assoc]
  rw [this]
  exact cont_iota_mul hv (cont_iota_mul hw (continuous_subtype_val.comp hF))

lemma sp2_cont {X : Type*} [TopologicalSpace X] {v w : X → V} (hv : Continuous v)
    (hw : Continuous w) (hv1 : ∀ x, bb (v x) (v x) = 1) (hw1 : ∀ x, bb (w x) (w x) = 1) :
    Continuous fun x => sp2 (v x) (w x) := by
  simpa using sp2_mul_cont hv hw (F := fun _ => 1) continuous_const hv1 hw1

lemma mulLeft_cont (g : Spin9) : Continuous fun h : Spin9 => g * h := by
  rw [continuous_induced_rng]
  exact (lin_cont (LinearMap.mulLeft ℝ g.val)).comp continuous_subtype_val

/-! action on vectors -/
noncomputable def ev : CliffordAlgebra Q → V := fun c => vv (rho c psi).1.1.re (oc (rho c psi).2)

lemma ev_iota (v : V) : ev (ι Q v) = v := by
  conv_lhs => rw [← vv_oo v]
  have h : rho (ι Q (vv (v 0) (oo v))) psi = (v 0 • o1, oc (oo v)) := by
    rw [rho_vec]; simp only [psi]
    refine Prod.ext ?_ ?_
    · show v 0 • o1 + octMul _ 0 = _
      have : octMul (oo v) 0 = 0 := by simpa using mul_smul' 0 (oo v) 0
      rw [this, add_zero]
    · show octMul _ o1 - v 0 • (0 : Oct) = _
      rw [mul_o1, smul_zero, sub_zero]
  rw [ev, h]
  simp only [oc_oc]
  have : (v 0 • o1).1.re = v 0 := by simp [o1]
  rw [this, vv_oo]

lemma iota_inj {v w : V} (h : ι Q v = ι Q w) : v = w := by
  rw [← ev_iota v, h, ev_iota]

noncomputable def act (g : Spin9) (u : V) : V := ev (g.val * ι Q u * (g⁻¹).val)

lemma inv_mul_val (g : Spin9) : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
lemma mul_inv_val (g : Spin9) : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)

lemma act_spec (g : Spin9) (u : V) : ι Q (act g u) = g.val * ι Q u * (g⁻¹).val := by
  haveI : Invertible (2:ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := spinGroup.conjAct_smul_ι_mem_range_ι (Q := Q) (x := spinGroup.toUnits g) g.2 u
  have h : g.val * ι Q u * (g⁻¹).val = ι Q v := by rw [hv]; rfl
  rw [act, h, ev_iota]

lemma act_eq {g : Spin9} {u v : V} (h : g.val * ι Q u * (g⁻¹).val = ι Q v) : act g u = v := by
  rw [act, h, ev_iota]

lemma act_comm (g : Spin9) (u : V) : g.val * ι Q u = ι Q (act g u) * g.val := by
  rw [act_spec, mul_assoc, inv_mul_val, mul_one]

lemma act_one (u : V) : act 1 u = u := act_eq (by simp)
lemma act_mul (g h : Spin9) (u : V) : act (g * h) u = act g (act h u) := by
  apply act_eq
  rw [act_spec, act_spec, mul_inv_rev]
  show g.val * h.val * _ * ((h⁻¹).val * (g⁻¹).val) = _
  simp only [mul_assoc]
lemma act_add (g : Spin9) (u v : V) : act g (u + v) = act g u + act g v := by
  apply iota_inj; rw [map_add, act_spec, act_spec, act_spec, map_add]; noncomm_ring
lemma act_smul (g : Spin9) (r : ℝ) (v : V) : act g (r • v) = r • act g v := by
  apply iota_inj; rw [map_smul, act_spec, act_spec, map_smul]; simp
lemma act_inv (g : Spin9) (u : V) : act g⁻¹ (act g u) = u := by rw [← act_mul, inv_mul_cancel, act_one]
lemma act_inv' (g : Spin9) (u : V) : act g (act g⁻¹ u) = u := by rw [← act_mul, mul_inv_cancel, act_one]

lemma act_self (g : Spin9) (u : V) : bb (act g u) (act g u) = bb u u := by
  have h1 : ι Q (act g u) * ι Q (act g u) = algebraMap ℝ _ (bb u u) := by
    rw [act_spec]
    calc g.val * ι Q u * (g⁻¹).val * (g.val * ι Q u * (g⁻¹).val) = g.val * ι Q u * ((g⁻¹).val * g.val) * ι Q u * (g⁻¹).val := by noncomm_ring
      _ = g.val * (ι Q u * ι Q u) * (g⁻¹).val := by rw [inv_mul_val]; noncomm_ring
      _ = _ := by rw [CliffordAlgebra.ι_sq_scalar, Q_eq, ← Algebra.commutes, mul_assoc, mul_inv_val, mul_one]
  rw [CliffordAlgebra.ι_sq_scalar, Q_eq] at h1
  have h2 := congrArg (fun c => rho c psi) h1
  simp only [AlgHom.commutes] at h2
  have h3 := congrArg (fun s : Sp => s.1.1.re) h2
  have h4 : ∀ r : ℝ, (algebraMap ℝ (Sp →L[ℝ] Sp) r) psi = r • psi := fun r => rfl
  simp only [h4] at h3
  simpa [psi, o1] using h3

lemma bb_add_left (u v w : V) : bb (u + v) w = bb u w + bb v w := by simp only [bb, ip, oo, Pi.add_apply]; ring
lemma bb_add_right (u v w : V) : bb w (u + v) = bb w u + bb w v := by simp only [bb, ip, oo, Pi.add_apply]; ring
lemma bb_comm (u v : V) : bb u v = bb v u := by simp only [bb, ip, oo]; ring

lemma act_bb (g : Spin9) (u v : V) : bb (act g u) (act g v) = bb u v := by
  have h1 := act_self g (u + v)
  rw [act_add, bb_add_left, bb_add_right, bb_add_right, act_self, act_self, bb_add_left, bb_add_right, bb_add_right,
    bb_comm (act g v), bb_comm v u] at h1
  linarith

lemma act_sp2 {v w : V} (hv : bb v v = 1) (hw : bb w w = 1) (u : V) : act (sp2 v w) u = Rf v (Rf w u) := by
  apply act_eq
  rw [sp2_inv hv hw, sp2_val hv hw, sp2_val hw hv, ← iota_conj hv, ← iota_conj hw]; noncomm_ring

/-! continuity of the action -/
lemma rho_cont : Continuous fun g : Spin9 => rho g.val :=
  (lin_cont rho.toLinearMap).comp continuous_subtype_val
lemma star_cont : Continuous fun g : Spin9 => rho (g⁻¹).val := by
  have h : Continuous (star : CliffordAlgebra Q → CliffordAlgebra Q) := by
    have : (star : CliffordAlgebra Q → CliffordAlgebra Q) = CliffordAlgebra.reverse.comp (CliffordAlgebra.involute (Q := Q)).toLinearMap := by
      funext c; rw [CliffordAlgebra.star_def]; rfl
    rw [this]; exact lin_cont _
  exact (lin_cont rho.toLinearMap).comp (h.comp continuous_subtype_val)
lemma vv_cont : Continuous fun p : ℝ × Oct => vv p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [vv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · fun_prop
  · exact Quaternion.continuous_re.comp (by fun_prop)
  · exact Quaternion.continuous_imI.comp (by fun_prop)
  · exact Quaternion.continuous_imJ.comp (by fun_prop)
  · exact Quaternion.continuous_imK.comp (by fun_prop)
  · exact Quaternion.continuous_re.comp (by fun_prop)
  · exact Quaternion.continuous_imI.comp (by fun_prop)
  · exact Quaternion.continuous_imJ.comp (by fun_prop)
  · exact Quaternion.continuous_imK.comp (by fun_prop)
lemma oc_cont : Continuous oc := by unfold oc; fun_prop

lemma act_cont (u : V) : Continuous fun g : Spin9 => act g u := by
  have h : Continuous fun g : Spin9 => rho (g.val * ι Q u * (g⁻¹).val) psi := by
    simp only [map_mul]
    exact ((rho_cont.clm_comp continuous_const).clm_comp star_cont).clm_apply continuous_const
  unfold act ev
  exact vv_cont.comp ((Quaternion.continuous_re.comp (continuous_fst.comp (continuous_fst.comp h))).prodMk
    (oc_cont.comp (continuous_snd.comp h)))

end Spin
end OMAX

/-! ### M6d -/
open MeasureTheory Set Topology

namespace OMAX
section LiftsChar
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

noncomputable def e0 : V := vv 1 0
noncomputable def e1 : V := vv 0 o1

lemma rho_act (g : Spin9) (u : V) (s : Sp) : rho g.val (rho (ι Q u) s) = rho (ι Q (act g u)) (rho g.val s) := by
  have := congrArg (fun c => rho c s) (act_comm g u)
  simp only [map_mul] at this
  exact this

lemma oct_zero_mul (x : Oct) : octMul 0 x = 0 := by simpa using smul_mul' 0 0 x
lemma oct_mul_zero (x : Oct) : octMul x 0 = 0 := by simpa using mul_smul' 0 x 0
lemma oc_zero : oc 0 = 0 := by simpa using oc_smul 0 0

lemma rho0 (y p q : Oct) : rho (ι Q (vv 0 y)) (p, q) = (octMul y q, octMul (oc y) p) := by
  rw [rho_vec]; simp
lemma rho_e0 (p q : Oct) : rho (ι Q e0) (p, q) = (p, -q) := by
  rw [e0, rho_vec]; simp [oct_zero_mul, oc_zero]

lemma qex (a b c d : ℝ) : ∃ q : ℍ, q.re = a ∧ q.imI = b ∧ q.imJ = c ∧ q.imK = d := ⟨⟨a, b, c, d⟩, rfl, rfl, rfl, rfl⟩

lemma assoc_real {p : Oct} (h : ∀ x y, octMul x (octMul y p) = octMul (octMul x y) p) : p = p.1.re • o1 := by
  obtain ⟨i, i0, i1, i2, i3⟩ := qex 0 1 0 0
  obtain ⟨j, j0, j1, j2, j3⟩ := qex 0 0 1 0
  have h1 := h (i, 0) (j, 0)
  have a1 := congrArg (fun z : Oct => z.2.re) h1
  have a2 := congrArg (fun z : Oct => z.2.imI) h1
  have a3 := congrArg (fun z : Oct => z.2.imJ) h1
  have a4 := congrArg (fun z : Oct => z.2.imK) h1
  have h2 := h (0, 1) (i, 0)
  have h3 := h (0, 1) (j, 0)
  have b1 := congrArg (fun z : Oct => z.2.imJ) h2
  have b2 := congrArg (fun z : Oct => z.2.imK) h2
  have b3 := congrArg (fun z : Oct => z.2.imK) h3
  simp [octMul, i0, i1, i2, i3, j0, j1, j2, j3] at a1 a2 a3 a4 b1 b2 b3
  apply oct_ext <;> simp [o1] <;> linarith

lemma oc_eq (x : Oct) : oc x = (2 * ip x o1) • o1 - x := by
  rw [ip_o1]; apply oct_ext <;> simp [oc, o1] <;> ring

lemma psi_ne : psi ≠ 0 := by
  intro h
  have := congrArg (fun s : Sp => s.1.1.re) h
  simp [psi, o1] at this

lemma bb_e0 (v : V) : bb v e0 = v 0 := by
  have : oo e0 = 0 := oo_vv _ _
  rw [bb, this]; simp [e0, vv_0, ip]

lemma act_vv {g : Spin9} (h0 : act g e0 = e0) (r : ℝ) (x : Oct) : act g (vv r x) = vv r (oo (act g (vv 0 x))) := by
  have h1 : act g (vv 0 x) 0 = 0 := by
    have := act_bb g (vv 0 x) e0
    rw [h0, bb_e0, bb_e0, vv_0] at this; exact this
  have h2 : act g (vv 0 x) = vv 0 (oo (act g (vv 0 x))) := by
    conv_lhs => rw [← vv_oo (act g (vv 0 x)), h1]
  have h3 : vv r x = r • e0 + vv 0 x := by rw [e0, vv_smul, vv_add]; simp
  rw [h3, act_add, act_smul, h0, h2, oo_vv, e0, vv_smul, vv_add]; simp

/-- induced action on octonions -/
noncomputable def oa (g : Spin9) (x : Oct) : Oct := oo (act g (vv 0 x))

lemma act_oa {g : Spin9} (h0 : act g e0 = e0) (x : Oct) : act g (vv 0 x) = vv 0 (oa g x) := act_vv h0 0 x

lemma oa_ip {g : Spin9} (h0 : act g e0 = e0) (x y : Oct) : ip (oa g x) (oa g y) = ip x y := by
  have := act_bb g (vv 0 x) (vv 0 y)
  rw [act_oa h0, act_oa h0, bb_vv, bb_vv] at this
  linarith

lemma oo_add (v w : V) : oo (v + w) = oo v + oo w := by apply oct_ext <;> rfl
lemma oo_smul (c : ℝ) (v : V) : oo (c • v) = c • oo v := by apply oct_ext <;> rfl
lemma oa_add (g : Spin9) (x y : Oct) : oa g (x + y) = oa g x + oa g y := by
  rw [oa, oa, oa, ← oo_add, ← act_add, vv_add, add_zero]
lemma oa_smul (g : Spin9) (r : ℝ) (x : Oct) : oa g (r • x) = r • oa g x := by
  rw [oa, oa, ← oo_smul, ← act_smul, vv_smul, mul_zero]

lemma oa_oc {g : Spin9} (h0 : act g e0 = e0) (h1 : oa g o1 = o1) (x : Oct) : oa g (oc x) = oc (oa g x) := by
  have h2 : ip (oa g x) o1 = ip x o1 := by conv_lhs => rw [← h1, oa_ip h0]
  rw [oc_eq, oc_eq, h2, sub_eq_add_neg, sub_eq_add_neg, oa_add, oa_smul, h1, ← neg_one_smul ℝ x, oa_smul, neg_one_smul]

lemma fix_inv {g : Spin9} {u : V} (h : act g u = u) : act g⁻¹ u = u := by
  conv_lhs => rw [← h, act_inv]

lemma oa_o1 {g : Spin9} (h1 : act g e1 = e1) : oa g o1 = o1 := by
  show oo (act g e1) = o1; rw [h1]; exact oo_vv _ _

lemma oa_mul {g : Spin9} (h0 : act g e0 = e0) (h1 : act g e1 = e1) {p : ℝ} (hp : p ≠ 0) (hs : rho g.val psi = p • psi)
    (x y : Oct) : oa g (octMul x y) = octMul (oa g x) (oa g y) := by
  have ho := oa_o1 h1
  have k1 : rho g.val (octMul x y, 0) = p • (octMul (oa g x) (oa g y), 0) := by
    have : ((octMul x y, 0) : Sp) = rho (ι Q (vv 0 x)) (rho (ι Q (vv 0 (oc y))) psi) := by
      rw [psi, rho0, rho0, oc_oc, mul_o1, oct_mul_zero, oct_mul_zero]
    rw [this, rho_act, rho_act, hs, act_oa h0, act_oa h0, map_smul, map_smul, psi, rho0, rho0, oa_oc h0 ho, oc_oc, mul_o1,
      oct_mul_zero, oct_mul_zero]
  have k2 : rho g.val (octMul x y, 0) = p • (oa g (octMul x y), 0) := by
    have : ((octMul x y, 0) : Sp) = rho (ι Q e1) (rho (ι Q (vv 0 (oc (octMul x y)))) psi) := by
      rw [psi, rho0, e1, rho0, oc_oc, mul_o1, o1_mul, oct_mul_zero, oct_mul_zero]
    rw [this, rho_act, rho_act, hs, h1, act_oa h0, map_smul, map_smul, psi, rho0, e1, rho0, oa_oc h0 ho, oc_oc, mul_o1, o1_mul,
      oct_mul_zero, oct_mul_zero]
  have k3 := k2.symm.trans k1
  exact congrArg Prod.fst (smul_right_injective Sp hp k3)

lemma lifts_of {g : Spin9} (h0 : act g e0 = e0) (h1 : act g e1 = e1) {p : ℝ} (hp : p ≠ 0) (hs : rho g.val psi = p • psi) :
    g ∈ lifts := by
  let a : Oct ≃ₗ[ℝ] Oct :=
    { toFun := oa g
      invFun := oa g⁻¹
      map_add' := oa_add g
      map_smul' := oa_smul g
      left_inv := fun x => by
        show oo (act g⁻¹ (vv 0 (oa g x))) = x
        rw [← act_oa h0, act_inv, oo_vv]
      right_inv := fun x => by
        show oo (act g (vv 0 (oa g⁻¹ x))) = x
        rw [← act_oa (fix_inv h0), act_inv', oo_vv] }
  refine ⟨a, fun x y => oa_mul h0 h1 hp hs x y, fun r x => ?_⟩
  show g.val * ι Q (vv r x) * (g⁻¹).val = ι Q (vv r (oa g x))
  rw [← act_spec, act_vv h0]; rfl

lemma rho_inv (g : Spin9) (s : Sp) : rho (g⁻¹).val (rho g.val s) = s := by
  have := congrArg (fun c => rho c s) (inv_mul_val g)
  simp only [map_mul, map_one] at this
  exact this

lemma lifts_char {g : Spin9} (hg : g ∈ lifts) : act g e0 = e0 ∧ act g e1 = e1 ∧ ∃ p : ℝ, p ≠ 0 ∧ rho g.val psi = p • psi := by
  obtain ⟨a, hm, hr⟩ := hg
  have ha : ∀ r x, act g (vv r x) = vv r (a x) := fun r x => act_eq (hr r x)
  have h0 : act g e0 = e0 := by rw [e0, ha, map_zero]
  have hoa : ∀ x, oa g x = a x := fun x => by rw [oa, ha, oo_vv]
  have h1o : a o1 = o1 := by
    have := hm o1 (a.symm o1)
    rw [o1_mul, a.apply_symm_apply, mul_o1] at this
    exact this.symm
  have h1 : act g e1 = e1 := by rw [e1, ha, h1o]
  refine ⟨h0, h1, ?_⟩
  obtain ⟨⟨p, q⟩, hs⟩ : ∃ s, rho g.val psi = s := ⟨_, rfl⟩
  have hq : q = 0 := by
    have h2 := rho_act g e0 psi
    have h3 : rho (ι Q e0) psi = psi := by rw [psi, rho_e0, neg_zero]
    rw [h3, h0, hs, rho_e0] at h2
    have h4 : q = -q := congrArg Prod.snd h2
    have h5 : (2:ℝ) • q = 0 := by rw [two_smul]; nth_rewrite 2 [h4]; exact add_neg_cancel q
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  subst hq
  have has : ∀ x y, octMul x (octMul y p) = octMul (octMul x y) p := by
    intro x y
    have hx : oa g (a.symm x) = x := by rw [hoa, a.apply_symm_apply]
    have hy : oa g (a.symm (oc y)) = oc y := by rw [hoa, a.apply_symm_apply]
    set x' := a.symm x
    set y' := a.symm (oc y)
    have k1 : rho g.val (octMul x' (oc y'), 0) = (octMul x (octMul y p), 0) := by
      have : ((octMul x' (oc y'), 0) : Sp) = rho (ι Q (vv 0 x')) (rho (ι Q (vv 0 y')) psi) := by
        rw [psi, rho0, rho0, mul_o1, oct_mul_zero, oct_mul_zero]
      rw [this, rho_act, rho_act, hs, act_oa h0, act_oa h0, rho0, rho0, hx, hy, oc_oc, oct_mul_zero, oct_mul_zero]
    have k2 : rho g.val (octMul x' (oc y'), 0) = (octMul (octMul x y) p, 0) := by
      have : ((octMul x' (oc y'), 0) : Sp) = rho (ι Q e1) (rho (ι Q (vv 0 (octMul y' (oc x')))) psi) := by
        rw [psi, rho0, e1, rho0, oc_mul, oc_oc, mul_o1, o1_mul, oct_mul_zero, oct_mul_zero]
      have h5 : oa g (octMul y' (oc x')) = octMul (oc y) (oc x) := by
        rw [hoa, hm, ← hoa, ← hoa, oa_oc h0 (oa_o1 h1), hx, hy]
      rw [this, rho_act, rho_act, hs, h1, act_oa h0, h5, rho0, e1, rho0, oc_mul, oc_oc, oc_oc, o1_mul, oct_mul_zero, oct_mul_zero]
    exact congrArg Prod.fst (k1.symm.trans k2)
  have hp := assoc_real has
  refine ⟨p.1.re, ?_, ?_⟩
  · intro h
    rw [h, zero_smul] at hp
    have := rho_inv g psi
    rw [hs, hp] at this
    exact psi_ne (by rw [← this]; exact map_zero _)
  · rw [hs]; refine Prod.ext hp ?_
    show (0 : Oct) = _ • (0 : Oct)
    rw [smul_zero]

/-- the pointwise description of the subgroup -/
def Gh (g : Spin9) : Prop := act g e0 = e0 ∧ act g e1 = e1 ∧ ∃ p : ℝ, 0 < p ∧ rho g.val psi = p • psi

noncomputable def pf (g : Spin9) : ℝ := (rho g.val psi).1.1.re
lemma pf_eq {g : Spin9} {p : ℝ} (h : rho g.val psi = p • psi) : pf g = p := by
  rw [pf, h]; simp [psi, o1]
lemma pf_cont : Continuous pf :=
  Quaternion.continuous_re.comp (continuous_fst.comp (continuous_fst.comp (rho_cont.clm_apply continuous_const)))

lemma Gh.lifts {g : Spin9} (h : Gh g) : g ∈ lifts := by
  obtain ⟨h0, h1, p, hp, hs⟩ := h
  exact lifts_of h0 h1 hp.ne' hs

lemma one_lifts : (1 : Spin9) ∈ lifts := lifts_of (act_one _) (act_one _) one_ne_zero (by
  show rho (1 : CliffordAlgebra Q) psi = _; rw [map_one, one_smul]; rfl)

lemma Gh_of_G2 {g : Spin9} (hg : g ∈ G2) : Gh g := by
  obtain ⟨γ, hγ⟩ : JoinedIn lifts 1 g := hg
  have hgl : g ∈ lifts := by simpa using hγ 1
  obtain ⟨h0, h1, p, hp, hs⟩ := lifts_char hgl
  refine ⟨h0, h1, p, ?_, hs⟩
  have hc : Continuous fun t => pf (γ t) := pf_cont.comp γ.continuous
  by_contra hn
  have h2 : pf (γ 1) ≤ 0 := by rw [γ.target, pf_eq hs]; exact not_lt.1 hn
  have h3 : (0:ℝ) ≤ pf (γ 0) := by
    rw [γ.source, pf_eq (p := 1)]
    · exact zero_le_one
    · show rho (1 : CliffordAlgebra Q) psi = _; rw [map_one, one_smul]; rfl
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h2⟩ ⟨0, h3⟩
  obtain ⟨-, -, q, hq, hqs⟩ := lifts_char (hγ t)
  exact hq (by rw [← pf_eq hqs]; exact ht)

lemma mul_val (g h : Spin9) : (g * h).val = g.val * h.val := rfl

lemma Gh.mul {g h : Spin9} (hg : Gh g) (hh : Gh h) : Gh (g * h) := by
  obtain ⟨a0, a1, p, hp, hs⟩ := hg
  obtain ⟨b0, b1, q, hq, ht⟩ := hh
  refine ⟨by rw [act_mul, b0, a0], by rw [act_mul, b1, a1], q * p, mul_pos hq hp, ?_⟩
  rw [mul_val, map_mul]
  show rho g.val (rho h.val psi) = _
  rw [ht, map_smul, hs, mul_smul]

lemma Gh.inv {g : Spin9} (hg : Gh g) : Gh g⁻¹ := by
  obtain ⟨a0, a1, p, hp, hs⟩ := hg
  refine ⟨fix_inv a0, fix_inv a1, p⁻¹, inv_pos.2 hp, ?_⟩
  have := rho_inv g psi
  rw [hs, map_smul] at this
  rw [← this, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [this]

lemma lifts_mul {g h : Spin9} (hg : g ∈ lifts) (hh : h ∈ lifts) : g * h ∈ lifts := by
  obtain ⟨a0, a1, p, hp, hs⟩ := lifts_char hg
  obtain ⟨b0, b1, q, hq, ht⟩ := lifts_char hh
  refine lifts_of (by rw [act_mul, b0, a0]) (by rw [act_mul, b1, a1]) (mul_ne_zero hq hp) ?_
  rw [mul_val, map_mul]
  show rho g.val (rho h.val psi) = _
  rw [ht, map_smul, hs, mul_smul]

lemma joined_mul (c : Spin9) (hc : c ∈ lifts) {g h : Spin9} (hj : JoinedIn lifts g h) : JoinedIn lifts (c * g) (c * h) := by
  obtain ⟨γ, hγ⟩ := hj
  exact ⟨γ.map (mulLeft_cont c), fun t => lifts_mul hc (hγ t)⟩

lemma G2_mul {g h : Spin9} (hg : g ∈ G2) (hh : h ∈ G2) : g * h ∈ G2 := by
  have h1 : JoinedIn lifts 1 g := hg
  have h2 := joined_mul g (Gh_of_G2 hg).lifts (show JoinedIn lifts 1 h from hh)
  rw [mul_one] at h2
  exact h1.trans h2

lemma G2_inv {g : Spin9} (hg : g ∈ G2) : g⁻¹ ∈ G2 := by
  have h2 := joined_mul g⁻¹ (Gh_of_G2 hg).inv.lifts (show JoinedIn lifts 1 g from hg)
  rw [mul_one, inv_mul_cancel] at h2
  exact h2.symm

end LiftsChar
end OMAX

/-! ### M6e -/
open MeasureTheory Set Topology

namespace OMAX
section KK
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

lemma ip_cont {X : Type*} [TopologicalSpace X] {f g : X → Oct} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ip (f x) (g x) := by
  unfold ip
  have h1 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).1.re) := fun hh => Quaternion.continuous_re.comp (continuous_fst.comp hh)
  have h2 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).1.imI) := fun hh => Quaternion.continuous_imI.comp (continuous_fst.comp hh)
  have h3 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).1.imJ) := fun hh => Quaternion.continuous_imJ.comp (continuous_fst.comp hh)
  have h4 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).1.imK) := fun hh => Quaternion.continuous_imK.comp (continuous_fst.comp hh)
  have k1 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).2.re) := fun hh => Quaternion.continuous_re.comp (continuous_snd.comp hh)
  have k2 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).2.imI) := fun hh => Quaternion.continuous_imI.comp (continuous_snd.comp hh)
  have k3 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).2.imJ) := fun hh => Quaternion.continuous_imJ.comp (continuous_snd.comp hh)
  have k4 : ∀ {h : X → Oct}, Continuous h → Continuous (fun x => (h x).2.imK) := fun hh => Quaternion.continuous_imK.comp (continuous_snd.comp hh)
  exact ((((h1 hf).mul (h1 hg)).add ((h2 hf).mul (h2 hg))).add ((h3 hf).mul (h3 hg)) |>.add ((h4 hf).mul (h4 hg))).add
    ((((k1 hf).mul (k1 hg)).add ((k2 hf).mul (k2 hg))).add ((k3 hf).mul (k3 hg)) |>.add ((k4 hf).mul (k4 hg)))

lemma octMul_cont {X : Type*} [TopologicalSpace X] {f g : X → Oct} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => octMul (f x) (g x) := by
  unfold octMul; fun_prop

lemma iv_cont {X : Type*} [TopologicalSpace X] {f : X → Oct} (hf : Continuous f) : Continuous fun x => vv 0 (f x) :=
  vv_cont.comp (continuous_const.prodMk hf)

noncomputable def nz (x : Oct) : Oct := (√(ip x x))⁻¹ • x
lemma ip_pos {x : Oct} (h : x ≠ 0) : 0 < ip x x := lt_of_le_of_ne (ip_self_nonneg x) fun h2 => h (ip_self_eq h2.symm)
lemma nz_unit {x : Oct} (h : x ≠ 0) : ip (nz x) (nz x) = 1 := by
  have h1 := ip_pos h
  rw [nz, ip_smul_left, ip_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
lemma nz_of_unit {x : Oct} (h : ip x x = 1) : nz x = x := by rw [nz, h]; simp
lemma nz_cont {X : Type*} [TopologicalSpace X] {f : X → Oct} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    Continuous fun x => nz (f x) := by
  unfold nz
  exact ((Real.continuous_sqrt.comp (ip_cont hf hf)).inv₀ fun x => (Real.sqrt_pos.2 (ip_pos (h0 x))).ne').smul hf

lemma bb_iv (x y : Oct) : bb (vv 0 x) (vv 0 y) = ip x y := by rw [bb_vv]; ring

noncomputable def cK (a b d : Oct) : Oct := octMul (octMul b a) (oc d)
noncomputable def KK (a b d : Oct) : Spin9 := sp2 (vv 0 a) (vv 0 b) * sp2 (vv 0 (cK a b d)) (vv 0 d)

structure KD (a b d : Oct) : Prop where
  ua : ip a a = 1
  ub : ip b b = 1
  ud : ip d d = 1
  a1 : ip a o1 = 0
  b1 : ip b o1 = 0
  d1 : ip d o1 = 0
  dba : ip d (octMul b a) = 0

variable {a b d : Oct}
lemma KD.uc (h : KD a b d) : ip (cK a b d) (cK a b d) = 1 := by
  rw [cK, ip_mul, ip_mul, ip_oc, h.ua, h.ub, h.ud]; norm_num
lemma KD.c1 (h : KD a b d) : ip (cK a b d) o1 = 0 := by
  rw [cK, ip_mul_right, oc_oc, o1_mul, ip_comm, h.dba]

lemma Rf_perp {v u : V} (h : bb v u = 0) : Rf v u = -u := by rw [Rf, h]; simp
lemma Rf_neg (v u : V) : Rf v (-u) = - Rf v u := by
  have : bb v (-u) = - bb v u := by
    have h := bb_add_right u (-u) v
    rw [add_neg_cancel] at h
    have h0 : bb v 0 = 0 := by simpa using bb_add_right 0 0 v
    rw [h0] at h; linarith
  rw [Rf, Rf, this]; module
lemma Rf_self {v : V} (h : bb v v = 1) : Rf v v = v := by rw [Rf, h]; module

lemma KK_act (h : KD a b d) (u : V) : act (KK a b d) u = Rf (vv 0 a) (Rf (vv 0 b) (Rf (vv 0 (cK a b d)) (Rf (vv 0 d) u))) := by
  rw [KK, act_mul, act_sp2, act_sp2] <;> rw [bb_iv]
  exacts [h.uc, h.ud, h.ua, h.ub]

lemma KK_fix (h : KD a b d) {u : V} (h1 : bb (vv 0 a) u = 0) (h2 : bb (vv 0 b) u = 0) (h3 : bb (vv 0 (cK a b d)) u = 0)
    (h4 : bb (vv 0 d) u = 0) : act (KK a b d) u = u := by
  rw [KK_act h, Rf_perp h4, Rf_neg, Rf_perp h3, neg_neg, Rf_perp h2, Rf_neg, Rf_perp h1, neg_neg]

lemma bb_iv_e0 (x : Oct) : bb (vv 0 x) e0 = 0 := by rw [bb_e0, vv_0]
lemma bb_iv_e1 (x : Oct) : bb (vv 0 x) e1 = ip x o1 := bb_iv x o1

lemma KK_Gh (h : KD a b d) : Gh (KK a b d) := by
  refine ⟨?_, ?_, 1, one_pos, ?_⟩
  · exact KK_fix h (bb_iv_e0 _) (bb_iv_e0 _) (bb_iv_e0 _) (bb_iv_e0 _)
  · refine KK_fix h ?_ ?_ ?_ ?_ <;> rw [bb_iv_e1]
    exacts [h.a1, h.b1, h.c1, h.d1]
  · rw [KK, mul_val, sp2_val, sp2_val, map_mul, map_mul, map_mul]
    · show rho (ι Q (vv 0 a)) (rho (ι Q (vv 0 b)) (rho (ι Q (vv 0 (cK a b d))) (rho (ι Q (vv 0 d)) psi))) = _
      rw [psi, rho0, rho0, rho0, rho0, oct_mul_zero, oct_mul_zero, oct_mul_zero, oct_mul_zero, mul_o1, one_smul]
      refine Prod.ext ?_ rfl
      show octMul a (octMul (oc b) (octMul (cK a b d) (oc d))) = o1
      have e1 : octMul (cK a b d) (oc d) = - octMul b a := by
        have : oc d = -d := oc_im h.d1
        rw [cK]
        nth_rewrite 2 [this]
        rw [mul_neg', mul_oc_right, h.ud, one_smul]
      rw [e1, mul_neg', oc_mul_left, h.ub, one_smul, ← oc_im h.a1]
      have := mul_oc_left a o1
      rw [mul_o1, h.ua, one_smul] at this; exact this
    all_goals rw [bb_iv]
    exacts [h.uc, h.ud, h.ua, h.ub]

lemma KK_cont {X : Type*} [TopologicalSpace X] {a b d : X → Oct} (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (h : ∀ x, KD (a x) (b x) (d x)) : Continuous fun x => KK (a x) (b x) (d x) := by
  have hc : Continuous fun x => cK (a x) (b x) (d x) := octMul_cont (octMul_cont hb ha) (oc_cont.comp hd)
  refine sp2_mul_cont (iv_cont ha) (iv_cont hb) (sp2_cont (iv_cont hc) (iv_cont hd) ?_ ?_) ?_ ?_ <;> intro x <;> rw [bb_iv]
  exacts [(h x).uc, (h x).ud, (h x).ua, (h x).ub]

lemma mul_self_im {b : Oct} (h1 : ip b o1 = 0) (hu : ip b b = 1) : octMul b b = -o1 := by
  have := mul_oc_left b o1
  rw [mul_o1, oc_im h1, mul_neg', hu, one_smul] at this
  rw [← this, neg_neg]

lemma KK_self (h : KD b b d) : KK b b d = 1 := by
  have : cK b b d = d := by
    rw [cK, mul_self_im h.b1 h.ub, oc_im h.d1, neg_mul', mul_neg', o1_mul, neg_neg]
  rw [KK, this, sp2_self, sp2_self, one_mul]
  · rw [bb_iv, h.ud]
  · rw [bb_iv, h.ub]

lemma KK_G2 (h : KD a b d) (hab : 0 ≤ ip a b) : KK a b d ∈ G2 := by
  let f : I → Oct := fun t => (1 - (t:ℝ)) • b + (t:ℝ) • a
  have hf : Continuous f := by fun_prop
  have hf0 : ∀ t, f t ≠ 0 := by
    intro t h0
    have h1 : ip (f t) (f t) = 0 := by rw [h0]; simp [ip]
    simp only [f, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h.ua, h.ub, ip_comm b a] at h1
    have h2 : 0 ≤ (t:ℝ) * (1 - t) * ip a b := mul_nonneg (mul_nonneg t.2.1 (by linarith [t.2.2])) hab
    nlinarith [sq_nonneg ((t:ℝ) - 1/2)]
  have hd : ∀ t, KD (nz (f t)) b d := by
    intro t
    refine ⟨nz_unit (hf0 t), h.ub, h.ud, ?_, h.b1, h.d1, ?_⟩
    · simp only [nz, f, ip_add_left, ip_smul_left, h.a1, h.b1]; ring
    · simp only [nz, f, mul_add', mul_smul', ip_add_right, ip_smul_right, h.dba, mul_self_im h.b1 h.ub, ip_neg_right, h.d1]; ring
  have hc : Continuous fun t : I => KK (nz (f t)) b d := KK_cont (nz_cont hf hf0) continuous_const continuous_const hd
  refine ⟨⟨⟨_, hc⟩, ?_, ?_⟩, fun t => (KK_Gh (hd t)).lifts⟩
  · have : nz (f 0) = b := by simp only [f]; rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, nz_of_unit h.ub]
    show KK (nz (f 0)) b d = 1
    have h2 := hd 0
    rw [this] at h2 ⊢; exact KK_self h2
  · have : nz (f 1) = a := by simp only [f]; rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, nz_of_unit h.ua]
    show KK (nz (f 1)) b d = _
    rw [this]

lemma exists_perp (L : Fin 7 → Oct) : ∃ d, ip d d = 1 ∧ ∀ i, ip d (L i) = 0 := by
  let φ : Oct →ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun d i => ip d (L i)
      map_add' := fun x y => by funext i; exact ip_add_left _ _ _
      map_smul' := fun r x => by funext i; exact ip_smul_left _ _ _ }
  have hr : Module.finrank ℝ (Fin 7 → ℝ) < Module.finrank ℝ Oct := by
    rw [Module.finrank_prod, Quaternion.finrank_eq_four, Module.finrank_fin_fun]; norm_num
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hr (f := φ))
  refine ⟨nz d, nz_unit hd0, fun i => ?_⟩
  have : ip d (L i) = 0 := congrFun (LinearMap.mem_ker.1 hd) i
  rw [nz, ip_smul_left, this, mul_zero]

/-- midpoint vector -/
lemma exists_mid {x y : Oct} (hx : ip x x = 1) (hy : ip y y = 1) (L : Fin 6 → Oct) (h1 : ∀ i, ip x (L i) = 0) (h2 : ∀ i, ip y (L i) = 0) :
    ∃ a, ip a a = 1 ∧ (∀ i, ip a (L i) = 0) ∧ 0 ≤ ip a x ∧ (2 * ip a x) • a - x = y := by
  by_cases h : x + y = 0
  · obtain ⟨a, ha, haL⟩ := exists_perp (Fin.cons x L)
    have h3 : ip a x = 0 := haL 0
    refine ⟨a, ha, fun i => haL (Fin.succ i), h3.ge, ?_⟩
    rw [h3]; rw [eq_neg_of_add_eq_zero_right h]; simp
  · have hp := ip_pos h
    have hxy : ip (x + y) (x + y) = 2 * (1 + ip x y) := by
      rw [ip_add_left, ip_add_right, ip_add_right, hx, hy, ip_comm y x]; ring
    have hs := Real.mul_self_sqrt hp.le
    have hs0 := Real.sqrt_pos.2 hp
    refine ⟨nz (x + y), nz_unit h, fun i => ?_, ?_, ?_⟩
    · rw [nz, ip_smul_left, ip_add_left x y (L i), h1, h2]; ring
    · rw [nz, ip_smul_left, ip_add_left x y x, hx, ip_comm y x]
      exact mul_nonneg (inv_nonneg.2 hs0.le) (by nlinarith)
    · have : 2 * ip (nz (x + y)) x * (√(ip (x + y) (x + y)))⁻¹ = 1 := by
        rw [nz, ip_smul_left, ip_add_left x y x, hx, ip_comm y x]
        have h5 : 2 * (1 + ip x y) = √(ip (x + y) (x + y)) * √(ip (x + y) (x + y)) := by rw [hs, hxy]
        field_simp
        nlinarith
      nth_rewrite 2 [nz]
      rw [smul_smul, this, one_smul, add_sub_cancel_left]

/-- a move of x to y inside the group -/
lemma KK_move {x y : Oct} (h : KD a x d) (hda : ip d a = 0) (hdx : ip d x = 0) (hm : (2 * ip a x) • a - x = y) :
    act (KK a x d) (vv 0 x) = vv 0 y := by
  have hc : ip (cK a x d) x = 0 := by
    rw [cK, ip_mul_right, oc_oc, ip_mul_left, oc_mul_left, h.ub, one_smul, ip_comm, hda]
  rw [KK_act h, Rf_perp (v := vv 0 d) (u := vv 0 x) (by rw [bb_iv, hdx]), Rf_neg, Rf_perp (v := vv 0 (cK a x d)) (u := vv 0 x) (by rw [bb_iv, hc]), neg_neg, Rf_self (by rw [bb_iv, h.ub]), Rf, bb_iv, ← hm,
    vv_smul, sub_eq_add_neg, ← neg_one_smul ℝ (vv 0 x), vv_smul, vv_add]
  simp [sub_eq_add_neg]

end KK
end OMAX

/-! ### M6f -/
open MeasureTheory Set Topology

namespace OMAX
section G2char
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

def qI : ℍ := ⟨0, 1, 0, 0⟩
def qJ : ℍ := ⟨0, 0, 1, 0⟩
def qK : ℍ := ⟨0, 0, 0, 1⟩
@[simp] lemma qI0 : qI.re = 0 := rfl
@[simp] lemma qI1 : qI.imI = 1 := rfl
@[simp] lemma qI2 : qI.imJ = 0 := rfl
@[simp] lemma qI3 : qI.imK = 0 := rfl
@[simp] lemma qJ0 : qJ.re = 0 := rfl
@[simp] lemma qJ1 : qJ.imI = 0 := rfl
@[simp] lemma qJ2 : qJ.imJ = 1 := rfl
@[simp] lemma qJ3 : qJ.imK = 0 := rfl
@[simp] lemma qK0 : qK.re = 0 := rfl
@[simp] lemma qK1 : qK.imI = 0 := rfl
@[simp] lemma qK2 : qK.imJ = 0 := rfl
@[simp] lemma qK3 : qK.imK = 1 := rfl
noncomputable def oi : Oct := (qI, 0)
noncomputable def oj : Oct := (qJ, 0)
noncomputable def ok : Oct := (qK, 0)
noncomputable def ol : Oct := (0, 1)

lemma ip_oi (x : Oct) : ip x oi = x.1.imI := by simp [ip, oi]
lemma ip_oj (x : Oct) : ip x oj = x.1.imJ := by simp [ip, oj]
lemma ip_ok (x : Oct) : ip x ok = x.1.imK := by simp [ip, ok]
lemma oi_oj : octMul oi oj = ok := by apply oct_ext <;> simp [octMul, oi, oj, ok]
lemma o1_u : ip o1 o1 = 1 := by simp [ip, o1]
lemma oi_u : ip oi oi = 1 := by simp [ip, oi]
lemma oj_u : ip oj oj = 1 := by simp [ip, oj]
lemma ol_u : ip ol ol = 1 := by simp [ip, ol]

def fixH (g : Spin9) : Prop := ∀ q : ℍ, oa g (q, 0) = (q, 0)

lemma oa_mul_g {g h : Spin9} (hh : Gh h) (x : Oct) : oa (g * h) x = oa g (oa h x) := by
  rw [oa, act_mul, act_oa hh.1]; rfl
lemma Gh.oa_o1 {g : Spin9} (h : Gh g) : oa g o1 = o1 := OMAX.oa_o1 h.2.1
lemma Gh.oa_mul {g : Spin9} (h : Gh g) (x y : Oct) : oa g (octMul x y) = octMul (oa g x) (oa g y) := by
  obtain ⟨h0, h1, p, hp, hs⟩ := h
  exact OMAX.oa_mul h0 h1 hp.ne' hs x y
lemma Gh.oa_ip {g : Spin9} (h : Gh g) (x y : Oct) : ip (oa g x) (oa g y) = ip x y := OMAX.oa_ip h.1 x y

lemma fixH_of {g : Spin9} (h : Gh g) (h1 : oa g oi = oi) (h2 : oa g oj = oj) : fixH g := by
  intro q
  have h3 : oa g ok = ok := by rw [← oi_oj, h.oa_mul, h1, h2]
  have e : ((q, 0) : Oct) = q.re • o1 + q.imI • oi + q.imJ • oj + q.imK • ok := by
    apply oct_ext <;> simp [o1, oi, oj, ok]
  rw [e]; simp only [oa_add, oa_smul, h.oa_o1, h1, h2, h3]

lemma triv {g : Spin9} (h : Gh g) (hH : fixH g) (hl : oa g ol = ol) : g = 1 := by
  have h1 : ∀ x, oa g x = x := by
    intro x
    have e : x = (x.1, 0) + octMul (x.2, 0) ol := by
      apply oct_ext <;> simp [octMul, ol]
    rw [e, oa_add, h.oa_mul, hH, hH, hl]
  have h2 : ∀ u, act g u = u := by
    intro u; rw [← vv_oo u, act_vv h.1]; exact congrArg _ (h1 _)
  obtain ⟨r, hr⟩ := center9 (c := g.val) (spinGroup.involute_eq g.2) (fun v => by rw [act_comm, h2])
  obtain ⟨-, -, p, hp, hs⟩ := h
  have hrp : r = p := by
    rw [hr, AlgHom.commutes] at hs
    have h3 := congrArg (fun s : Sp => s.1.1.re) hs
    have h4 : (algebraMap ℝ (Sp →L[ℝ] Sp) r) psi = r • psi := rfl
    simp only [h4] at h3
    simpa [psi, o1] using h3
  have h5 : r * r = 1 := by
    have h6 := inv_mul_val g
    rw [inv_val, hr] at h6
    have h7 : star (algebraMap ℝ (CliffordAlgebra Q) r) = algebraMap ℝ _ r := CliffordAlgebra.star_algebraMap r
    rw [h7, ← map_mul] at h6
    have h8 := congrArg (fun c => (rho c psi).1.1.re) h6
    simp only [AlgHom.commutes, map_one] at h8
    have h4 : (algebraMap ℝ (Sp →L[ℝ] Sp) (r * r)) psi = (r * r) • psi := rfl
    simp only [h4] at h8
    simpa [psi, o1] using h8
  have h9 : r = 1 := by nlinarith
  apply Subtype.ext
  rw [hr, h9, map_one]; rfl

/-- data for the elements of the small group -/
structure SD (a d : Oct) : Prop where
  a0 : a.1 = 0
  d0 : d.1 = 0
  ua : ip a a = 1
  ud : ip d d = 1
  da : ip d a = 0
  dl : ip d ol = 0
  al : 0 ≤ ip a ol

lemma ip_H {a : Oct} (h : a.1 = 0) (q : ℍ) : ip a (q, 0) = 0 := by simp [ip, h]

variable {a d : Oct}
lemma SD.kd (h : SD a d) : KD a ol d := by
  refine ⟨h.ua, ol_u, h.ud, ip_H h.a0 1, ?_, ip_H h.d0 1, ?_⟩
  · simp [ip, ol, o1]
  · have : octMul ol a = ((octMul ol a).1, 0) := by
      refine Prod.ext rfl ?_
      simp [octMul, ol, h.a0]
    rw [this]; exact ip_H h.d0 _

lemma SD.c0 (h : SD a d) : (cK a ol d).1 = 0 := by
  simp [cK, octMul, ol, h.a0, h.d0, oc]

lemma SD.fix (h : SD a d) : fixH (KK a ol d) := by
  intro q
  rw [oa, KK_fix h.kd, oo_vv] <;> rw [bb_iv]
  exacts [ip_H h.a0 q, by simp [ip, ol], ip_H h.c0 q, ip_H h.d0 q]

lemma SD.G2 (h : SD a d) : KK a ol d ∈ G2 := KK_G2 h.kd h.al

lemma H_perp {x : Oct} (h0 : ip x o1 = 0) (h1 : ip x oi = 0) (h2 : ip x oj = 0) (h3 : ip x ok = 0) : x.1 = 0 := by
  rw [ip_o1] at h0; rw [ip_oi] at h1; rw [ip_oj] at h2; rw [ip_ok] at h3
  exact QuaternionAlgebra.ext h0 h1 h2 h3

lemma SU2_form {g : Spin9} (h : Gh g) (hH : fixH g) : ∃ a d, SD a d ∧ g = KK a ol d := by
  have hy : ip (oa g ol) (oa g ol) = 1 := by rw [h.oa_ip, ol_u]
  have hyH : ∀ q : ℍ, ip (oa g ol) (q, 0) = 0 := by
    intro q
    rw [← hH q, h.oa_ip]; simp [ip, ol]
  obtain ⟨a, ha, haL, hal, hm⟩ := exists_mid ol_u hy ![o1, oi, oj, ok, o1, o1]
    (by intro i; fin_cases i <;> simp [ip, ol, o1, oi, oj, ok]) (by intro i; fin_cases i <;> exact hyH _)
  obtain ⟨d, hd, hdL⟩ := exists_perp ![o1, oi, oj, ok, ol, a, o1]
  have hS : SD a d := ⟨H_perp (haL 0) (haL 1) (haL 2) (haL 3), H_perp (hdL 0) (hdL 1) (hdL 2) (hdL 3), ha, hd, hdL 5, hdL 4, hal⟩
  refine ⟨a, d, hS, ?_⟩
  have hK : Gh (KK a ol d) := KK_Gh hS.kd
  have h1 : act (KK a ol d) (vv 0 ol) = vv 0 (oa g ol) := KK_move hS.kd hS.da hS.dl hm
  have h2 : (KK a ol d)⁻¹ * g = 1 := by
    refine triv (hK.inv.mul h) (fun q => ?_) ?_
    · rw [oa_mul_g h, hH, oa, ← oo_vv 0 ((q, 0) : Oct)]
      congr 1
      rw [oo_vv]
      refine fix_inv ?_
      rw [act_oa hK.1, hS.fix q]
    · rw [oa_mul_g h, oa, ← h1, act_inv, oo_vv]
  rw [inv_mul_eq_one] at h2; exact h2.symm

lemma G2_of_Gh {g : Spin9} (h : Gh g) : g ∈ G2 := by
  -- first move
  have h1 : ∃ K ∈ G2, oa (K * g) oi = oi := by
    have hx : ip (oa g oi) (oa g oi) = 1 := by rw [h.oa_ip, oi_u]
    have hx1 : ip (oa g oi) o1 = 0 := by rw [← h.oa_o1, h.oa_ip]; simp [ip, oi, o1]
    obtain ⟨a, ha, haL, hal, hm⟩ := exists_mid hx oi_u (fun _ => o1) (fun _ => hx1) (fun _ => by simp [ip, oi, o1])
    obtain ⟨d, hd, hdL⟩ := exists_perp ![o1, oa g oi, a, octMul (oa g oi) a, o1, o1, o1]
    have hK : KD a (oa g oi) d := ⟨ha, hx, hd, haL 0, hx1, hdL 0, hdL 3⟩
    refine ⟨_, KK_G2 hK hal, ?_⟩
    rw [oa_mul_g h, oa, KK_move hK (hdL 2) (hdL 1) hm, oo_vv]
  obtain ⟨K1, hK1, e1⟩ := h1
  have g1 : Gh (K1 * g) := (Gh_of_G2 hK1).mul h
  have h2 : ∃ K ∈ G2, oa (K * (K1 * g)) oi = oi ∧ oa (K * (K1 * g)) oj = oj := by
    set g' := K1 * g
    have hx : ip (oa g' oj) (oa g' oj) = 1 := by rw [g1.oa_ip, oj_u]
    have hx1 : ip (oa g' oj) o1 = 0 := by rw [← g1.oa_o1, g1.oa_ip]; simp [ip, oj, o1]
    have hx2 : ip (oa g' oj) oi = 0 := by
      have := g1.oa_ip oj oi
      rw [e1] at this; rw [this]; simp [ip, oj, oi]
    obtain ⟨a, ha, haL, hal, hm⟩ := exists_mid hx oj_u ![o1, oi, o1, o1, o1, o1]
      (by intro i; fin_cases i <;> first | exact hx1 | exact hx2) (by intro i; fin_cases i <;> simp [ip, oi, oj, o1])
    obtain ⟨d, hd, hdL⟩ := exists_perp ![o1, oa g' oj, a, octMul (oa g' oj) a, oi, octMul (oc oi) (octMul (oa g' oj) a), o1]
    have hK : KD a (oa g' oj) d := ⟨ha, hx, hd, haL 0, hx1, hdL 0, hdL 3⟩
    refine ⟨_, KK_G2 hK hal, ?_, ?_⟩
    · rw [oa_mul_g g1, e1, oa, KK_fix hK, oo_vv] <;> rw [bb_iv]
      · exact haL 1
      · exact hx2
      · rw [cK, ip_mul_right, oc_oc, ip_comm, ip_mul_left]; exact hdL 5
      · exact hdL 4
    · rw [oa_mul_g g1, oa, KK_move hK (hdL 2) (hdL 1) hm, oo_vv]
  obtain ⟨K2, hK2, e2, e3⟩ := h2
  have g2 : Gh (K2 * (K1 * g)) := (Gh_of_G2 hK2).mul g1
  obtain ⟨a, d, hS, e4⟩ := SU2_form g2 (fixH_of g2 e2 e3)
  have h3 : K2 * (K1 * g) ∈ G2 := by rw [e4]; exact hS.G2
  have h4 := G2_mul (G2_inv hK1) (G2_mul (G2_inv hK2) h3)
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h4

/-! compactness of the small group -/
lemma norm_sq_le (x : Oct) : ‖x‖ ^ 2 ≤ ip x x := by
  have h1 : ‖x.1‖ * ‖x.1‖ = x.1.re ^ 2 + x.1.imI ^ 2 + x.1.imJ ^ 2 + x.1.imK ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 : ‖x.2‖ * ‖x.2‖ = x.2.re ^ 2 + x.2.imI ^ 2 + x.2.imJ ^ 2 + x.2.imK ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [Prod.norm_def]
  unfold ip
  rcases max_cases ‖x.1‖ ‖x.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    nlinarith [mul_self_nonneg ‖x.1‖, mul_self_nonneg ‖x.2‖]

lemma norm_le_one {x : Oct} (h : ip x x = 1) : ‖x‖ ≤ 1 := by
  have := norm_sq_le x
  rw [h] at this
  nlinarith [norm_nonneg x]

instance properOct : ProperSpace Oct := FiniteDimensional.proper ℝ _

lemma SD_compact : IsCompact {p : Oct × Oct | SD p.1 p.2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : {p : Oct × Oct | SD p.1 p.2} = {p | p.1.1 = 0} ∩ ({p | p.2.1 = 0} ∩ ({p | ip p.1 p.1 = 1} ∩ ({p | ip p.2 p.2 = 1} ∩
        ({p | ip p.2 p.1 = 0} ∩ ({p | ip p.2 ol = 0} ∩ {p | 0 ≤ ip p.1 ol}))))) := by
      ext p; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    rw [e]
    have c1 : Continuous fun p : Oct × Oct => p.1 := continuous_fst
    have c2 : Continuous fun p : Oct × Oct => p.2 := continuous_snd
    refine (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (ip_cont c1 c1) continuous_const).inter ((isClosed_eq (ip_cont c2 c2) continuous_const).inter
      ((isClosed_eq (ip_cont c2 c1) continuous_const).inter ((isClosed_eq (ip_cont c2 continuous_const) continuous_const).inter
      (isClosed_le continuous_const (ip_cont c1 continuous_const)))))))
  · refine (Metric.isBounded_closedBall (x := (0 : Oct × Oct)) (r := 1)).subset ?_
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (norm_le_one hp.ua) (norm_le_one hp.ud)

lemma SU2_iff (g : Spin9) : (g ∈ G2 ∧ ∀ q : ℍ, rotate g 0 (q, 0) = vec 0 (q, 0)) ↔ Gh g ∧ fixH g := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := Gh_of_G2 h1
    refine ⟨h3, fun q => ?_⟩
    have h4 : act g (vv 0 (q, 0)) = vv 0 (q, 0) := act_eq (h2 q)
    rw [oa, h4, oo_vv]
  · rintro ⟨h1, h2⟩
    refine ⟨G2_of_Gh h1, fun q => ?_⟩
    show g.val * ι Q (vv 0 (q, 0)) * (g⁻¹).val = ι Q (vv 0 (q, 0))
    rw [← act_spec, act_oa h1.1, h2 q]

noncomputable def sdMap (p : {p : Oct × Oct | SD p.1 p.2}) : SU2 :=
  ⟨KK p.1.1 ol p.1.2, (SU2_iff _).2 ⟨KK_Gh p.2.kd, p.2.fix⟩⟩

lemma sdMap_cont : Continuous sdMap :=
  (KK_cont (by fun_prop) continuous_const (by fun_prop) fun p => p.2.kd).subtype_mk _

lemma sdMap_surj : Function.Surjective sdMap := by
  intro g
  obtain ⟨h1, h2⟩ := (SU2_iff g.1).1 g.2
  obtain ⟨a, d, hS, e⟩ := SU2_form h1 h2
  exact ⟨⟨(a, d), hS⟩, Subtype.ext e.symm⟩

instance SU2_compact : CompactSpace SU2 := by
  haveI : CompactSpace {p : Oct × Oct | SD p.1 p.2} := isCompact_iff_compactSpace.1 SD_compact
  exact sdMap_surj.compactSpace sdMap_cont

noncomputable def nuS (g : SU2) : ℍ := (oa g.1 ol).2

lemma oo_cont : Continuous oo := by
  have h : ∀ {a b c d : V → ℝ}, Continuous a → Continuous b → Continuous c → Continuous d → @Continuous V ℍ _ _ (fun v => (⟨a v, b v, c v, d v⟩ : ℍ)) := by
    intro a b c d ha hb hc hd
    have : (fun v => (⟨a v, b v, c v, d v⟩ : ℍ)) = fun v => (a v : ℍ) + b v • qI + c v • qJ + d v • qK := by
      funext v; apply QuaternionAlgebra.ext <;> simp
    rw [this]
    have := Quaternion.continuous_coe.comp ha
    simp only [Function.comp_def] at this
    fun_prop
  unfold oo
  exact (h (a := fun v => v 1) (b := fun v => v 2) (c := fun v => v 3) (d := fun v => v 4) (continuous_apply _) (continuous_apply _) (continuous_apply _) (continuous_apply _)).prodMk
    (h (a := fun v => v 5) (b := fun v => v 6) (c := fun v => v 7) (d := fun v => v 8) (continuous_apply _) (continuous_apply _) (continuous_apply _) (continuous_apply _))

lemma nuS_cont : Continuous nuS :=
  continuous_snd.comp (oo_cont.comp ((act_cont _).comp continuous_subtype_val))

lemma nuS_ol (g : SU2) : oa g.1 ol = (0, nuS g) := by
  obtain ⟨h1, h2⟩ := (SU2_iff g.1).1 g.2
  refine Prod.ext ?_ rfl
  have : ∀ q : ℍ, ip (oa g.1 ol) (q, 0) = 0 := by
    intro q; rw [← h2 q, h1.oa_ip]; simp [ip, ol]
  exact H_perp (this 1) (this qI) (this qJ) (this qK)

lemma nuS_inj : Function.Injective nuS := by
  intro g g' h
  obtain ⟨h1, h2⟩ := (SU2_iff g.1).1 g.2
  obtain ⟨h1', h2'⟩ := (SU2_iff g'.1).1 g'.2
  have e : oa g.1 ol = oa g'.1 ol := by rw [nuS_ol, nuS_ol, h]
  have h3 : g.1⁻¹ * g'.1 = 1 := by
    refine triv (h1.inv.mul h1') (fun q => ?_) ?_
    · rw [oa_mul_g h1', h2' q]
      have : act g.1 (vv 0 (q, 0)) = vv 0 (q, 0) := by rw [act_oa h1.1, h2 q]
      rw [oa, fix_inv this, oo_vv]
    · rw [oa_mul_g h1', ← e, oa, ← act_oa h1.1, act_inv, oo_vv]
  exact Subtype.ext (inv_mul_eq_one.1 h3)

lemma nuS_unit (g : SU2) : ip ((0, nuS g) : Oct) (0, nuS g) = 1 := by
  obtain ⟨h1, h2⟩ := (SU2_iff g.1).1 g.2
  rw [← nuS_ol, h1.oa_ip, ol_u]

end G2char
end OMAX

/-! ### M7a -/
open MeasureTheory Set Topology

namespace OMAX
section BaseMaps
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

lemma glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hU : ∀ x, x ∈ A ∨ x ∈ B) {f : X → Y} (h1 : Continuous fun x : A => f x) (h2 : Continuous fun x : B => f x) : Continuous f := by
  have h := (continuousOn_iff_continuous_restrict.2 h1).union_of_isClosed (continuousOn_iff_continuous_restrict.2 h2) hA hB
  rwa [show A ∪ B = univ from eq_univ_of_forall hU, continuousOn_univ] at h

abbrev S7 := {u : Oct // ip u u = 1}

instance S7_compact : CompactSpace S7 := by
  have : IsCompact {u : Oct | ip u u = 1} := ?_
  · exact isCompact_iff_compactSpace.1 this
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (ip_cont continuous_id continuous_id) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Oct)) (r := 1)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff]; exact norm_le_one hp

lemma unit_ne {x : Oct} (h : ip x x = 1) : x ≠ 0 := by
  rintro rfl; simp [ip] at h

lemma e0_u : bb e0 e0 = 1 := by simp [e0, bb_vv, ip]
lemma e1_u : bb e1 e1 = 1 := by rw [e1, bb_iv, o1_u]

noncomputable def tau (x z : Oct) : Spin9 := sp2 (vv 0 (octMul z x)) (vv 0 x) * sp2 e1 (vv 0 z)
noncomputable def sig (x z : Oct) : Spin9 := sp2 (vv 0 x) e1 * sp2 e0 (vv (√(1 - ip z z)) z)

def St (g : Spin9) : Prop := act g e0 = e0 ∧ ∃ p : ℝ, 0 < p ∧ rho g.val psi = p • psi

lemma project_eq {g h : Spin9} (h1 : g⁻¹ * h ∈ G2) : project g = project h := Quot.sound h1

lemma St.class_eq {g h : Spin9} (hg : St g) (hh : St h) (h1 : act g e1 = act h e1) : project g = project h := by
  obtain ⟨a0, p, hp, hs⟩ := hg
  obtain ⟨b0, q, hq, ht⟩ := hh
  refine project_eq (G2_of_Gh ⟨by rw [act_mul, b0, fix_inv a0], by rw [act_mul, ← h1, act_inv], q * p⁻¹, by positivity, ?_⟩)
  rw [mul_val, map_mul]
  show rho (g⁻¹).val (rho h.val psi) = _
  rw [ht, map_smul]
  have := rho_inv g psi
  rw [hs, map_smul] at this
  have h2 : rho (g⁻¹).val psi = p⁻¹ • psi := by
    rw [← smul_right_inj hp.ne', this, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [h2, smul_smul]

section
variable {x z : Oct} (hx : ip x x = 1) (hz : ip z z = 1)
include hx hz
lemma zx_u : ip (octMul z x) (octMul z x) = 1 := by rw [ip_mul, hx, hz, one_mul]
lemma tau_act (u : V) : act (tau x z) u = Rf (vv 0 (octMul z x)) (Rf (vv 0 x) (Rf e1 (Rf (vv 0 z) u))) := by
  have h1 := zx_u hx hz
  rw [tau, act_mul, act_sp2 e1_u (by rw [bb_iv, hz]), act_sp2 (by rw [bb_iv, h1]) (by rw [bb_iv, hx])]
lemma tau_St : St (tau x z) := by
  have h1 := zx_u hx hz
  constructor
  · rw [tau_act hx hz, Rf_perp (bb_iv_e0 _), Rf_neg, Rf_perp (v := e1) (bb_iv_e0 _), neg_neg, Rf_perp (bb_iv_e0 _), Rf_neg, Rf_perp (bb_iv_e0 _), neg_neg]
  · refine ⟨1, one_pos, ?_⟩
    rw [tau, mul_val, sp2_val (by rw [bb_iv, h1]) (by rw [bb_iv, hx]), sp2_val e1_u (by rw [bb_iv, hz])]
    have e : rho (ι Q (vv 0 (octMul z x)) * ι Q (vv 0 x) * (ι Q e1 * ι Q (vv 0 z))) psi =
        rho (ι Q (vv 0 (octMul z x))) (rho (ι Q (vv 0 x)) (rho (ι Q e1) (rho (ι Q (vv 0 z)) psi))) := by
      simp only [map_mul]; rfl
    rw [e, psi, rho0, e1, rho0, rho0, rho0]
    have h2 : octMul (octMul z x) (oc (octMul z x)) = o1 := by
      have := mul_oc_left (octMul z x) o1
      rw [mul_o1, h1, one_smul] at this; exact this
    simp only [oct_mul_zero, mul_o1, o1_mul]
    rw [← oc_mul, h2, one_smul]
end

lemma tau_o1 {z : Oct} (hz : ip z z = 1) : tau o1 z = 1 := by
  have h : bb (vv 0 z) (vv 0 z) = 1 := by rw [bb_iv, hz]
  rw [tau, mul_o1]
  show sp2 (vv 0 z) e1 * _ = 1
  rw [← sp2_inv e1_u h, inv_mul_cancel]

lemma sig_o1 : sig o1 0 = 1 := by
  have h : ip (0 : Oct) 0 = 0 := by simp [ip]
  rw [sig, h, sub_zero, Real.sqrt_one]
  show sp2 e1 e1 * sp2 e0 e0 = 1
  rw [sp2_self e1_u, sp2_self e0_u, one_mul]

lemma iota_anti {v w : V} (h : bb v w = 0) : ι Q v * ι Q w = - (ι Q w * ι Q v) := by
  have := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) v w
  rw [polar_eq, h, mul_zero, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

lemma sig_tau {x z : Oct} (hx : ip x x = 1) (hz : ip z z = 1) : sig x z = sig o1 (octMul z x) * tau x z := by
  have h1 := zx_u hx hz
  have b1 : bb (vv 0 (octMul z x)) (vv 0 (octMul z x)) = 1 := by rw [bb_iv, h1]
  have b2 : bb (vv 0 x) (vv 0 x) = 1 := by rw [bb_iv, hx]
  have b3 : bb (vv 0 z) (vv 0 z) = 1 := by rw [bb_iv, hz]
  rw [sig, sig, tau, hz, h1, sub_self, Real.sqrt_zero]
  show _ = sp2 e1 e1 * _ * _
  rw [sp2_self e1_u, one_mul]
  apply Subtype.ext
  rw [mul_val, mul_val, mul_val, sp2_val b2 e1_u, sp2_val e0_u b3, sp2_val e0_u b1, sp2_val b1 b2, sp2_val e1_u b3]
  have a1 : ι Q (vv 0 x) * ι Q e0 = - (ι Q e0 * ι Q (vv 0 x)) := iota_anti (bb_iv_e0 _)
  have a2 : ι Q e1 * ι Q e0 = - (ι Q e0 * ι Q e1) := iota_anti (bb_iv_e0 _)
  have a3 := iota_sq b1
  calc ι Q (vv 0 x) * ι Q e1 * (ι Q e0 * ι Q (vv 0 z)) = ι Q (vv 0 x) * (ι Q e1 * ι Q e0) * ι Q (vv 0 z) := by noncomm_ring
    _ = - (ι Q (vv 0 x) * ι Q e0) * ι Q e1 * ι Q (vv 0 z) := by rw [a2]; noncomm_ring
    _ = ι Q e0 * 1 * ι Q (vv 0 x) * ι Q e1 * ι Q (vv 0 z) := by rw [a1]; noncomm_ring
    _ = _ := by rw [← a3]; noncomm_ring

/-! the coset map on the unit sphere -/
lemma exists_tau (w : Oct) (hw : ip w w = 1) : ∃ x z : Oct, ip x x = 1 ∧ ip z z = 1 ∧ ip z o1 = 0 ∧ ip z x = 0 ∧ (2 * ip x o1) • x - o1 = w := by
  have h1 : ∃ x : Oct, ip x x = 1 ∧ (2 * ip x o1) • x - o1 = w := by
    by_cases h : w + o1 = 0
    · refine ⟨oi, oi_u, ?_⟩
      rw [eq_neg_of_add_eq_zero_left h]
      have : ip oi o1 = 0 := by simp [ip, oi, o1]
      rw [this]; simp
    · refine ⟨nz (w + o1), nz_unit h, ?_⟩
      have hp := ip_pos h
      have h2 : ip (w + o1) (w + o1) = 2 * ip (w + o1) o1 := by
        simp only [ip_add_left, ip_add_right, hw, o1_u, ip_comm o1 w]; ring
      have hs := Real.mul_self_sqrt hp.le
      have hs0 := (Real.sqrt_pos.2 hp).ne'
      rw [nz, ip_smul_left, smul_smul]
      have : 2 * ((√(ip (w + o1) (w + o1)))⁻¹ * ip (w + o1) o1) * (√(ip (w + o1) (w + o1)))⁻¹ = 1 := by
        field_simp
        rw [sq, hs, h2]
      rw [this, one_smul, add_sub_cancel_right]
  obtain ⟨x, hx, hxw⟩ := h1
  obtain ⟨z, hz, hzL⟩ := exists_perp ![o1, x, o1, o1, o1, o1, o1]
  exact ⟨x, z, hx, hz, hzL 0, hzL 1, hxw⟩

lemma tau_act1 {x z : Oct} (hx : ip x x = 1) (hz : ip z z = 1) (h1 : ip z o1 = 0) (h2 : ip z x = 0) :
    act (tau x z) e1 = vv 0 ((2 * ip x o1) • x - o1) := by
  have k1 : bb (vv 0 (octMul z x)) (vv 0 x) = 0 := by
    rw [bb_iv, ip_mul_right]
    have := mul_oc_left x o1
    rw [mul_o1, hx, one_smul] at this
    rw [this, h1]
  have k2 : bb (vv 0 (octMul z x)) e1 = 0 := by
    rw [bb_iv_e1, ip_mul_right, o1_mul, oc_eq, sub_eq_add_neg, ip_add_right, ip_smul_right, ip_neg_right, h1, h2]; ring
  rw [tau_act hx hz, Rf_perp (v := vv 0 z) (by rw [bb_iv_e1, h1]), Rf_neg, Rf_self e1_u, Rf_neg, Rf_neg]
  have k3 : Rf (vv 0 x) e1 = vv 0 ((2 * ip x o1) • x - o1) := by
    rw [Rf, bb_iv_e1, vv_smul, sub_eq_add_neg, e1, ← neg_one_smul ℝ (vv 0 o1), vv_smul, vv_add]
    congr 1
    · ring
    · module
  have k4 : bb (vv 0 (octMul z x)) (Rf (vv 0 x) e1) = 0 := by
    have hz0 : bb (vv 0 (octMul z x)) (-e1) = 0 := by
      rw [← neg_one_smul ℝ e1, e1, vv_smul, bb_vv, ip_smul_right]
      rw [e1, bb_iv] at k2; rw [k2]; ring
    rw [Rf, sub_eq_add_neg, bb_add_right, hz0, vv_smul, bb_vv, ip_smul_right]
    rw [bb_iv] at k1; rw [k1]; ring
  rw [Rf_perp k4, neg_neg, k3]

noncomputable def jj (w : S7) : Base := project (tau (exists_tau w.1 w.2).choose (exists_tau w.1 w.2).choose_spec.choose)

lemma jj_eq (w : S7) {g : Spin9} (hg : St g) (h : act g e1 = vv 0 w.1) : jj w = project g := by
  obtain ⟨hx, hz, h1, h2, h3⟩ := (exists_tau w.1 w.2).choose_spec.choose_spec
  refine (tau_St hx hz).class_eq hg ?_
  rw [tau_act1 hx hz h1 h2, h3, h]

lemma one_St : St 1 := ⟨act_one _, 1, one_pos, by
  show rho (1 : CliffordAlgebra Q) psi = _; rw [map_one, one_smul]; rfl⟩

lemma jj_o1 : jj ⟨o1, o1_u⟩ = origin := jj_eq _ one_St (act_one _)

def KT : Set (Oct × Oct) := {p | ip p.1 p.1 = 1 ∧ ip p.2 p.2 = 1 ∧ ip p.2 o1 = 0 ∧ ip p.2 p.1 = 0}

lemma KT_compact : IsCompact KT := by
  have c1 : Continuous fun p : Oct × Oct => p.1 := continuous_fst
  have c2 : Continuous fun p : Oct × Oct => p.2 := continuous_snd
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (ip_cont c1 c1) continuous_const).inter ((isClosed_eq (ip_cont c2 c2) continuous_const).inter
      ((isClosed_eq (ip_cont c2 continuous_const) continuous_const).inter (isClosed_eq (ip_cont c2 c1) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : Oct × Oct)) (r := 1)).subset ?_
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (norm_le_one hp.1) (norm_le_one hp.2.1)

lemma sq_unit {x : Oct} (hx : ip x x = 1) : ip ((2 * ip x o1) • x - o1) ((2 * ip x o1) • x - o1) = 1 := by
  simp only [sub_eq_add_neg, ip_add_left, ip_add_right, ip_neg_left, ip_neg_right, ip_smul_left, ip_smul_right, hx, o1_u, ip_comm o1 x]; ring

lemma tau_cont {X : Type*} [TopologicalSpace X] {x z : X → Oct} (hx : Continuous x) (hz : Continuous z) (ux : ∀ t, ip (x t) (x t) = 1)
    (uz : ∀ t, ip (z t) (z t) = 1) : Continuous fun t => tau (x t) (z t) :=
  sp2_mul_cont (iv_cont (octMul_cont hz hx)) (iv_cont hx) (sp2_cont continuous_const (iv_cont hz) (fun _ => e1_u) fun t => by rw [bb_iv, uz])
    (fun t => by rw [bb_iv, zx_u (ux t) (uz t)]) fun t => by rw [bb_iv, ux]

lemma sig_cont {X : Type*} [TopologicalSpace X] {x z : X → Oct} (hx : Continuous x) (hz : Continuous z) (ux : ∀ t, ip (x t) (x t) = 1)
    (uz : ∀ t, ip (z t) (z t) ≤ 1) : Continuous fun t => sig (x t) (z t) :=
  sp2_mul_cont (iv_cont hx) continuous_const (sp2_cont continuous_const
    (vv_cont.comp ((Real.continuous_sqrt.comp (continuous_const.sub (ip_cont hz hz))).prodMk hz)) (fun _ => e0_u) fun t => by
      rw [bb_vv, Real.mul_self_sqrt (by linarith [uz t])]; ring)
    (fun t => by rw [bb_iv, ux]) fun t => e1_u

lemma jj_cont : Continuous jj := by
  haveI : CompactSpace KT := isCompact_iff_compactSpace.1 KT_compact
  let π : KT → S7 := fun p => ⟨(2 * ip p.1.1 o1) • p.1.1 - o1, sq_unit p.2.1⟩
  have c1 : Continuous fun p : KT => p.1.1 := by fun_prop
  have c2 : Continuous fun p : KT => p.1.2 := by fun_prop
  have hπ : Continuous π := (((continuous_const.mul (ip_cont c1 continuous_const)).smul c1).sub continuous_const).subtype_mk _
  have hs : Function.Surjective π := by
    intro w
    obtain ⟨x, z, h1, h2, h3, h4, h5⟩ := exists_tau w.1 w.2
    exact ⟨⟨(x, z), h1, h2, h3, h4⟩, Subtype.ext h5⟩
  have hq : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hs
  rw [hq.continuous_iff]
  have : jj ∘ π = fun p : KT => project (tau p.1.1 p.1.2) := by
    funext p
    exact jj_eq _ (tau_St p.2.1 p.2.2.1) (tau_act1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  rw [this]
  exact project.continuous.comp (tau_cont c1 c2 (fun p => p.2.1) fun p => p.2.2.1)

noncomputable def WW : Base → V × V := Quot.lift (fun g => (act g e0, act g e1)) (by
  intro g h hgh
  obtain ⟨a, b, -⟩ := Gh_of_G2 hgh
  rw [act_mul] at a b
  have a' := congrArg (act g) a
  have b' := congrArg (act g) b
  rw [act_inv'] at a' b'
  exact Prod.ext a'.symm b'.symm)
lemma WW_cont : Continuous WW := continuous_quot_lift _ ((act_cont _).prodMk (act_cont _))
lemma WW_proj (g : Spin9) : WW (project g) = (act g e0, act g e1) := rfl
lemma WW_jj (w : S7) : WW (jj w) = (e0, vv 0 w.1) := by
  obtain ⟨x, z, h1, h2, h3, h4, h5⟩ := exists_tau w.1 w.2
  rw [jj_eq w (tau_St h1 h2) (by rw [tau_act1 h1 h2 h3 h4, h5]), WW_proj, tau_act1 h1 h2 h3 h4, h5, (tau_St h1 h2).1]
lemma WW_ortho (b : Base) : bb (WW b).1 (WW b).1 = 1 ∧ bb (WW b).2 (WW b).2 = 1 ∧ bb (WW b).1 (WW b).2 = 0 := by
  obtain ⟨g, rfl⟩ := Quot.exists_rep b
  refine ⟨(act_bb g _ _).trans e0_u, (act_bb g _ _).trans e1_u, (act_bb g _ _).trans ?_⟩
  rw [bb_comm, bb_e0]; rfl

end BaseMaps
end OMAX

/-! ### M7b -/
open MeasureTheory Set Topology

namespace OMAX
section EMap
open OMA.S_mo_359188 Quaternion
open scoped Quaternion unitInterval
open CliffordAlgebra (ι)

noncomputable def bt (x : Oct) : ℝ := clamp (4 * x.1.re - 2)
noncomputable def ph (x : Oct) : Oct := nz ((1 - bt x) • x + bt x • o1)
noncomputable def qq (x : Oct) : ℝ := 16 * x.1.re - 11
noncomputable def al (x : Oct) : ℝ := clamp (2 - qq x)
noncomputable def nn (z : Oct) : ℝ := √(ip z z)

lemma re_cont : Continuous fun x : Oct => x.1.re := Quaternion.continuous_re.comp continuous_fst
lemma bt_cont : Continuous bt := clamp_cont.comp ((continuous_const.mul re_cont).sub continuous_const)
lemma qq_cont : Continuous qq := (continuous_const.mul re_cont).sub continuous_const
lemma al_cont : Continuous al := clamp_cont.comp (continuous_const.sub qq_cont)
lemma nn_cont : Continuous nn := Real.continuous_sqrt.comp (ip_cont continuous_id continuous_id)
lemma nn_nonneg (z : Oct) : 0 ≤ nn z := Real.sqrt_nonneg _
lemma nn_sq (z : Oct) : nn z * nn z = ip z z := Real.mul_self_sqrt (ip_self_nonneg z)
lemma nn_ne {z : Oct} (h : nn z ≠ 0) : z ≠ 0 := by
  rintro rfl; exact h (by simp [nn, ip])
lemma nn_smul {r : ℝ} (hr : 0 ≤ r) (z : Oct) : nn (r • z) = r * nn z := by
  rw [nn, ip_smul_left, ip_smul_right, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hr, nn]
lemma nz_smul_nn {z : Oct} (h : z ≠ 0) : nn z • nz z = z := by
  rw [nz, smul_smul, nn, mul_inv_cancel₀ (Real.sqrt_pos.2 (ip_pos h)).ne', one_smul]
lemma nn_eq_one {z : Oct} (h : nn z = 1) : ip z z = 1 := by rw [← nn_sq, h, one_mul]

lemma ph_ne {x : Oct} (hx : ip x x = 1) : (1 - bt x) • x + bt x • o1 ≠ 0 := by
  intro h
  by_cases hb : bt x = 0
  · rw [hb] at h; simp only [sub_zero, one_smul, zero_smul, add_zero] at h; exact unit_ne hx h
  · have h1 : 0 < 4 * x.1.re - 2 := by
      by_contra h2; exact hb (clamp_zero (not_lt.1 h2))
    obtain ⟨h2, h3⟩ := clamp_mem (4 * x.1.re - 2)
    have h4 : (1 - bt x) * x.1.re + bt x = 0 := by
      have := congrArg (fun y : Oct => y.1.re) h
      simpa [o1] using this
    have h5 : 0 < bt x := lt_of_le_of_ne h2 (Ne.symm hb)
    have h6 : bt x ≤ 1 := h3
    nlinarith
lemma ph_u {x : Oct} (hx : ip x x = 1) : ip (ph x) (ph x) = 1 := nz_unit (ph_ne hx)
lemma ph_cont : Continuous fun x : S7 => ph x.1 :=
  nz_cont (((continuous_const.sub (bt_cont.comp continuous_subtype_val)).smul continuous_subtype_val).add
    ((bt_cont.comp continuous_subtype_val).smul continuous_const)) fun x => ph_ne x.2
lemma ph_id {x : Oct} (hx : ip x x = 1) (h : x.1.re ≤ 1 / 2) : ph x = x := by
  have : bt x = 0 := clamp_zero (by linarith)
  rw [ph, this]; simp only [sub_zero, one_smul, zero_smul, add_zero]; exact nz_of_unit hx
lemma ph_one {x : Oct} (h : 3 / 4 ≤ x.1.re) : ph x = o1 := by
  have : bt x = 1 := clamp_one (by linarith)
  rw [ph, this]; simp only [sub_self, one_smul, zero_smul, zero_add]; exact nz_of_unit o1_u

noncomputable def Em (x z : Oct) : Spin9 :=
  if nn z ≤ 1 then sig (ph x) (al x • z) else sig o1 ((al x * max 0 (2 - nn z)) • octMul (nz z) (ph x)) * tau (ph x) (nz z)

lemma Em_in {x z : Oct} (h : nn z ≤ 1) : Em x z = sig (ph x) (al x • z) := if_pos h
lemma Em_out {x z : Oct} (hx : ip x x = 1) (h : 1 ≤ nn z) :
    Em x z = sig o1 ((al x * max 0 (2 - nn z)) • octMul (nz z) (ph x)) * tau (ph x) (nz z) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · have hz := nn_eq_one h.symm
    rw [Em_in h.ge, nz_of_unit hz, ← h]
    rw [show (2:ℝ) - 1 = 1 by norm_num, max_eq_right zero_le_one, mul_one]
    by_cases hq : qq x ≤ 1
    · have : al x = 1 := clamp_one (by linarith)
      rw [this, one_smul, one_smul, sig_tau (ph_u hx) hz]
    · have : ph x = o1 := ph_one (by unfold qq at hq; linarith)
      rw [this, tau_o1 hz, mul_one, mul_o1]

lemma ip_smul_smul (r : ℝ) (z : Oct) : ip (r • z) (r • z) = r ^ 2 * ip z z := by rw [ip_smul_left, ip_smul_right]; ring

lemma Em_cont : Continuous fun p : S7 × Oct => Em p.1.1 p.2 := by
  have c1 : Continuous fun p : S7 × Oct => p.1.1 := by fun_prop
  refine glue (A := {p : S7 × Oct | nn p.2 ≤ 1}) (B := {p : S7 × Oct | 1 ≤ nn p.2}) (isClosed_le (nn_cont.comp continuous_snd) continuous_const)
    (isClosed_le continuous_const (nn_cont.comp continuous_snd)) (fun p => le_total (nn p.2) 1) ?_ ?_
  · have : (fun p : {p : S7 × Oct | nn p.2 ≤ 1} => Em p.1.1.1 p.1.2) = fun p => sig (ph p.1.1.1) (al p.1.1.1 • p.1.2) :=
      funext fun p => Em_in p.2
    rw [this]
    refine sig_cont (ph_cont.comp (by fun_prop : Continuous fun p : {p : S7 × Oct | nn p.2 ≤ 1} => p.1.1))
      ((al_cont.comp (c1.comp continuous_subtype_val)).smul (by fun_prop)) (fun p => ph_u p.1.1.2) fun p => ?_
    obtain ⟨h1, h2⟩ := clamp_mem (2 - qq p.1.1.1)
    have h3 := p.2
    have h4 := nn_nonneg p.1.2
    rw [ip_smul_smul, ← nn_sq]
    have h5 : nn p.1.2 * nn p.1.2 ≤ 1 := mul_le_one₀ h3 h4 h3
    have h6 : (al p.1.1.1) ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    exact mul_le_one₀ h6 (by positivity) h5
  · have : (fun p : {p : S7 × Oct | 1 ≤ nn p.2} => Em p.1.1.1 p.1.2) = fun p => _ := funext fun p => Em_out p.1.1.2 p.2
    rw [this]
    have hne : ∀ p : {p : S7 × Oct | 1 ≤ nn p.2}, p.1.2 ≠ 0 := fun p => nn_ne (by have := p.2; simp only [mem_ofPred_eq] at this; linarith)
    have cz : Continuous fun p : {p : S7 × Oct | 1 ≤ nn p.2} => nz p.1.2 := nz_cont (by fun_prop) hne
    have cp : Continuous fun p : {p : S7 × Oct | 1 ≤ nn p.2} => ph p.1.1.1 :=
      ph_cont.comp (by fun_prop : Continuous fun p : {p : S7 × Oct | 1 ≤ nn p.2} => p.1.1)
    have cs : Continuous fun p : {p : S7 × Oct | 1 ≤ nn p.2} => (al p.1.1.1 * max 0 (2 - nn p.1.2)) • octMul (nz p.1.2) (ph p.1.1.1) :=
      ((al_cont.comp (c1.comp continuous_subtype_val)).mul (continuous_const.max (continuous_const.sub
        (nn_cont.comp (continuous_snd.comp continuous_subtype_val))))).smul (octMul_cont cz cp)
    refine sp2_mul_cont continuous_const continuous_const (F := fun p => sp2 e0 _ * tau _ _) ?_ (fun _ => e1_u) (fun _ => e1_u) |>.congr fun p => (mul_assoc _ _ _).symm
    have hle : ∀ p : {p : S7 × Oct | 1 ≤ nn p.2}, ip ((al p.1.1.1 * max 0 (2 - nn p.1.2)) • octMul (nz p.1.2) (ph p.1.1.1))
        ((al p.1.1.1 * max 0 (2 - nn p.1.2)) • octMul (nz p.1.2) (ph p.1.1.1)) ≤ 1 := by
      intro p
      rw [ip_smul_smul, zx_u (ph_u p.1.1.2) (nz_unit (hne p)), mul_one]
      obtain ⟨h1, h2⟩ := clamp_mem (2 - qq p.1.1.1)
      have h3 : (1:ℝ) ≤ nn p.1.2 := p.2
      have h4 : max 0 (2 - nn p.1.2) ≤ 1 := max_le zero_le_one (by linarith)
      exact pow_le_one₀ (mul_nonneg h1 (le_max_left _ _)) (mul_le_one₀ h2 (le_max_left _ _) h4)
    refine sp2_mul_cont continuous_const (vv_cont.comp ((Real.continuous_sqrt.comp (continuous_const.sub (ip_cont cs cs))).prodMk cs))
      (tau_cont cp cz (fun p => ph_u p.1.1.2) fun p => nz_unit (hne p)) (fun _ => e0_u) fun p => ?_
    show bb (vv _ _) (vv _ _) = 1
    rw [bb_vv, Real.mul_self_sqrt (by linarith [hle p])]; ring

noncomputable def LL (x z : Oct) : ℝ := max (nn z) (qq x)
lemma LL_cont : Continuous fun p : Oct × Oct => LL p.1 p.2 := (nn_cont.comp continuous_snd).max (qq_cont.comp continuous_fst)

/-- in the outer region the element lies in the stabiliser -/
lemma Em_St {x z : Oct} (hx : ip x x = 1) (h : 2 ≤ LL x z) : St (Em x z) := by
  have h0 : al x * max 0 (2 - nn z) = 0 := by
    rcases le_max_iff.1 h with h | h
    · rw [max_eq_left (by linarith), mul_zero]
    · rw [al, clamp_zero (by linarith), zero_mul]
  by_cases h1 : 1 ≤ nn z
  · rw [Em_out hx h1, h0, zero_smul, sig_o1, one_mul]
    exact tau_St (ph_u hx) (nz_unit (nn_ne (by linarith)))
  · have h2 : 2 ≤ qq x := by
      rcases le_max_iff.1 h with h | h
      · linarith
      · exact h
    rw [Em_in (not_le.1 h1).le, al, clamp_zero (by linarith), zero_smul, ph_one (by unfold qq at h2; linarith), sig_o1]
    exact one_St

/-- the final direction -/
noncomputable def ww (x z : Oct) : Oct := oo (act (Em x z) e1)

lemma ww_act {x z : Oct} (hx : ip x x = 1) (h : 2 ≤ LL x z) : act (Em x z) e1 = vv 0 (ww x z) := act_vv (Em_St hx h).1 0 o1
lemma ww_u {x z : Oct} (hx : ip x x = 1) (h : 2 ≤ LL x z) : ip (ww x z) (ww x z) = 1 := by
  rw [← bb_iv, ← ww_act hx h, act_self, e1_u]
lemma ww_cont : Continuous fun p : S7 × Oct => ww p.1.1 p.2 := oo_cont.comp ((act_cont _).comp Em_cont)
lemma jj_ww {x z : Oct} (hx : ip x x = 1) (h : 2 ≤ LL x z) : jj ⟨ww x z, ww_u hx h⟩ = project (Em x z) :=
  jj_eq _ (Em_St hx h) (ww_act hx h)

/-! contraction of the domain -/
abbrev D7 := {u : S7 // u.1.1.re ≤ 7 / 8}

lemma cx_ne (x : D7) (s : I) : (1 - s.1) • (-o1) + s.1 • x.1.1 ≠ 0 := by
  intro h
  have h1 : s.1 • x.1.1 = (1 - s.1) • o1 := by
    have := eq_neg_of_add_eq_zero_right h
    rw [this]; module
  have h2 := congrArg (fun y => ip y y) h1
  simp only [ip_smul_smul, x.1.2, o1_u, mul_one] at h2
  have h3 : s.1 = 1 / 2 := by nlinarith
  rw [h3] at h1
  have h4 : x.1.1 = o1 := by
    have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [this] at h1
    exact smul_right_injective Oct (by norm_num : (1/2:ℝ) ≠ 0) h1
  have h5 := x.2
  rw [h4] at h5; simp [o1] at h5; norm_num at h5

noncomputable def Hc (s : I) (p : D7 × Oct) : S7 × Oct := (⟨nz ((1 - s.1) • (-o1) + s.1 • p.1.1.1), nz_unit (cx_ne p.1 s)⟩, s.1 • p.2)
lemma Hc_cont : Continuous fun p : I × (D7 × Oct) => Hc p.1 p.2 := by
  have c1 : Continuous fun p : I × (D7 × Oct) => p.1.1 := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun p : I × (D7 × Oct) => p.2.1.1.1 := continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have c3 : Continuous fun p : I × (D7 × Oct) => (1 - p.1.1) • (-o1) + p.1.1 • p.2.1.1.1 :=
    ((continuous_const.sub c1).smul continuous_const).add (c1.smul c2)
  exact ((nz_cont c3 fun p => cx_ne p.2.1 p.1).subtype_mk _).prodMk (c1.smul (continuous_snd.comp continuous_snd))
lemma neg_o1_u : ip (-o1) (-o1) = 1 := by rw [ip_neg_left, ip_neg_right, o1_u, neg_neg]
lemma Hc_zero (p : D7 × Oct) : Hc 0 p = (⟨-o1, neg_o1_u⟩, 0) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show nz _ = _
    simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact nz_of_unit neg_o1_u
  · show (0:ℝ) • p.2 = 0
    rw [zero_smul]
lemma Hc_one (p : D7 × Oct) : Hc 1 p = (p.1.1, p.2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show nz _ = _
    simp only [Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    exact nz_of_unit p.1.1.2
  · show (1:ℝ) • p.2 = p.2
    rw [one_smul]

/-- a fixed path in the group from the unit to the value at the centre -/
lemma center_path : JoinedIn (univ : Set Spin9) 1 (Em (-o1) 0) := by
  have h0 : Em (-o1) 0 = sp2 (vv 0 (-o1)) e1 := by
    have hn : nn (0 : Oct) = 0 := by simp [nn, ip]
    rw [Em_in (by rw [hn]; exact zero_le_one), smul_zero, ph_id neg_o1_u (by simp [o1]; norm_num)]
    have h : ip (0 : Oct) 0 = 0 := by simp [ip]
    rw [sig, h, sub_zero, Real.sqrt_one]
    show _ * sp2 e0 e0 = _
    rw [sp2_self e0_u, mul_one]
  rw [h0]
  let v : I → Oct := fun t => (1 - 2 * t.1) • o1 + (t.1 * (1 - t.1)) • oi
  have hv : ∀ t, v t ≠ 0 := by
    intro t h
    have a1 := congrArg (fun y : Oct => y.1.re) h
    have a2 := congrArg (fun y : Oct => y.1.imI) h
    simp [v, o1, oi] at a1 a2
    rcases a2 with a2 | a2
    · rw [a2] at a1; norm_num at a1
    · have : t.1 = 1 := by linarith
      rw [this] at a1; norm_num at a1
  have hc : Continuous v := by fun_prop
  refine joinedIn_univ.2 ⟨⟨⟨fun t => sp2 (vv 0 (nz (v t))) e1, sp2_cont (iv_cont (nz_cont hc hv)) continuous_const
    (fun t => by rw [bb_iv, nz_unit (hv t)]) fun _ => e1_u⟩, ?_, ?_⟩⟩
  · have : v 0 = o1 := by simp [v]
    show sp2 (vv 0 (nz (v 0))) e1 = 1
    rw [this, nz_of_unit o1_u]; exact sp2_self e1_u
  · have : v 1 = -o1 := by simp [v]; module
    show sp2 (vv 0 (nz (v 1))) e1 = _
    rw [this, nz_of_unit neg_o1_u]

end EMap
end OMAX

/-! ### M7c -/
open MeasureTheory Set Topology

namespace OMAX
section Pairs
open OMA.S_mo_359188
open scoped Quaternion unitInterval

abbrev C9 := Fin 9 → ℂ
def cv (v : V) : C9 := fun i => (v i : ℂ)
def dt (u : V) (z : C9) : ℂ := ∑ i, (u i : ℂ) * z i
lemma dt_cv (u v : V) : dt u (cv v) = (bb u v : ℂ) := by
  simp only [dt, cv, bb, ip, oo, Fin.sum_univ_succ, Fin.sum_univ_zero]
  push_cast
  ring_nf
lemma dt_add (u : V) (y z : C9) : dt u (y + z) = dt u y + dt u z := by
  simp only [dt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma dt_smul (u : V) (c : ℂ) (z : C9) : dt u (c • z) = c * dt u z := by
  simp only [dt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
lemma dt_zero (u : V) : dt u 0 = 0 := by simp [dt]

noncomputable def PF (h : V) (a b : ℝ) : C9 := (a : ℂ) • cv e0 + (-(Complex.I * (1 - b))) • cv h
noncomputable def PS (h w : V) (a b : ℝ) : C9 :=
  cv w + (-(a ^ 2 * w 0 + Complex.I * b * w 0 * h 0)) • cv e0 + (Complex.I * a * w 0) • cv h

lemma bb_e0' (v : V) : bb e0 v = v 0 := by rw [bb_comm, bb_e0]

lemma pair_ind {h w : V} (hh : bb h h = 1) (hw : bb w w = 1) (hhw : bb h w = 0) {a b : ℝ} (hab : b = 0 ∨ a = 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {α β : ℂ} (H : α • PF h a b + β • PS h w a b = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = α * a - β * (a ^ 2 * w 0 + Complex.I * b * w 0 * h 0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = -(Complex.I * (1 - b)) * α + Complex.I * a * w 0 * β := ⟨_, rfl⟩
  have H' : p • cv e0 + q • cv h + β • cv w = 0 := by
    rw [← H, PF, PS, hp, hq]; module
  have E1 : p * h 0 + q = 0 := by
    have := congrArg (dt h) H'
    rw [dt_add, dt_add, dt_smul, dt_smul, dt_smul, dt_cv, dt_cv, dt_cv, dt_zero, hh, hhw, bb_e0] at this
    simpa using this
  have E2 : p * w 0 + β = 0 := by
    have := congrArg (dt w) H'
    rw [dt_add, dt_add, dt_smul, dt_smul, dt_smul, dt_cv, dt_cv, dt_cv, dt_zero, hw, bb_comm w h, hhw, bb_e0] at this
    simpa using this
  have E3 : p + q * h 0 + β * w 0 = 0 := by
    have := congrArg (dt e0) H'
    rw [dt_add, dt_add, dt_smul, dt_smul, dt_smul, dt_cv, dt_cv, dt_cv, dt_zero, e0_u, bb_e0', bb_e0'] at this
    simpa using this
  rcases hab with rfl | rfl
  · obtain ⟨α', hα⟩ : ∃ α' : ℂ, α' = α - a * w 0 * β := ⟨_, rfl⟩
    have h1 : α' * (a * h 0 - Complex.I) = 0 := by
      rw [← E1, hp, hq, hα]; push_cast; ring
    have h2 : (a * h 0 - Complex.I : ℂ) ≠ 0 := by
      intro h3; have := congrArg Complex.im h3; simp at this
    have h3 := (mul_eq_zero.1 h1).resolve_right h2
    have h4 : p = 0 := by
      have : p = a * α' := by rw [hp, hα]; push_cast; ring
      rw [this, h3, mul_zero]
    rw [h4, zero_mul, zero_add] at E2
    refine ⟨?_, E2⟩
    rw [E2, mul_zero, sub_zero] at hα; rw [← hα, h3]
  · by_cases hp0 : p = 0
    · rw [hp0, zero_mul, zero_add] at E2
      rw [E2, hp0] at hp
      exact ⟨by simpa using hp.symm, E2⟩
    · exfalso
      have e2 : β = -(p * w 0) := by linear_combination E2
      have e1 : q = -(p * h 0) := by linear_combination E1
      have k1 : p * (1 - (h 0) ^ 2 - (w 0) ^ 2 : ℂ) = 0 := by rw [← E3, e1, e2]; ring
      have k2 := (mul_eq_zero.1 k1).resolve_left hp0
      have k2' : 1 - (h 0) ^ 2 - (w 0) ^ 2 = 0 := by exact_mod_cast k2
      have e3 : α = p + β * (w 0 + Complex.I * b * w 0 * h 0) := by rw [hp]; push_cast; ring
      have k3 : p * (h 0 - (Complex.I * (1 - b) * (1 - (w 0) ^ 2 - Complex.I * b * h 0 * (w 0) ^ 2) + Complex.I * (w 0) ^ 2)) = 0 := by
        rw [e3, e1, e2] at hq
        push_cast at hq
        linear_combination -hq
      have k4 := (mul_eq_zero.1 k3).resolve_left hp0
      have k5 := congrArg Complex.im k4
      have k6 := congrArg Complex.re k4
      simp [pow_two] at k5 k6
      have n1 : 0 ≤ (1 - b) * (h 0) ^ 2 := by have := sq_nonneg (h 0); nlinarith
      have n2 : (w 0) ^ 2 = 0 := by nlinarith [sq_nonneg (w 0)]
      have n3 : w 0 = 0 := by simpa using n2
      rw [n3] at k5 k6 k2'
      simp at k5 k6 k2'
      rw [k6] at k2'; norm_num at k2'

/-- the transferred vector -/
noncomputable def mm (p : V × V) : C9 := cv p.2 + (-(p.2 0 + Complex.I * p.2 0 * p.1 0)) • cv e0 + (Complex.I * p.2 0) • cv p.1
lemma PS_one (h w : V) : PS h w 1 1 = mm (h, w) := by simp only [PS, mm]; congr 2 <;> · push_cast; ring_nf
lemma PF_one (h : V) : PF h 1 1 = cv e0 := by simp [PF]
lemma mm_e0 {w : V} (hw : w 0 = 0) : mm (e0, w) = cv w := by simp [mm, hw]
lemma cv_cont : Continuous cv := by unfold cv; fun_prop

/-! the unit section of the cone -/
def pr (μ : Fin 4 → ℂ) : Fin 3 → ℂ := ![μ 0, μ 1, μ 2]
noncomputable def NN (μ : Fin 4 → ℂ) : ℝ := ‖pr μ‖ + ‖μ 3‖
abbrev X6 := {μ : Fin 4 → ℂ // NN μ = 1 ∧ μ ∈ Cone}
lemma pr_cont : Continuous pr := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pr] <;> fun_prop
lemma NN_cont : Continuous NN := pr_cont.norm.add (continuous_apply 3).norm
lemma pr_smul (c : ℂ) (μ : Fin 4 → ℂ) : pr (c • μ) = c • pr μ := by
  funext i; fin_cases i <;> simp [pr]
lemma NN_smul (c : ℂ) (μ : Fin 4 → ℂ) : NN (c • μ) = ‖c‖ * NN μ := by
  rw [NN, NN, pr_smul, norm_smul, Pi.smul_apply, norm_smul]; ring
lemma NN_eq_zero {μ : Fin 4 → ℂ} (h : NN μ = 0) : μ = 0 := by
  have h1 := norm_nonneg (pr μ)
  have h2 := norm_nonneg (μ 3)
  have h3 : pr μ = 0 := norm_eq_zero.1 (by unfold NN at h; linarith)
  have h4 : μ 3 = 0 := norm_eq_zero.1 (by unfold NN at h; linarith)
  funext i
  fin_cases i
  · exact congrFun h3 0
  · exact congrFun h3 1
  · exact congrFun h3 2
  · exact h4
lemma NN_nonneg (μ : Fin 4 → ℂ) : 0 ≤ NN μ := add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma Cone_closed : IsClosed Cone := by
  unfold Cone
  exact isClosed_eq (by fun_prop) (Complex.continuous_ofReal.comp (by fun_prop))
lemma Cone_smul {w : ℂ} (hw : w ^ 3 = 1) {μ : Fin 4 → ℂ} (h : μ ∈ Cone) : w • μ ∈ Cone := by
  have h1 : (μ 3) ^ 3 = ((‖μ 3‖ ^ 3 : ℝ) : ℂ) := h
  show (w • μ 3) ^ 3 = ((‖w • μ 3‖ ^ 3 : ℝ) : ℂ)
  rw [norm_smul, norm_w hw, one_mul, smul_eq_mul, mul_pow, hw, one_mul, h1]
lemma Cone_rsmul {r : ℝ} (hr : 0 ≤ r) {μ : Fin 4 → ℂ} (h : μ ∈ Cone) : (r : ℂ) • μ ∈ Cone := by
  have h1 : (μ 3) ^ 3 = ((‖μ 3‖ ^ 3 : ℝ) : ℂ) := h
  show ((r : ℂ) • μ 3) ^ 3 = ((‖(r : ℂ) • μ 3‖ ^ 3 : ℝ) : ℂ)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, smul_eq_mul, mul_pow, h1]; push_cast; ring

instance X6_compact : CompactSpace X6 := by
  have : IsCompact {μ : Fin 4 → ℂ | NN μ = 1 ∧ μ ∈ Cone} := ?_
  · exact isCompact_iff_compactSpace.1 this
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq NN_cont continuous_const).inter Cone_closed) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℂ)) (r := 1)).subset ?_
  rintro μ ⟨hμ, -⟩
  have h1 := norm_nonneg (pr μ)
  have h2 := norm_nonneg (μ 3)
  unfold NN at hμ
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have h3 : ∀ i, ‖pr μ i‖ ≤ 1 := fun i => (norm_le_pi_norm _ i).trans (by linarith)
  intro i
  fin_cases i
  · exact h3 0
  · exact h3 1
  · exact h3 2
  · show ‖μ 3‖ ≤ 1; linarith

/-! the first family -/
noncomputable def uu (μ : Fin 4 → ℂ) : ℝ := max ‖μ 1‖ ‖μ 2‖
lemma uu_cont : Continuous uu := by unfold uu; fun_prop
noncomputable def clI (x : ℝ) : I := ⟨clamp x, clamp_mem x⟩
lemma clI_cont : Continuous clI := clamp_cont.subtype_mk _

noncomputable def e2 : V := vv 0 oi
noncomputable def e3 : V := vv 0 oj

/-- parameter of the path of pairs -/
noncomputable def sp (μ : Fin 4 → ℂ) : ℝ := 3 * clamp (1 - 2 * uu μ)
lemma sp_cont : Continuous sp := by unfold sp; exact continuous_const.mul (clamp_cont.comp (continuous_const.sub (continuous_const.mul uu_cont)))

variable {Y : Type} [TopologicalSpace Y]
noncomputable def Psi (f : C(Y, Spin9)) (y : Y) (γ : C(I, Base)) (μ : Fin 4 → ℂ) : C9 :=
  μ 0 • PF (WW (γ (clI (sp μ)))).1 (clamp (sp μ - 1)) (clamp (sp μ - 2)) +
  μ 3 • PS (WW (γ (clI (sp μ)))).1 (WW (γ (clI (sp μ)))).2 (clamp (sp μ - 1)) (clamp (sp μ - 2)) +
  ((max 0 (2 * uu μ - 1) : ℝ) : ℂ) • (μ 1 • cv (act (f y) e2) + μ 2 • cv (act (f y) e3))

lemma Psi_cont (f : C(Y, Spin9)) : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => Psi f p.1.1 p.1.2 p.2 := by
  have c1 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => sp p.2 := sp_cont.comp continuous_snd
  have c2 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => WW (p.1.2 (clI (sp p.2))) :=
    WW_cont.comp ((continuous_snd.comp continuous_fst).eval (clI_cont.comp c1))
  have c3 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => clamp (sp p.2 - 1) := clamp_cont.comp (c1.sub continuous_const)
  have c4 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => clamp (sp p.2 - 2) := clamp_cont.comp (c1.sub continuous_const)
  have c3' := Complex.continuous_ofReal.comp c3
  have c4' := Complex.continuous_ofReal.comp c4
  have h1 := cv_cont.comp (continuous_fst.comp c2)
  have h2 := cv_cont.comp (continuous_snd.comp c2)
  have h3 := Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_fst.comp c2))
  have h4 := Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_snd.comp c2))
  have h5 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => cv (act (f p.1.1) e2) :=
    cv_cont.comp ((act_cont _).comp (f.continuous.comp (continuous_fst.comp continuous_fst)))
  have h6 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => cv (act (f p.1.1) e3) :=
    cv_cont.comp ((act_cont _).comp (f.continuous.comp (continuous_fst.comp continuous_fst)))
  have h7 : Continuous fun p : (Y × C(I, Base)) × (Fin 4 → ℂ) => ((max 0 (2 * uu p.2 - 1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.max ((continuous_const.mul (uu_cont.comp continuous_snd)).sub continuous_const))
  simp only [Function.comp_def] at c3' c4' h1 h2 h3 h4
  unfold Psi PF PS
  fun_prop

lemma uu_smul {w : ℂ} (hw : ‖w‖ = 1) (μ : Fin 4 → ℂ) : uu (w • μ) = uu μ := by simp [uu, hw]
lemma Psi_equi (f : C(Y, Spin9)) (y : Y) (γ : C(I, Base)) {w : ℂ} (hw : ‖w‖ = 1) (μ : Fin 4 → ℂ) : Psi f y γ (w • μ) = w • Psi f y γ μ := by
  simp only [Psi, sp, uu_smul hw, Pi.smul_apply, smul_eq_mul]; module

lemma act_e (g : Spin9) (u v : V) : dt (act g u) (cv (act g v)) = (bb u v : ℂ) := by rw [dt_cv, act_bb]

lemma Psi_ne (f : C(Y, Spin9)) (y : Y) (γ : C(I, Base)) (hγ : γ 0 = project (f y)) (μ : X6) : Psi f y γ μ.1 ≠ 0 := by
  obtain ⟨μ, hN, -⟩ := μ
  intro H
  replace H : Psi f y γ μ = 0 := H
  by_cases hu : uu μ ≤ 1 / 2
  · have h1 : max 0 (2 * uu μ - 1) = 0 := max_eq_left (by linarith)
    rw [Psi, h1, Complex.ofReal_zero, zero_smul, add_zero] at H
    obtain ⟨a1, a2, a3⟩ := WW_ortho (γ (clI (sp μ)))
    have h3 : clamp (sp μ - 2) = 0 ∨ clamp (sp μ - 1) = 1 := by
      rcases le_total (sp μ) 2 with h | h
      · exact Or.inl (clamp_zero (by linarith))
      · exact Or.inr (clamp_one (by linarith))
    obtain ⟨b1, b2⟩ := pair_ind a1 a2 a3 h3 (clamp_mem _).1 (clamp_mem _).2 H
    have h4 : ‖pr μ‖ ≤ 1 / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · show ‖μ 0‖ ≤ _; rw [b1]; simp
      · exact (le_max_left _ _).trans hu
      · exact (le_max_right _ _).trans hu
    rw [NN, b2, norm_zero] at hN; linarith
  · have h1 : 0 < 2 * uu μ - 1 := by linarith
    have h2 : sp μ = 0 := by rw [sp, clamp_zero (by linarith), mul_zero]
    have h3 : clI 0 = 0 := Subtype.ext (clamp_zero le_rfl)
    rw [Psi, h2, h3, hγ, WW_proj, max_eq_right h1.le, clamp_zero (by norm_num), clamp_zero (by norm_num)] at H
    set g := f y
    set k := ((2 * uu μ - 1 : ℝ) : ℂ)
    have hk : k ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    have H' : (-(Complex.I * μ 0)) • cv (act g e0) + (μ 3) • cv (act g e1) + (k * μ 1) • cv (act g e2) + (k * μ 2) • cv (act g e3) = 0 := by
      rw [← H]; simp only [PF, PS, Complex.ofReal_zero]; module
    have b01 : bb e0 e1 = 0 := by rw [bb_e0']; rfl
    have b02 : bb e0 e2 = 0 := by rw [bb_e0']; rfl
    have b03 : bb e0 e3 = 0 := by rw [bb_e0']; rfl
    have b12 : bb e1 e2 = 0 := by rw [e1, e2, bb_iv]; simp [ip, o1, oi]
    have b13 : bb e1 e3 = 0 := by rw [e1, e3, bb_iv]; simp [ip, o1, oj]
    have b23 : bb e2 e3 = 0 := by rw [e2, e3, bb_iv]; simp [ip, oi, oj]
    have b22 : bb e2 e2 = 1 := by rw [e2, bb_iv, oi_u]
    have b33 : bb e3 e3 = 1 := by rw [e3, bb_iv, oj_u]
    have T : ∀ u, dt (act g u) (0 : C9) = -(Complex.I * μ 0) * bb u e0 + μ 3 * bb u e1 + k * μ 1 * bb u e2 + k * μ 2 * bb u e3 := by
      intro u
      rw [← H']; simp only [dt_add, dt_smul, act_e]
    have t0 := T e0; have t1 := T e1; have t2 := T e2; have t3 := T e3
    rw [dt_zero, e0_u, b01, b02, b03] at t0
    rw [dt_zero, bb_comm e1 e0, b01, e1_u, b12, b13] at t1
    rw [dt_zero, bb_comm e2 e0, b02, bb_comm e2 e1, b12, b22, b23] at t2
    rw [dt_zero, bb_comm e3 e0, b03, bb_comm e3 e1, b13, bb_comm e3 e2, b23, b33] at t3
    simp [hk] at t0 t1 t2 t3
    have : uu μ = 0 := by simp [uu, t2, t3]
    linarith

lemma Psi_X2 (f : C(Y, Spin9)) (y : Y) (γ : C(I, Base)) {μ : Fin 4 → ℂ} (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    Psi f y γ μ = μ 0 • cv e0 + μ 3 • mm (WW (γ 1)) := by
  have h3 : uu μ = 0 := by simp [uu, h1, h2]
  have h4 : sp μ = 3 := by rw [sp, h3, clamp_one (by norm_num)]; norm_num
  have h5 : clI 3 = 1 := Subtype.ext (clamp_one (by norm_num))
  rw [Psi, h4, h5, h3, clamp_one (by norm_num), clamp_one (by norm_num), PF_one, PS_one, h1, h2, max_eq_left (by norm_num)]
  simp

/-- the constant embedding -/
noncomputable def io (μ : Fin 4 → ℂ) : C9 := μ 0 • cv e0 + (Complex.I * μ 3) • cv e2 + μ 1 • cv e3 + μ 2 • cv (vv 0 ok)
lemma io_cont : Continuous io := by unfold io; fun_prop
lemma io_smul (w : ℂ) (μ : Fin 4 → ℂ) : io (w • μ) = w • io μ := by
  simp only [io, Pi.smul_apply, smul_eq_mul]; module
lemma io_eq_zero {μ : Fin 4 → ℂ} (h : io μ = 0) : μ = 0 := by
  have a0 := congrFun h 0
  have a2 := congrFun h 2
  have a3 := congrFun h 3
  have a4 := congrFun h 4
  simp [io, cv, e0, e2, e3, vv, oi, oj, ok] at a0 a2 a3 a4
  funext i; fin_cases i <;> assumption
lemma io_X2 {μ : Fin 4 → ℂ} (h1 : μ 1 = 0) (h2 : μ 2 = 0) : io μ = μ 0 • cv e0 + μ 3 • (Complex.I • cv e2) := by
  rw [io, h1, h2]; module

/-- the interpolation of directions -/
noncomputable def ka (t : ℝ) (u : Oct) : C9 := ((1 - t : ℝ) : ℂ) • cv (vv 0 u) + ((t : ℂ) * Complex.I) • cv e2
lemma ka_cont : Continuous fun p : ℝ × Oct => ka p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × Oct => cv (vv 0 p.2) := cv_cont.comp (iv_cont continuous_snd)
  unfold ka
  exact ((Complex.continuous_ofReal.comp (by fun_prop)).smul h1).add (((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).smul continuous_const)
lemma ka_zero (u : Oct) : ka 0 u = cv (vv 0 u) := by simp [ka]
lemma ka_one (u : Oct) : ka 1 u = Complex.I • cv e2 := by simp [ka]
lemma ka_0 (t : ℝ) (u : Oct) : ka t u 0 = 0 := by simp [ka, cv, vv, e2]
lemma ka_ne {t : ℝ} {u : Oct} (hu : ip u u = 1) : ka t u ≠ 0 := by
  intro h
  have h1 : (1 - t) • vv 0 u = 0 := by
    funext i; have := congrArg Complex.re (congrFun h i); simpa [ka, cv] using this
  have h2 : t • e2 = 0 := by
    funext i; have := congrArg Complex.im (congrFun h i); simpa [ka, cv] using this
  have h3 := congrFun h2 2
  have h4 : t = 0 := by simpa [e2, vv, oi] using h3
  rw [h4, sub_zero, one_smul] at h1
  have h5 := bb_iv u u
  rw [h1, hu] at h5; simp [bb, ip, oo] at h5
lemma axis_ne {a b : ℂ} {v : C9} (h0 : v 0 = 0) (hv : v ≠ 0) (h : a • cv e0 + b • v = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrFun h 0
  have ha : a = 0 := by simpa [cv, e0, vv, h0] using h1
  rw [ha, zero_smul, zero_add] at h
  exact ⟨ha, (smul_eq_zero.1 h).resolve_right hv⟩

end Pairs
end OMAX

/-! ### M7d -/
open MeasureTheory Set Topology

namespace OMAX
section Hemi
open OMA.S_mo_359188
open scoped Quaternion unitInterval

/-- first imaginary coordinate -/
def ci (u : S7) : ℝ := u.1.1.imI
lemma ci_cont : Continuous ci := Quaternion.continuous_imI.comp (continuous_fst.comp continuous_subtype_val)

noncomputable def ctime (ε : ℝ) (u : S7) (t : ℝ) : ℝ := clamp (2 + 4 * (ε * ci u)) * clamp t
noncomputable def cvec (ε : ℝ) (u : S7) (t : ℝ) : Oct :=
  (1 - ctime ε u t) • u.1 + ctime ε u t • o1 + (2 * ctime ε u t * (1 - ctime ε u t) * ε) • oi

lemma cvec_ne {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : S7) (t : ℝ) : cvec ε u t ≠ 0 := by
  intro h
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := clamp_mem (2 + 4 * (ε * ci u))
  obtain ⟨h3, h4⟩ := clamp_mem t
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ctime ε u t := ⟨_, rfl⟩
  have t0 : 0 ≤ τ := by rw [hτ]; exact mul_nonneg h1 h3
  have t1 : τ ≤ 1 := by rw [hτ]; exact mul_le_one₀ h2 h3 h4
  rw [cvec, ← hτ] at h
  have a1 : (1 - τ) * ci u + 2 * τ * (1 - τ) * ε = 0 := by
    have := congrArg (fun y : Oct => y.1.imI) h
    simpa [o1, oi, ci] using this
  have a2 : (1 - τ) • u.1 = (-τ) • o1 + (-(2 * τ * (1 - τ) * ε)) • oi := by
    rw [← sub_eq_zero, ← h]; module
  have a3 := congrArg (fun y => ip y y) a2
  have o : ip o1 oi = 0 := by simp [ip, o1, oi]
  simp only [ip_smul_smul, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, u.2, o1_u, oi_u, o, ip_comm oi o1] at a3
  have a4 : (1 - τ) ^ 2 = τ ^ 2 + 4 * τ ^ 2 * (1 - τ) ^ 2 := by
    have : (2 * τ * (1 - τ) * ε) ^ 2 = 4 * τ ^ 2 * (1 - τ) ^ 2 * (ε * ε) := by ring
    rw [hε2] at this; linarith
  by_cases hv : ε * ci u ≤ -1/2
  · have : τ = 0 := by rw [hτ, ctime, clamp_zero (by linarith), zero_mul]
    rw [this] at a4; norm_num at a4
  · have a5 : (1 - τ) * (ε * ci u + 2 * τ) = 0 := by
      have : (1 - τ) * (ε * ci u + 2 * τ) = ε * ((1 - τ) * ci u + 2 * τ * (1 - τ) * ε) + 2 * τ * (1 - τ) * (1 - ε * ε) := by ring
      rw [this, a1, hε2]; ring
    rcases mul_eq_zero.1 a5 with a6 | a6
    · have : τ = 1 := by linarith
      rw [this] at a4; norm_num at a4
    · have b1 : τ < 1 / 4 := by push Not at hv; linarith
      have b2 : 9 / 16 ≤ (1 - τ) ^ 2 := by nlinarith
      have b3 : τ ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith

variable {ε : ℝ}
noncomputable def cu (hε : ε = 1 ∨ ε = -1) (u : S7) (t : ℝ) : S7 := ⟨nz (cvec ε u t), nz_unit (cvec_ne hε u t)⟩
lemma cvec_aux {X : Type*} [TopologicalSpace X] {τ : X → ℝ} {u : X → Oct} (hτ : Continuous τ) (hu : Continuous u) (ε : ℝ) :
    Continuous fun x => (1 - τ x) • u x + τ x • o1 + (2 * τ x * (1 - τ x) * ε) • oi := by fun_prop
lemma ctime_cont : Continuous fun p : S7 × ℝ => ctime ε p.1 p.2 := by
  have h1 : Continuous fun p : S7 × ℝ => 2 + 4 * (ε * ci p.1) :=
    continuous_const.add (continuous_const.mul (continuous_const.mul (ci_cont.comp continuous_fst)))
  exact (clamp_cont.comp h1).mul (clamp_cont.comp continuous_snd)
lemma cu_cont (hε : ε = 1 ∨ ε = -1) : Continuous fun p : S7 × ℝ => cu hε p.1 p.2 := by
  have c1 : Continuous fun p : S7 × ℝ => p.1.1 := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun p : S7 × ℝ => cvec ε p.1 p.2 := cvec_aux ctime_cont c1 ε
  exact (nz_cont c2 fun p => cvec_ne hε p.1 p.2).subtype_mk _
lemma jc_cont (hε : ε = 1 ∨ ε = -1) {X : Type*} [TopologicalSpace X] {u : X → S7} {t : X → ℝ} (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x => jj (cu hε (u x) (t x)) := by
  have h1 : Continuous fun x => (u x, t x) := hu.prodMk ht
  have h2 := jj_cont.comp ((cu_cont hε).comp h1)
  exact h2
lemma ge_cont {X : Type*} [TopologicalSpace X] {γ : X → C(I, Base)} {t : X → ℝ} (hγ : Continuous γ) (ht : Continuous t) :
    Continuous fun x => γ x (clI (t x)) := by
  have h1 : Continuous fun x => clI (t x) := clI_cont.comp ht
  exact hγ.eval h1
lemma cu_zero (hε : ε = 1 ∨ ε = -1) (u : S7) {t : ℝ} (ht : t ≤ 0) : cu hε u t = u := by
  have : ctime ε u t = 0 := by rw [ctime, clamp_zero ht, mul_zero]
  apply Subtype.ext
  show nz (cvec ε u t) = u.1
  rw [cvec, this]
  simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero, zero_mul]
  exact nz_of_unit u.2
lemma cu_one (hε : ε = 1 ∨ ε = -1) (u : S7) (hu : -1/4 ≤ ε * ci u) {t : ℝ} (ht : 1 ≤ t) : cu hε u t = ⟨o1, o1_u⟩ := by
  have : ctime ε u t = 1 := by rw [ctime, clamp_one ht, clamp_one (by linarith), mul_one]
  apply Subtype.ext
  show nz (cvec ε u t) = o1
  rw [cvec, this]
  simp only [sub_self, zero_smul, one_smul, zero_add, mul_zero, zero_mul, add_zero]
  exact nz_of_unit o1_u

variable {Y : Type} [TopologicalSpace Y]
abbrev AA (f : C(Y, Spin9)) := {a : (Y × C(I, Base)) × S7 // a.1.2 0 = project (f a.1.1) ∧ a.1.2 1 = jj a.2}
variable {f : C(Y, Spin9)}

lemma clI_of (t : I) : clI t.1 = t := Subtype.ext (by
  show clamp t.1 = t.1
  rw [clamp, min_eq_right t.2.2, max_eq_right t.2.1])
lemma clI_zero {x : ℝ} (h : x ≤ 0) : clI x = 0 := Subtype.ext (clamp_zero h)
lemma clI_one {x : ℝ} (h : 1 ≤ x) : clI x = 1 := Subtype.ext (clamp_one h)

/-- the path going along gamma, then out and back -/
noncomputable def lamF (hε : ε = 1 ∨ ε = -1) (r : I) (a : AA f) (t : I) : Base :=
  if (1 + 2 * r.1) * t.1 ≤ 1 then a.1.1.2 (clI ((1 + 2 * r.1) * t.1))
  else jj (cu hε a.1.2 (min ((1 + 2 * r.1) * t.1 - 1) (1 + 2 * r.1 - (1 + 2 * r.1) * t.1)))

lemma lamF_cont (hε : ε = 1 ∨ ε = -1) : Continuous fun p : (I × AA f) × I => lamF hε p.1.1 p.1.2 p.2 := by
  have cr : Continuous fun p : (I × AA f) × I => p.1.1.1 := by fun_prop
  have ct : Continuous fun p : (I × AA f) × I => p.2.1 := by fun_prop
  have c1 : Continuous fun p : (I × AA f) × I => (1 + 2 * p.1.1.1) * p.2.1 := (continuous_const.add (continuous_const.mul cr)).mul ct
  have ca : Continuous fun p : (I × AA f) × I => p.1.2.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  have cw : Continuous fun p : (I × AA f) × I => p.1.2.1.2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  unfold lamF
  have c3 : Continuous fun p : (I × AA f) × I => min ((1 + 2 * p.1.1.1) * p.2.1 - 1) (1 + 2 * p.1.1.1 - (1 + 2 * p.1.1.1) * p.2.1) :=
    (c1.sub continuous_const).min ((continuous_const.add (continuous_const.mul cr)).sub c1)
  refine Continuous.if_le (ge_cont ca c1) (jc_cont hε cw c3) c1 continuous_const ?_
  intro p hp
  rw [hp, clI_one le_rfl, p.1.2.2.2, cu_zero]
  exact (min_le_left _ _).trans (by norm_num)

noncomputable def lam (hε : ε = 1 ∨ ε = -1) (r : I) (a : AA f) : AA f :=
  ⟨((a.1.1.1, ⟨fun t => lamF hε r a t, (lamF_cont hε).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => ((r, a), t))⟩), a.1.2), by
    constructor
    · show lamF hε r a 0 = _
      rw [lamF, Icc.coe_zero, mul_zero, if_pos zero_le_one, clI_zero le_rfl]; exact a.2.1
    · show lamF hε r a 1 = _
      rw [lamF, Icc.coe_one, mul_one]
      have hr := r.2.1
      split_ifs with h
      · rw [clI_one (by linarith)]; exact a.2.2
      · rw [cu_zero]; exact (min_le_right _ _).trans (by linarith)⟩

lemma lam_cont (hε : ε = 1 ∨ ε = -1) : Continuous fun p : I × AA f => lam hε p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_) (by fun_prop)) _
  exact ContinuousMap.continuous_of_continuous_uncurry _ (lamF_cont hε)

lemma lam_zero (hε : ε = 1 ∨ ε = -1) (a : AA f) : lam hε 0 a = a := by
  refine Subtype.ext (Prod.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)) rfl)
  show lamF hε 0 a t = _
  rw [lamF, Icc.coe_zero, mul_zero, add_zero, one_mul, if_pos t.2.2, clI_of]

/-! passing to the fibre -/
abbrev Hq (f : C(Y, Spin9)) (ε : ℝ) := {a : AA f // -1/4 ≤ ε * ci a.1.2}
abbrev Dq (ε : ℝ) := {u : S7 // -1/4 ≤ ε * ci u}

noncomputable def beF (hε : ε = 1 ∨ ε = -1) (a : AA f) (t : I) : Base :=
  if 2 * t.1 ≤ 1 then a.1.1.2 (clI (2 * t.1)) else jj (cu hε a.1.2 (2 * t.1 - 1))
lemma beF_cont (hε : ε = 1 ∨ ε = -1) : Continuous fun p : AA f × I => beF hε p.1 p.2 := by
  have ct : Continuous fun p : AA f × I => 2 * p.2.1 := by fun_prop
  have ca : Continuous fun p : AA f × I => p.1.1.1.2 := by fun_prop
  have cw : Continuous fun p : AA f × I => p.1.1.2 := by fun_prop
  unfold beF
  refine Continuous.if_le (ge_cont ca ct) (jc_cont hε cw (ct.sub continuous_const)) ct continuous_const ?_
  intro p hp
  rw [hp, clI_one le_rfl, p.1.2.2, cu_zero]; norm_num

noncomputable def be (hε : ε = 1 ∨ ε = -1) (a : Hq f ε) : Fiber (project.comp f) :=
  ⟨(a.1.1.1.1, ⟨fun t => beF hε a.1 t, (beF_cont hε).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => (a.1, t))⟩), by
    constructor
    · show beF hε a.1 0 = _
      rw [beF, Icc.coe_zero, mul_zero, if_pos zero_le_one, clI_zero le_rfl]; exact a.1.2.1
    · show beF hε a.1 1 = _
      rw [beF, Icc.coe_one, mul_one, if_neg (by norm_num), cu_one hε _ a.2 (by norm_num), jj_o1]⟩
lemma be_cont (hε : ε = 1 ∨ ε = -1) : Continuous (be hε : Hq f ε → _) := by
  refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
  exact ContinuousMap.continuous_of_continuous_uncurry _ ((beF_cont hε).comp (by fun_prop : Continuous fun p : Hq f ε × I => (p.1.1, p.2)))

noncomputable def alF (hε : ε = 1 ∨ ε = -1) (u : S7) (z : Fiber (project.comp f)) (t : I) : Base :=
  if 3 * t.1 ≤ 2 then z.1.2 (clI (3 * t.1 / 2)) else jj (cu hε u (3 - 3 * t.1))
lemma alF_cont (hε : ε = 1 ∨ ε = -1) : Continuous fun p : (Dq ε × Fiber (project.comp f)) × I => alF hε p.1.1.1 p.1.2 p.2 := by
  have ct : Continuous fun p : (Dq ε × Fiber (project.comp f)) × I => 3 * p.2.1 := by fun_prop
  have ca : Continuous fun p : (Dq ε × Fiber (project.comp f)) × I => p.1.2.1.2 := by fun_prop
  have cw : Continuous fun p : (Dq ε × Fiber (project.comp f)) × I => p.1.1.1 := by fun_prop
  unfold alF
  refine Continuous.if_le (ge_cont ca (ct.div_const 2)) (jc_cont hε cw (continuous_const.sub ct)) ct continuous_const ?_
  intro p hp
  rw [hp, clI_one (by norm_num), p.1.2.2.2, cu_one hε _ p.1.1.2 (by norm_num), jj_o1]
noncomputable def alp (hε : ε = 1 ∨ ε = -1) (p : Dq ε × Fiber (project.comp f)) : AA f :=
  ⟨((p.2.1.1, ⟨fun t => alF hε p.1.1 p.2 t, (alF_cont hε).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => (p, t))⟩), p.1.1), by
    constructor
    · show alF hε p.1.1 p.2 0 = _
      rw [alF, Icc.coe_zero, mul_zero, if_pos zero_le_two, clI_zero (by norm_num)]; exact p.2.2.1
    · show alF hε p.1.1 p.2 1 = _
      rw [alF, Icc.coe_one, mul_one, if_neg (by norm_num), cu_zero hε _ (by norm_num)]⟩
lemma alp_cont (hε : ε = 1 ∨ ε = -1) : Continuous (alp hε : Dq ε × Fiber (project.comp f) → AA f) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_) (by fun_prop)) _
  exact ContinuousMap.continuous_of_continuous_uncurry _ (alF_cont hε)

lemma clI_val {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clI x).1 = x := by
  show clamp x = _
  rw [clamp, min_eq_right h1, max_eq_right h0]
lemma alF_be (hε : ε = 1 ∨ ε = -1) (a : Hq f ε) (t : I) : alF hε a.1.1.2 (be hε a) t = lamF hε 1 a.1 t := by
  have h0 := t.2.1
  have h3 : (1 : ℝ) + 2 * (1 : I).1 = 3 := by rw [Icc.coe_one]; norm_num
  have e : ∀ s : I, (be hε a).1.2 s = beF hε a.1 s := fun s => rfl
  rw [lamF, h3, alF]
  by_cases h1 : 3 * t.1 ≤ 2
  · rw [if_pos h1, e, beF, clI_val (by linarith) (by linarith), mul_div_cancel₀ _ (two_ne_zero)]
    by_cases h2 : 3 * t.1 ≤ 1
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, min_eq_left (by linarith)]
  · rw [if_neg h1, if_neg (by linarith), min_eq_right (by linarith)]
lemma alp_ap (hε : ε = 1 ∨ ε = -1) (p : Dq ε × Fiber (project.comp f)) (t : I) : (alp hε p).1.1.2 t = alF hε p.1.1 p.2 t := by
  unfold alp; rfl
lemma alp_y (hε : ε = 1 ∨ ε = -1) (p : Dq ε × Fiber (project.comp f)) : (alp hε p).1.1.1 = p.2.1.1 := by unfold alp; rfl
lemma alp_u (hε : ε = 1 ∨ ε = -1) (p : Dq ε × Fiber (project.comp f)) : (alp hε p).1.2 = p.1.1 := by unfold alp; rfl
lemma lam_ap (hε : ε = 1 ∨ ε = -1) (r : I) (a : AA f) (t : I) : (lam hε r a).1.1.2 t = lamF hε r a t := by
  unfold lam; rfl
lemma lam_y (hε : ε = 1 ∨ ε = -1) (r : I) (a : AA f) : (lam hε r a).1.1.1 = a.1.1.1 := by unfold lam; rfl
lemma lam_u (hε : ε = 1 ∨ ε = -1) (r : I) (a : AA f) : (lam hε r a).1.2 = a.1.2 := by unfold lam; rfl
lemma be_y (hε : ε = 1 ∨ ε = -1) (a : Hq f ε) : (be hε a).1.1 = a.1.1.1.1 := by unfold be; rfl
lemma alp_be (hε : ε = 1 ∨ ε = -1) (a : Hq f ε) : alp hε (⟨a.1.1.2, a.2⟩, be hε a) = lam hε 1 a.1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rw [alp_y, lam_y, be_y]
    · apply ContinuousMap.ext
      intro t
      rw [alp_ap, lam_ap, alF_be]
  · rw [alp_u, lam_u]

theorem hemi {N : Type*} [TopologicalSpace N] (f : C(Y, Spin9)) (hε : ε = 1 ∨ ε = -1) (p : C(Fiber (project.comp f), N)) (q : C(N, Fiber (project.comp f)))
    (k : (ContinuousMap.id (Fiber (project.comp f))).Homotopy (q.comp p)) :
    ∃ (g : I × AA f → AA f) (β : {a : AA f // 0 ≤ ε * ci a.1.2} → N) (α : {u : S7 // 0 ≤ ε * ci u} × N → AA f),
      Continuous g ∧ Continuous β ∧ Continuous α ∧ (∀ a, g (0, a) = a) ∧ (∀ t a, (g (t, a)).1.2 = a.1.2) ∧ (∀ u n, (α (u, n)).1.2 = u.1) ∧
      ∀ a (h : 0 ≤ ε * ci a.1.2), g (1, a) = α (⟨a.1.2, h⟩, β ⟨a, h⟩) := by
  classical
  let χ : S7 → I := fun u => clI (1 + 4 * (ε * ci u))
  have cχ : Continuous χ := clI_cont.comp (continuous_const.add (continuous_const.mul (continuous_const.mul ci_cont)))
  let ph2 : I × AA f → AA f := fun x => if h : -1/4 ≤ ε * ci x.2.1.2 then alp hε (⟨x.2.1.2, h⟩, k (x.1 * χ x.2.1.2, be hε ⟨x.2, h⟩)) else lam hε 1 x.2
  have cci : Continuous fun x : I × AA f => ε * ci x.2.1.2 :=
    continuous_const.mul (ci_cont.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have ph2_c : Continuous ph2 := by
    refine glue (A := {x : I × AA f | -1/4 ≤ ε * ci x.2.1.2}) (B := {x : I × AA f | ε * ci x.2.1.2 ≤ -1/4}) (isClosed_le continuous_const cci)
      (isClosed_le cci continuous_const) (fun x => le_total _ (ε * ci x.2.1.2)) ?_ ?_
    · have : (fun x : {x : I × AA f | -1/4 ≤ ε * ci x.2.1.2} => ph2 x.1) =
          fun x => alp hε (⟨x.1.2.1.2, x.2⟩, k (x.1.1 * χ x.1.2.1.2, be hε ⟨x.1.2, x.2⟩)) := funext fun x => dif_pos x.2
      rw [this]
      refine (alp_cont hε).comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (k.continuous.comp (Continuous.prodMk ?_ ?_)))
      · exact (continuous_fst.comp continuous_subtype_val).mul (cχ.comp (by fun_prop))
      · exact (be_cont hε).comp (Continuous.subtype_mk (by fun_prop) _)
    · have : (fun x : {x : I × AA f | ε * ci x.2.1.2 ≤ -1/4} => ph2 x.1) = fun x => lam hε 1 x.1.2 := by
        funext x
        by_cases h : -1/4 ≤ ε * ci x.1.2.1.2
        · have h2 : χ x.1.2.1.2 = 0 := clI_zero (by have := x.2; simp only [mem_ofPred_eq] at this; linarith)
          show ph2 x.1 = _
          rw [show ph2 x.1 = _ from dif_pos h, h2, mul_zero, k.apply_zero]
          exact alp_be hε ⟨x.1.2, h⟩
        · exact dif_neg h
      rw [this]
      exact (lam_cont hε).comp (by fun_prop : Continuous fun x : {x : I × AA f | ε * ci x.2.1.2 ≤ -1/4} => ((1 : I), x.1.2))
  have ph2_0 : ∀ a, ph2 (0, a) = lam hε 1 a := by
    intro a
    by_cases h : -1/4 ≤ ε * ci a.1.2
    · rw [show ph2 (0, a) = _ from dif_pos h, zero_mul, k.apply_zero]; exact alp_be hε ⟨a, h⟩
    · exact dif_neg h
  have ph2_u : ∀ x, (ph2 x).1.2 = x.2.1.2 := by
    intro x
    by_cases h : -1/4 ≤ ε * ci x.2.1.2
    · rw [show ph2 x = _ from dif_pos h]; rfl
    · rw [show ph2 x = _ from dif_neg h]; rfl
  have hq : ∀ {r : ℝ}, 0 ≤ r → -1/4 ≤ r := fun h => by linarith
  refine ⟨fun x => if 2 * x.1.1 ≤ 1 then lam hε (clI (2 * x.1.1)) x.2 else ph2 (clI (2 * x.1.1 - 1), x.2),
    fun a => p (be hε ⟨a.1, hq a.2⟩), fun x => alp hε (⟨x.1.1, hq x.1.2⟩, q x.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c2 : Continuous fun x : I × AA f => 2 * x.1.1 := by fun_prop
    refine Continuous.if_le ((lam_cont hε).comp ((clI_cont.comp c2).prodMk continuous_snd))
      (ph2_c.comp ((clI_cont.comp (c2.sub continuous_const)).prodMk continuous_snd)) c2 continuous_const ?_
    intro x hx
    show lam hε (clI _) _ = ph2 (clI _, _)
    rw [hx, clI_one le_rfl, clI_zero (by norm_num), ph2_0]
  · exact p.continuous.comp ((be_cont hε).comp (Continuous.subtype_mk (by fun_prop) _))
  · exact (alp_cont hε).comp ((Continuous.subtype_mk (by fun_prop) _).prodMk (q.continuous.comp continuous_snd))
  · intro a
    show (if 2 * (0 : I).1 ≤ 1 then lam hε (clI (2 * (0 : I).1)) a else _) = a
    rw [Icc.coe_zero, mul_zero, if_pos zero_le_one, clI_zero le_rfl, lam_zero]
  · intro t a
    show (if 2 * t.1 ≤ 1 then lam hε (clI (2 * t.1)) a else ph2 (clI (2 * t.1 - 1), a)).1.2 = a.1.2
    split_ifs
    · rfl
    · rw [ph2_u]
  · intro u n; rfl
  · intro a h
    show (if 2 * (1 : I).1 ≤ 1 then lam hε (clI (2 * (1 : I).1)) a else ph2 (clI (2 * (1 : I).1 - 1), a)) = _
    rw [Icc.coe_one, mul_one, if_neg (by norm_num), clI_one (by norm_num), show ph2 (1, a) = _ from dif_pos (hq h),
      show χ a.1.2 = 1 from clI_one (by linarith), mul_one, k.apply_one]
    rfl

end Hemi
end OMAX

/-! ### M7e -/
open MeasureTheory Set Topology

namespace OMAX
section Ext

lemma GAct.extend {X W Γ : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group Γ] [Fintype Γ] (S : GAct X W Γ) (hd : ∀ g : X → W, Lip g → Dense (range g)ᶜ)
    (hfree : ∀ x, ∀ g : Γ, g ≠ 1 → S.act g x ≠ x) {D : Set X} (hD : IsClosed D) (hDi : ∀ g, ∀ x ∈ D, S.act g x ∈ D)
    {G : X → W} (hG : Continuous fun x : D => G x) (hGe : ∀ g, ∀ x ∈ D, G (S.act g x) = S.rho g (G x)) (h0 : ∀ x ∈ D, G x ≠ 0) :
    ∃ H : X → W, Continuous H ∧ S.Equi H ∧ (∀ x, H x ≠ 0) ∧ ∀ x ∈ D, H x = G x := by
  have hGo : ContinuousOn G D := continuousOn_iff_continuous_restrict.2 hG
  have hDc : IsCompact D := hD.isCompact
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuousOn hGo
  obtain ⟨G₁, h1c, h1e, -⟩ := tietze_small hD hG (ε := |C| + 1) (by positivity) (fun x => (hC x x.2).trans (by linarith [le_abs_self C]))
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let H₁ : X → W := fun x => (Fintype.card Γ : ℝ)⁻¹ • S.sym G₁ x
  have hSc : Continuous (S.sym G₁) := by
    unfold GAct.sym
    exact continuous_finsetSum _ fun g _ => (S.rho g).continuous.comp (h1c.comp (S.lip_cont _))
  have hH1c : Continuous H₁ := hSc.const_smul _
  have hH1e : S.Equi H₁ := by
    intro g x
    show _ • S.sym G₁ (S.act g x) = _
    rw [S.sym_equi G₁ g x, ← map_smul]
  have hH1D : ∀ x ∈ D, H₁ x = G x := by
    intro x hx
    have h2 : S.sym G₁ x = ∑ _g : Γ, G x := by
      unfold GAct.sym
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [h1e ⟨_, hDi g⁻¹ x hx⟩, hGe g⁻¹ x hx, ← S.mul_rho, mul_inv_cancel, S.one_rho]
    show _ • S.sym G₁ x = _
    rw [h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ x ∈ D, ε ≤ ‖G x‖ := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hm⟩ := hDc.exists_isMinOn h hGo.norm
      exact ⟨‖G x‖, norm_pos_iff.2 (h0 x hx), fun y hy => hm hy⟩
  obtain ⟨H', a1, a2, -, a4, a5⟩ := S.general_position hd hH1c hH1e (fun x _ => hfree x) hε
  exact ⟨H', a1, a2, a4, fun x hx => by rw [a5 x (by rw [hH1D x hx]; exact hεD x hx), hH1D x hx]⟩

lemma null_range {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hr : Module.finrank ℝ E = Module.finrank ℝ W) {O : Set E} (hO : μ O = 0)
    {g : O → W} (hg : Lip g) : μH[(Module.finrank ℝ W : ℝ)] (range g) = 0 := by
  obtain ⟨K, hK⟩ := hg
  have h1 : μH[(Module.finrank ℝ E : ℝ)] O = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ μ hO
  have h2 : μH[(Module.finrank ℝ E : ℝ)] (univ : Set O) = 0 := by
    have := (isometry_subtype_coe (s := O)).hausdorffMeasure_image (d := (Module.finrank ℝ E : ℝ))
      (Or.inl (Nat.cast_nonneg _)) univ
    rw [← this]; simpa using h1
  have h3 := hK.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _) univ
  rw [h2, mul_zero, image_univ, hr] at h3
  exact le_antisymm h3 zero_le

variable {w : ℂ}
lemma cube_root (hw : w ^ 3 = 1) (hw1 : w ≠ 1) {x : ℂ} (hx : x ^ 3 = 1) : ∃ j : Fin 3, x = w ^ j.1 := by
  have h1 : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw1)
  have h2 : (x - 1) * ((x - w) * (x - w ^ 2)) = 0 := by linear_combination hx + (x - x ^ 2) * h1 + (x - 1) * hw
  rcases mul_eq_zero.1 h2 with h | h
  · exact ⟨0, by simpa using sub_eq_zero.1 h⟩
  · rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, by simpa using sub_eq_zero.1 h⟩
    · exact ⟨2, by simpa using sub_eq_zero.1 h⟩

noncomputable def secv (w : ℂ) (j : Fin 3) (l : Fin 3 → ℂ) : Fin 4 → ℂ := ![l 0, l 1, l 2, ((1 - ‖l‖ : ℝ) : ℂ) * w ^ j.1]
lemma secv_mem (hw : w ^ 3 = 1) (j : Fin 3) {l : Fin 3 → ℂ} (hl : ‖l‖ ≤ 1) : NN (secv w j l) = 1 ∧ secv w j l ∈ Cone := by
  have h1 : ‖w ^ j.1‖ = 1 := by rw [norm_pow, norm_w hw, one_pow]
  have h2 : pr (secv w j l) = l := by funext i; fin_cases i <;> rfl
  have h3 : ‖secv w j l 3‖ = 1 - ‖l‖ := by
    show ‖((1 - ‖l‖ : ℝ) : ℂ) * w ^ j.1‖ = _
    rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨by rw [NN, h2, h3]; ring, ?_⟩
  show (secv w j l 3) ^ 3 = ((‖secv w j l 3‖ ^ 3 : ℝ) : ℂ)
  rw [h3]
  show (((1 - ‖l‖ : ℝ) : ℂ) * w ^ j.1) ^ 3 = _
  rw [mul_pow, ← pow_mul, mul_comm j.1 3, pow_mul, hw, one_pow, mul_one]; push_cast; rfl
lemma secv_lip (hw : w ^ 3 = 1) (j : Fin 3) : LipschitzWith 1 (secv w j) := by
  refine LipschitzWith.of_dist_le_mul fun l l' => ?_
  have h1 : ‖w ^ j.1‖ = 1 := by rw [norm_pow, norm_w hw, one_pow]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  have h2 : ∀ i, ‖l i - l' i‖ ≤ ‖l - l'‖ := fun i => norm_le_pi_norm (l - l') i
  intro i
  fin_cases i
  · exact h2 0
  · exact h2 1
  · exact h2 2
  · show ‖((1 - ‖l‖ : ℝ) : ℂ) * w ^ j.1 - ((1 - ‖l'‖ : ℝ) : ℂ) * w ^ j.1‖ ≤ _
    rw [← sub_mul, norm_mul, h1, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 1 - ‖l‖ - (1 - ‖l'‖) = -(‖l‖ - ‖l'‖) by ring, abs_neg]
    exact abs_norm_sub_norm_le _ _
lemma secv_surj (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (μ : X6) : ∃ (j : Fin 3) (l : Fin 3 → ℂ), ‖l‖ ≤ 1 ∧ secv w j l = μ.1 := by
  obtain ⟨μ, hN, hc⟩ := μ
  have hc' : (μ 3) ^ 3 = ((‖μ 3‖ ^ 3 : ℝ) : ℂ) := hc
  have hp := norm_nonneg (μ 3)
  unfold NN at hN
  have h1 : ∃ j : Fin 3, μ 3 = (‖μ 3‖ : ℂ) * w ^ j.1 := by
    by_cases h : μ 3 = 0
    · exact ⟨0, by simp [h]⟩
    · have h2 : (‖μ 3‖ : ℂ) ≠ 0 := by simpa using h
      obtain ⟨j, hj⟩ := cube_root hw hw1 (x := μ 3 / ‖μ 3‖) (by rw [div_pow, hc']; push_cast; exact div_self (pow_ne_zero _ h2))
      exact ⟨j, by rw [← hj]; field_simp⟩
  obtain ⟨j, hj⟩ := h1
  refine ⟨j, pr μ, by linarith, ?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show ((1 - ‖pr μ‖ : ℝ) : ℂ) * w ^ j.1 = μ 3
    rw [show 1 - ‖pr μ‖ = ‖μ 3‖ by linarith, ← hj]

lemma dens {K E : Type*} [MetricSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 12) {O : Set E} (hO : ν O = 0) {q : O → K} (hq : Lip q) (hs : Function.Surjective q)
    (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (g : K × X6 → C9) (hg : Lip g) : Dense (range g)ᶜ := by
  let O' : Set (E × (Fin 3 → ℂ)) := O ×ˢ Metric.closedBall 0 1
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : (ν.prod (volume : Measure (Fin 3 → ℂ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hnull : (ν.prod (volume : Measure (Fin 3 → ℂ))) O' = 0 := by rw [Measure.prod_prod, hO, zero_mul]
  let s : Fin 3 → O' → X6 := fun j p => ⟨secv w j p.1.2, secv_mem hw j (by have := p.2.2; rwa [mem_closedBall_zero_iff] at this)⟩
  let gg : Fin 3 → O' → C9 := fun j p => g (q ⟨p.1.1, p.2.1⟩, s j p)
  have hr : Module.finrank ℝ (E × (Fin 3 → ℂ)) = Module.finrank ℝ C9 := by
    rw [Module.finrank_prod, hE, Module.finrank_pi_fintype, Module.finrank_pi_fintype]; simp
  have hl : ∀ j, Lip (gg j) := by
    intro j
    obtain ⟨C, hC⟩ := hq
    have h1 : LipschitzWith C fun p : O' => q ⟨p.1.1, p.2.1⟩ := by
      have : LipschitzWith 1 fun p : O' => (⟨p.1.1, p.2.1⟩ : O) :=
        ((LipschitzWith.prod_fst.comp (LipschitzWith.subtype_val O')).weaken (by simp)).subtype_mk _
      have h := hC.comp this
      rw [mul_one] at h; exact h
    have h2 : LipschitzWith 1 (s j) := by
      have := ((secv_lip hw j).comp (LipschitzWith.prod_snd.comp (LipschitzWith.subtype_val O'))).weaken (K' := 1) (by simp)
      exact this.subtype_mk _
    exact hg.comp ⟨_, h1.prodMk h2⟩
  have hsub : range g ⊆ ⋃ j, range (gg j) := by
    rintro _ ⟨⟨k, μ⟩, rfl⟩
    obtain ⟨o, rfl⟩ := hs k
    obtain ⟨j, l, hl1, hl2⟩ := secv_surj hw hw1 μ
    refine mem_iUnion.2 ⟨j, ⟨(o.1, l), o.2, by rwa [mem_closedBall_zero_iff]⟩, ?_⟩
    show g (q o, _) = g (q o, μ)
    congr 2
    exact Subtype.ext hl2
  have h4 : μH[(Module.finrank ℝ C9 : ℝ)] (range g) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun j => null_range _ hr hnull (hl j))
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null h4)

end Ext

section Param
open OMA.S_mo_359188
open scoped Quaternion unitInterval

lemma S7_null [MeasurableSpace Oct] [BorelSpace Oct] (ν : Measure Oct) [ν.IsAddHaarMeasure] : ν {u : Oct | ip u u = 1} = 0 := by
  have hc : Convex ℝ {u : Oct | ip u u ≤ 1} := by
    intro u hu v hv a b ha hb hab
    have hu' : ip u u ≤ 1 := hu
    have hv' : ip v v ≤ 1 := hv
    show ip (a • u + b • v) (a • u + b • v) ≤ 1
    have h1 := ip_self_nonneg (u - v)
    simp only [sub_eq_add_neg, ip_add_left, ip_add_right, ip_neg_left, ip_neg_right, ip_comm v u] at h1
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_comm v u]
    have h2 : a * (b * ip u v) ≤ a * (b * ((ip u u + ip v v) / 2)) := by gcongr; linarith
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb]
  refine measure_mono_null ?_ (hc.addHaar_frontier ν)
  intro u hu
  have hu' : ip u u = 1 := hu
  refine ⟨subset_closure hu'.le, fun hi => ?_⟩
  have h1 : Filter.Tendsto (fun s : ℝ => (1 + s) • u) (𝓝 0) (𝓝 ((1 + 0 : ℝ) • u)) := by
    have : Continuous fun s : ℝ => (1 + s) • u := by fun_prop
    exact this.tendsto 0
  rw [add_zero, one_smul] at h1
  have h2 := h1 (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  have h4 : (δ / 2) ∈ Metric.ball (0:ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]; linarith
  have h5 : ip ((1 + δ / 2) • u) ((1 + δ / 2) • u) ≤ 1 := h3 h4
  rw [ip_smul_smul, hu'] at h5
  nlinarith

noncomputable def ang (θ : Fin 3 → ℝ) : ℍ :=
  (Real.cos (θ 0) * Real.cos (θ 1)) • (1 : ℍ) + (Real.cos (θ 0) * Real.sin (θ 1)) • qI + (Real.sin (θ 0) * Real.cos (θ 2)) • qJ +
    (Real.sin (θ 0) * Real.sin (θ 2)) • qK

lemma ang_lip : Lip fun θ : Icc (-4 : Fin 3 → ℝ) 4 => ang θ.1 := by
  have hp : ∀ i : Fin 3, LipschitzWith 1 fun θ : Icc (-4 : Fin 3 → ℝ) 4 => θ.1 i := fun i =>
    ((LipschitzWith.eval i).comp (LipschitzWith.subtype_val _)).weaken (by simp)
  have hc : ∀ i : Fin 3, Lip fun θ : Icc (-4 : Fin 3 → ℝ) 4 => Real.cos (θ.1 i) := fun i => ⟨_, Real.lipschitzWith_cos.comp (hp i)⟩
  have hs : ∀ i : Fin 3, Lip fun θ : Icc (-4 : Fin 3 → ℝ) 4 => Real.sin (θ.1 i) := fun i => ⟨_, Real.lipschitzWith_sin.comp (hp i)⟩
  unfold ang
  exact ((((hc 0).mul (hc 1)).smul_const _).add (((hc 0).mul (hs 1)).smul_const _)).add (((hs 0).mul (hc 2)).smul_const _) |>.add
    (((hs 0).mul (hs 2)).smul_const _)

lemma ang_comp {X : Type*} [PseudoEMetricSpace X] {θ : X → Fin 3 → ℝ} (h : LipschitzWith 1 θ) (hθ : ∀ x, θ x ∈ Icc (-4 : Fin 3 → ℝ) 4) :
    ∃ C, LipschitzWith C fun x => ang (θ x) := by
  obtain ⟨C, hC⟩ := ang_lip
  have h1 : LipschitzWith 1 fun x => (⟨θ x, hθ x⟩ : Icc (-4 : Fin 3 → ℝ) 4) := h.subtype_mk _
  have h2 := hC.comp h1
  exact ⟨_, h2⟩

lemma ang_surj {q : ℍ} (hq : ip ((0, q) : Oct) (0, q) = 1) : ∃ θ ∈ Icc (-4 : Fin 3 → ℝ) 4, ang θ = q := by
  let z1 : ℂ := ⟨q.re, q.imI⟩
  let z2 : ℂ := ⟨q.imJ, q.imK⟩
  let z0 : ℂ := ⟨‖z1‖, ‖z2‖⟩
  have h1 : q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK = 1 := by simpa [ip] using hq
  have n1 : ‖z1‖ * ‖z1‖ = q.re * q.re + q.imI * q.imI := by rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  have n2 : ‖z2‖ * ‖z2‖ = q.imJ * q.imJ + q.imK * q.imK := by rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  have n0 : ‖z0‖ = 1 := by
    have : ‖z0‖ * ‖z0‖ = 1 := by
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
      show ‖z1‖ * ‖z1‖ + ‖z2‖ * ‖z2‖ = 1
      rw [n1, n2]; linarith
    nlinarith [norm_nonneg z0]
  have hb : ∀ z : ℂ, -4 ≤ z.arg ∧ z.arg ≤ 4 := fun z =>
    ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_lt_d2], by linarith [Complex.arg_le_pi z, Real.pi_lt_d2]⟩
  refine ⟨![z0.arg, z1.arg, z2.arg], ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact (hb z0).1
    · exact (hb z1).1
    · exact (hb z2).1
  · intro i; fin_cases i
    · exact (hb z0).2
    · exact (hb z1).2
    · exact (hb z2).2
  · have c0 : Real.cos z0.arg = ‖z1‖ := by have := Complex.norm_mul_cos_arg z0; rwa [n0, one_mul] at this
    have s0 : Real.sin z0.arg = ‖z2‖ := by have := Complex.norm_mul_sin_arg z0; rwa [n0, one_mul] at this
    have c1 : ‖z1‖ * Real.cos z1.arg = q.re := Complex.norm_mul_cos_arg z1
    have s1 : ‖z1‖ * Real.sin z1.arg = q.imI := Complex.norm_mul_sin_arg z1
    have c2 : ‖z2‖ * Real.cos z2.arg = q.imJ := Complex.norm_mul_cos_arg z2
    have s2 : ‖z2‖ * Real.sin z2.arg = q.imK := Complex.norm_mul_sin_arg z2
    show (Real.cos z0.arg * Real.cos z1.arg) • (1 : ℍ) + (Real.cos z0.arg * Real.sin z1.arg) • qI + (Real.sin z0.arg * Real.cos z2.arg) • qJ +
      (Real.sin z0.arg * Real.sin z2.arg) • qK = q
    rw [c0, s0, c1, s1, c2, s2]
    apply QuaternionAlgebra.ext <;> simp

abbrev Nq := {q : ℍ // q ∈ range nuS}
abbrev Hh (ε : ℝ) := {u : S7 // 0 ≤ ε * ci u}
abbrev KK3 (ε : ℝ) := I × (Hh ε × Nq)

instance Nq_compact : CompactSpace Nq := isCompact_iff_compactSpace.1 (isCompact_range nuS_cont)
instance Hh_compact (ε : ℝ) : CompactSpace (Hh ε) :=
  (isClosed_le continuous_const (continuous_const.mul ci_cont)).isClosedEmbedding_subtypeVal.compactSpace

lemma dens3 (ε : ℝ) {w : ℂ} (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (g : KK3 ε × X6 → C9) (hg : Lip g) : Dense (range g)ᶜ := by
  borelize Oct
  let ν : Measure Oct := Measure.addHaar
  let μ3 : Measure (ℝ × (Oct × (Fin 3 → ℝ))) := (volume : Measure ℝ).prod (ν.prod volume)
  haveI : (ν.prod (volume : Measure (Fin 3 → ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  haveI : μ3.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let O : Set (ℝ × (Oct × (Fin 3 → ℝ))) := {p | p.1 ∈ Icc (0:ℝ) 1 ∧ (∃ h : ip p.2.1 p.2.1 = 1, 0 ≤ ε * ci ⟨p.2.1, h⟩) ∧ p.2.2 ∈ Icc (-4 : Fin 3 → ℝ) 4 ∧ ang p.2.2 ∈ range nuS}
  have hO : μ3 O = 0 := by
    refine measure_mono_null (t := univ ×ˢ ({u : Oct | ip u u = 1} ×ˢ univ)) (fun p hp => ⟨mem_univ _, hp.2.1.choose, mem_univ _⟩) ?_
    rw [Measure.prod_prod, Measure.prod_prod, S7_null, zero_mul, mul_zero]
  let q : O → KK3 ε := fun p => (⟨p.1.1, p.2.1⟩, (⟨⟨p.1.2.1, p.2.2.1.choose⟩, p.2.2.1.choose_spec⟩, ⟨ang p.1.2.2, p.2.2.2.2⟩))
  refine dens μ3 (O := O) (q := q) ?_ hO ?_ ?_ hw hw1 g hg
  · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Quaternion.finrank_eq_four, Module.finrank_fin_fun, Module.finrank_self]
  · have v : LipschitzWith 1 fun p : O => p.1 := LipschitzWith.subtype_val O
    have v1 : LipschitzWith 1 fun p : O => p.1.1 := (LipschitzWith.prod_fst.comp v).weaken (by simp)
    have v2 : LipschitzWith 1 fun p : O => p.1.2 := (LipschitzWith.prod_snd.comp v).weaken (by simp)
    have v3 : LipschitzWith 1 fun p : O => p.1.2.1 := (LipschitzWith.prod_fst.comp v2).weaken (by simp)
    have v4 : LipschitzWith 1 fun p : O => p.1.2.2 := (LipschitzWith.prod_snd.comp v2).weaken (by simp)
    obtain ⟨C, v5⟩ := ang_comp v4 (fun p => p.2.2.2.1)
    have u1 : LipschitzWith 1 fun p : O => (q p).1 := v1.subtype_mk _
    have u2 : LipschitzWith 1 fun p : O => (q p).2.1 := (v3.subtype_mk _).subtype_mk _
    have u3 : LipschitzWith C fun p : O => (q p).2.2 := v5.subtype_mk _
    have u4 := u1.prodMk (u2.prodMk u3)
    exact ⟨_, u4⟩
  · rintro ⟨t, u, n⟩
    obtain ⟨g', hg'⟩ := n.2
    obtain ⟨θ, hθ, he⟩ := ang_surj (q := n.1) (by rw [← hg']; exact nuS_unit g')
    exact ⟨⟨(t.1, (u.1.1, θ)), t.2, ⟨u.1.2, u.2⟩, hθ, by rw [he]; exact n.2⟩, Prod.ext rfl (Prod.ext rfl (Subtype.ext he))⟩

/-- the group action on the product with the section -/
noncomputable def rotX {w : ℂ} (hw : w ^ 3 = 1) (μ : X6) : X6 := ⟨w • μ.1, by rw [NN_smul, norm_w hw, one_mul]; exact μ.2.1, Cone_smul hw μ.2.2⟩
lemma rotX_ne {w : ℂ} (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (μ : X6) : rotX hw μ ≠ μ := by
  intro h
  have h1 : w • μ.1 = μ.1 := congrArg Subtype.val h
  have h2 : (w - 1) • μ.1 = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hw1)
  have h4 := μ.2.1
  rw [h3] at h4
  have : NN (0 : Fin 4 → ℂ) = 0 := by simpa using NN_smul 0 0
  rw [this] at h4; exact zero_ne_one h4

theorem gpext {K : Type*} [MetricSpace K] [CompactSpace K] {w : ℂ} (hw : w ^ 3 = 1) (hw1 : w ≠ 1)
    (hd : ∀ g : K × X6 → C9, Lip g → Dense (range g)ᶜ) {D : Set (K × X6)} (hD : IsClosed D)
    (hDi : ∀ k μ, (k, μ) ∈ D → (k, rotX hw μ) ∈ D) {G : K × X6 → C9} (hG : Continuous fun x : D => G x)
    (hGe : ∀ k μ, (k, μ) ∈ D → G (k, rotX hw μ) = w • G (k, μ)) (h0 : ∀ x ∈ D, G x ≠ 0) :
    ∃ H : K × X6 → C9, Continuous H ∧ (∀ k μ, H (k, rotX hw μ) = w • H (k, μ)) ∧ (∀ x, H x ≠ 0) ∧ ∀ x ∈ D, H x = G x := by
  let a : K × X6 → K × X6 := fun x => (x.1, rotX hw x.2)
  have ha : ∀ x, a (a (a x)) = x := by
    intro x
    refine Prod.ext rfl (Subtype.ext ?_)
    show w • w • w • x.2.1 = x.2.1
    rw [smul_smul, smul_smul, show w * w * w = w ^ 3 by ring, hw, one_smul]
  have hl : Lip a := by
    have h1 : LipschitzWith 1 (rotX hw) := by
      refine LipschitzWith.of_dist_le_mul fun μ μ' => ?_
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      show ‖w • μ.1 - w • μ'.1‖ ≤ _
      rw [← smul_sub, norm_smul, norm_w hw]; simp
    exact ⟨_, LipschitzWith.prod_fst.prodMk (h1.comp LipschitzWith.prod_snd)⟩
  let B : C9 →L[ℝ] C9 := (w • ContinuousLinearMap.id ℂ C9).restrictScalars ℝ
  have hB : ∀ v, B (B (B v)) = v := by
    intro v
    show w • w • w • v = v
    rw [smul_smul, smul_smul, show w * w * w = w ^ 3 by ring, hw, one_smul]
  have hn : ∀ v, ‖B v‖ = ‖v‖ := by
    intro v
    show ‖w • v‖ = _
    rw [norm_smul, norm_w hw, one_mul]
  let S := GAct.ofOrder3 a ha hl B hB hn
  have hDa : ∀ x ∈ D, a x ∈ D := fun x hx => hDi x.1 x.2 hx
  have hGa : ∀ x ∈ D, G (a x) = B (G x) := fun x hx => hGe x.1 x.2 hx
  obtain ⟨H, h1, h2, h3, h4⟩ := S.extend hd (fun x g hg => GAct.ofOrder3_free (fun h => rotX_ne hw hw1 x.2 (congrArg Prod.snd h)) g hg) hD
    (fun g x hx => by
      rcases c3_cases g with rfl | rfl | rfl
      · exact hx
      · exact hDa x hx
      · exact hDa _ (hDa x hx)) hG
    (fun g x hx => by
      rcases c3_cases g with rfl | rfl | rfl
      · rfl
      · exact hGa x hx
      · exact (hGa _ (hDa x hx)).trans (congrArg B (hGa x hx))) h0
  exact ⟨H, h1, fun k μ => GAct.ofOrder3_equi.1 h2 (k, μ), h3, h4⟩

end Param
end OMAX

/-! ### M7f -/
open MeasureTheory Set Topology

namespace OMAX
section Theta
open OMA.S_mo_359188
open scoped Quaternion unitInterval

noncomputable def fo (t : ℝ) (u : S7) (μ : X6) : C9 := μ.1 0 • cv e0 + μ.1 3 • ka t u.1
def isX2 (μ : X6) : Prop := μ.1 1 = 0 ∧ μ.1 2 = 0
lemma X6_ne (μ : X6) : μ.1 ≠ 0 := by
  intro h
  have h4 := μ.2.1
  rw [h] at h4
  have : NN (0 : Fin 4 → ℂ) = 0 := by simpa using NN_smul 0 0
  rw [this] at h4; exact zero_ne_one h4
lemma fo_ne (t : ℝ) (u : S7) (μ : X6) (h : isX2 μ) : fo t u μ ≠ 0 := by
  intro h0
  obtain ⟨a, b⟩ := axis_ne (ka_0 t u.1) (ka_ne u.2) h0
  apply X6_ne μ
  funext i
  fin_cases i
  · exact a
  · exact h.1
  · exact h.2
  · exact b
lemma mu_cont (i : Fin 4) : Continuous fun μ : X6 => μ.1 i := (continuous_apply i).comp continuous_subtype_val
lemma fo_cont : Continuous fun p : (ℝ × S7) × X6 => fo p.1.1 p.1.2 p.2 := by
  have h1 : Continuous fun p : (ℝ × S7) × X6 => ka p.1.1 p.1.2.1 :=
    ka_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  exact (((mu_cont 0).comp continuous_snd).smul continuous_const).add (((mu_cont 3).comp continuous_snd).smul h1)
lemma isX2_closed : IsClosed {μ : X6 | isX2 μ} := (isClosed_eq (mu_cont 1) continuous_const).inter (isClosed_eq (mu_cont 2) continuous_const)
variable {w : ℂ} (hw : w ^ 3 = 1)
lemma isX2_rot {μ : X6} (h : isX2 μ) : isX2 (rotX hw μ) := by
  constructor
  · show w * μ.1 1 = 0; rw [h.1, mul_zero]
  · show w * μ.1 2 = 0; rw [h.2, mul_zero]
lemma fo_rot (t : ℝ) (u : S7) (μ : X6) : fo t u (rotX hw μ) = w • fo t u μ := by
  show (w * μ.1 0) • cv e0 + (w * μ.1 3) • ka t u.1 = w • (μ.1 0 • cv e0 + μ.1 3 • ka t u.1)
  module
lemma io_rot (μ : X6) : io (rotX hw μ).1 = w • io μ.1 := io_smul w μ.1
lemma io_fo (u : S7) {μ : X6} (h : isX2 μ) : io μ.1 = fo 1 u μ := by rw [io_X2 h.1 h.2, fo, ka_one]
lemma ioc : Continuous fun μ : X6 => io μ.1 := io_cont.comp continuous_subtype_val

set_option maxHeartbeats 4000000 in
theorem step (hw1 : w ≠ 1) (ε : ℝ) (P : (Hh ε × Nq) × X6 → C9) (hPc : Continuous P) (hPe : ∀ k μ, P (k, rotX hw μ) = w • P (k, μ))
    (hP0 : ∀ x, P x ≠ 0) (hP2 : ∀ k μ, isX2 μ → P (k, μ) = fo 0 k.1.1 μ)
    (B : Set (KK3 ε)) (hB : IsClosed B) (F : KK3 ε × X6 → C9) (hFc : ContinuousOn F (B ×ˢ univ))
    (hFe : ∀ k ∈ B, ∀ μ, F (k, rotX hw μ) = w • F (k, μ)) (hF0 : ∀ k ∈ B, ∀ μ, F (k, μ) ≠ 0)
    (hFz : ∀ k ∈ B, ∀ μ, k.1 = 0 → F (k, μ) = P (k.2, μ)) (hFo : ∀ k ∈ B, ∀ μ, k.1 = 1 → F (k, μ) = io μ.1)
    (hF2 : ∀ k ∈ B, ∀ μ, isX2 μ → F (k, μ) = fo k.1.1 k.2.1.1 μ) :
    ∃ H : KK3 ε × X6 → C9, Continuous H ∧ (∀ k μ, H (k, rotX hw μ) = w • H (k, μ)) ∧ (∀ x, H x ≠ 0) ∧
      (∀ k μ, H ((0, k), μ) = P (k, μ)) ∧ (∀ k μ, H ((1, k), μ) = io μ.1) ∧ (∀ k μ, isX2 μ → H (k, μ) = fo k.1.1 k.2.1.1 μ) ∧
      ∀ k ∈ B, ∀ μ, H (k, μ) = F (k, μ) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : KK3 ε × X6 → C9, ∀ x, G x = if x.1.1 = 0 then P (x.1.2, x.2) else if x.1.1 = 1 then io x.2.1 else if x.1 ∈ B then F x else fo x.1.1.1 x.1.2.1.1 x.2 :=
    ⟨_, fun x => rfl⟩
  have g1 : ∀ x, x.1.1 = 0 → G x = P (x.1.2, x.2) := fun x h => by rw [hG, if_pos h]
  have g2 : ∀ x, x.1.1 = 1 → G x = io x.2.1 := fun x h => by
    have : x.1.1 ≠ 0 := by rw [h]; exact one_ne_zero
    rw [hG, if_neg this, if_pos h]
  have g3 : ∀ x, x.1 ∈ B → G x = F x := fun x h => by
    by_cases h0 : x.1.1 = 0
    · rw [g1 x h0]; exact (hFz x.1 h x.2 h0).symm
    · by_cases h1 : x.1.1 = 1
      · rw [g2 x h1]; exact (hFo x.1 h x.2 h1).symm
      · rw [hG, if_neg h0, if_neg h1, if_pos h]
  have g4 : ∀ x, isX2 x.2 → G x = fo x.1.1.1 x.1.2.1.1 x.2 := fun x h => by
    by_cases h0 : x.1.1 = 0
    · rw [g1 x h0, hP2 _ _ h, h0]; rfl
    · by_cases h1 : x.1.1 = 1
      · rw [g2 x h1, h1]; exact io_fo _ h
      · by_cases h2 : x.1 ∈ B
        · rw [g3 x h2]; exact hF2 x.1 h2 x.2 h
        · rw [hG, if_neg h0, if_neg h1, if_neg h2]
  let A1 : Set (KK3 ε × X6) := {x | x.1.1 = 0}
  let A2 : Set (KK3 ε × X6) := {x | x.1.1 = 1}
  let A3 : Set (KK3 ε × X6) := B ×ˢ univ
  let A4 : Set (KK3 ε × X6) := {x | isX2 x.2}
  have ct : Continuous fun x : KK3 ε × X6 => x.1.1 := by fun_prop
  have c1 : IsClosed A1 := isClosed_eq ct continuous_const
  have c2 : IsClosed A2 := isClosed_eq ct continuous_const
  have c3 : IsClosed A3 := hB.prod isClosed_univ
  have c4 : IsClosed A4 := isX2_closed.preimage continuous_snd
  have k1 : ContinuousOn G A1 := ContinuousOn.congr (f := fun x => P (x.1.2, x.2)) (hPc.comp (by fun_prop)).continuousOn fun x hx => g1 x hx
  have k2 : ContinuousOn G A2 := ContinuousOn.congr (f := fun x => io x.2.1) (ioc.comp continuous_snd).continuousOn fun x hx => g2 x hx
  have k3 : ContinuousOn G A3 := hFc.congr fun x hx => g3 x hx.1
  have k4 : ContinuousOn G A4 := by
    have : Continuous fun x : KK3 ε × X6 => fo x.1.1.1 x.1.2.1.1 x.2 := by
      have h1 : Continuous fun x : KK3 ε × X6 => ((x.1.1.1, x.1.2.1.1), x.2) := by fun_prop
      have h2 := fo_cont.comp h1
      exact h2
    exact this.continuousOn.congr fun x hx => g4 x hx
  have hk : ContinuousOn G ((A1 ∪ A2) ∪ (A3 ∪ A4)) :=
    (k1.union_of_isClosed k2 c1 c2).union_of_isClosed (k3.union_of_isClosed k4 c3 c4) (c1.union c2) (c3.union c4)
  obtain ⟨H, h1, h2, h3, h4⟩ := gpext hw hw1 (dens3 ε hw hw1) (D := (A1 ∪ A2) ∪ (A3 ∪ A4)) ((c1.union c2).union (c3.union c4))
    (by
      rintro k μ ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (isX2_rot hw h))) (G := G) (continuousOn_iff_continuous_restrict.1 hk)
    (by
      rintro k μ ((h | h) | (h | h))
      · rw [g1 (k, μ) h, g1 (k, rotX hw μ) h]; exact hPe _ _
      · rw [g2 (k, μ) h, g2 (k, rotX hw μ) h]; exact io_rot hw _
      · rw [g3 (k, μ) h.1, g3 (k, rotX hw μ) h.1]; exact hFe _ h.1 _
      · rw [g4 (k, rotX hw μ) (isX2_rot hw h), g4 (k, μ) h]; exact fo_rot hw _ _ _)
    (by
      rintro ⟨k, μ⟩ ((h | h) | (h | h))
      · rw [g1 (k, μ) h]; exact hP0 _
      · rw [g2 (k, μ) h]; exact fun h0 => X6_ne μ (io_eq_zero h0)
      · rw [g3 (k, μ) h.1]; exact hF0 _ h.1 _
      · rw [g4 (k, μ) h]; exact fo_ne _ _ _ h)
  refine ⟨H, h1, h2, h3, fun k μ => ?_, fun k μ => ?_, fun k μ h => ?_, fun k h μ => ?_⟩
  · rw [h4 ((0, k), μ) (Or.inl (Or.inl rfl)), g1 ((0, k), μ) rfl]
  · rw [h4 ((1, k), μ) (Or.inl (Or.inr rfl)), g2 ((1, k), μ) rfl]
  · rw [h4 (k, μ) (Or.inr (Or.inr h)), g4 (k, μ) h]
  · rw [h4 (k, μ) (Or.inr (Or.inl ⟨h, mem_univ _⟩)), g3 (k, μ) h]

set_option maxHeartbeats 4000000 in
theorem theta_abs (hw1 : w ≠ 1) {A : Type*} [TopologicalSpace A] (U : A → S7) (hU : Continuous U) (Ps : A × X6 → C9) (hPc : Continuous Ps)
    (hPe : ∀ a μ, Ps (a, rotX hw μ) = w • Ps (a, μ)) (hP0 : ∀ x, Ps x ≠ 0) (hP2 : ∀ a μ, isX2 μ → Ps (a, μ) = fo 0 (U a) μ)
    (gp : I × A → A) (bp : {a : A // 0 ≤ 1 * ci (U a)} → Nq) (ap : Hh 1 × Nq → A)
    (gm : I × A → A) (bm : {a : A // 0 ≤ -1 * ci (U a)} → Nq) (am : Hh (-1) × Nq → A)
    (p1 : Continuous gp) (p2 : Continuous bp) (p3 : Continuous ap) (p4 : ∀ a, gp (0, a) = a) (p5 : ∀ t a, U (gp (t, a)) = U a)
    (p6 : ∀ u n, U (ap (u, n)) = u.1) (p7 : ∀ a (h : 0 ≤ 1 * ci (U a)), gp (1, a) = ap (⟨U a, h⟩, bp ⟨a, h⟩))
    (m1 : Continuous gm) (m2 : Continuous bm) (m3 : Continuous am) (m4 : ∀ a, gm (0, a) = a) (m5 : ∀ t a, U (gm (t, a)) = U a)
    (m6 : ∀ u n, U (am (u, n)) = u.1) (m7 : ∀ a (h : 0 ≤ -1 * ci (U a)), gm (1, a) = am (⟨U a, h⟩, bm ⟨a, h⟩)) :
    ∃ T : (I × A) × X6 → C9, Continuous T ∧ (∀ x μ, T (x, rotX hw μ) = w • T (x, μ)) ∧ (∀ x, T x ≠ 0) ∧
      (∀ a μ, T ((0, a), μ) = Ps (a, μ)) ∧ (∀ a μ, T ((1, a), μ) = io μ.1) ∧
      ∀ t a μ, isX2 μ → T ((t, a), μ) = fo (clamp (2 * t.1 - 1)) (U a) μ := by
  classical
  obtain ⟨Tm, a1, a2, a3, a4, a5, a6, -⟩ := step hw hw1 (-1) (fun x => Ps (am x.1, x.2)) (hPc.comp ((m3.comp continuous_fst).prodMk continuous_snd))
    (fun k μ => hPe _ _) (fun x => hP0 _) (fun k μ h => by rw [hP2 _ _ h]; exact congrArg (fun u => fo 0 u μ) (m6 k.1 k.2)) ∅ isClosed_empty (fun _ => 0)
    (by simp) (fun k hk => hk.elim) (fun k hk => hk.elim) (fun k hk => hk.elim) (fun k hk => hk.elim) (fun k hk => hk.elim)
  -- the second half
  have hneg : ∀ {x : ℝ}, x = 0 → 0 ≤ -1 * x := fun h => by rw [h]; norm_num
  let B : Set (KK3 1) := {k | ci k.2.1.1 = 0}
  have hB : IsClosed B := isClosed_eq (ci_cont.comp (by fun_prop)) continuous_const
  have hBa : ∀ k ∈ B, 0 ≤ -1 * ci (U (ap k.2)) := fun k hk => by rw [p6 k.2.1 k.2.2]; exact hneg hk
  let F : KK3 1 × X6 → C9 := fun x => if h : x.1 ∈ B then Tm ((x.1.1, (⟨x.1.2.1.1, hneg h⟩, bm ⟨ap x.1.2, hBa x.1 h⟩)), x.2) else 0
  have hF : ∀ k (h : k ∈ B) μ, F (k, μ) = Tm ((k.1, (⟨k.2.1.1, hneg h⟩, bm ⟨ap k.2, hBa k h⟩)), μ) := fun k h μ => dif_pos h
  have hFc : ContinuousOn F (B ×ˢ univ) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (B ×ˢ univ : Set (KK3 1 × X6)).domRestrict F = fun x => Tm ((x.1.1.1, (⟨x.1.1.2.1.1, hneg x.2.1⟩, bm ⟨ap x.1.1.2, hBa x.1.1 x.2.1⟩)), x.1.2) :=
      funext fun x => hF x.1.1 x.2.1 x.1.2
    rw [this]
    have c1 : Continuous fun x : (B ×ˢ univ : Set (KK3 1 × X6)) => bm ⟨ap x.1.1.2, hBa x.1.1 x.2.1⟩ :=
      m2.comp ((p3.comp (by fun_prop)).subtype_mk _)
    have c2 : Continuous fun x : (B ×ˢ univ : Set (KK3 1 × X6)) => (⟨x.1.1.2.1.1, hneg x.2.1⟩ : Hh (-1)) := Continuous.subtype_mk (by fun_prop) _
    exact a1.comp (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk (c2.prodMk c1)).prodMk (continuous_snd.comp continuous_subtype_val))
  obtain ⟨Tp, b1, b2, b3, b4, b5, b6, b7⟩ := step hw hw1 1 (fun x => Ps (gm (1, ap x.1), x.2))
    (hPc.comp ((m1.comp (continuous_const.prodMk (p3.comp continuous_fst))).prodMk continuous_snd))
    (fun k μ => hPe _ _) (fun x => hP0 _) (fun k μ h => by rw [hP2 _ _ h]; exact congrArg (fun u => fo 0 u μ) ((m5 1 (ap k)).trans (p6 k.1 k.2))) B hB F hFc
    (fun k hk μ => by rw [hF k hk, hF k hk]; exact a2 _ _) (fun k hk μ => by rw [hF k hk]; exact a3 _)
    (fun k hk μ h0 => by
      rw [hF k hk, h0, a4]
      show Ps (am _, μ) = Ps (gm (1, ap k.2), μ)
      rw [m7 (ap k.2) (hBa k hk)]
      have e : (⟨k.2.1.1, hneg hk⟩ : Hh (-1)) = ⟨U (ap k.2), hBa k hk⟩ := Subtype.ext (p6 k.2.1 k.2.2).symm
      rw [← e])
    (fun k hk μ h1 => by rw [hF k hk, h1, a5]) (fun k hk μ h => by rw [hF k hk]; exact a6 _ _ h)
  -- assembling
  have hUm : ∀ a, ci (U a) ≤ 0 → 0 ≤ -1 * ci (U a) := fun a h => by linarith
  have hUm' : ∀ a, ci (U a) ≤ 0 → 0 ≤ -1 * ci (U (gp (1, a))) := fun a h => by rw [p5]; linarith
  have hUp : ∀ a, 0 ≤ ci (U a) → 0 ≤ 1 * ci (U a) := fun a h => by linarith
  let P1 : (I × A) × X6 → C9 := fun x => Ps (gm (clI (2 * x.1.1.1), gp (clI (2 * x.1.1.1), x.1.2)), x.2)
  let T : (I × A) × X6 → C9 := fun x => if 2 * x.1.1.1 ≤ 1 then P1 x else
    if h : ci (U x.1.2) ≤ 0 then Tm ((clI (2 * x.1.1.1 - 1), (⟨U x.1.2, hUm _ h⟩, bm ⟨gp (1, x.1.2), hUm' _ h⟩)), x.2)
    else Tp ((clI (2 * x.1.1.1 - 1), (⟨U x.1.2, hUp _ (not_le.1 h).le⟩, bp ⟨x.1.2, hUp _ (not_le.1 h).le⟩)), x.2)
  have t1 : ∀ x : (I × A) × X6, 2 * x.1.1.1 ≤ 1 → T x = P1 x := fun x h => if_pos h
  have t2 : ∀ x : (I × A) × X6, 1 ≤ 2 * x.1.1.1 → ∀ h : ci (U x.1.2) ≤ 0,
      T x = Tm ((clI (2 * x.1.1.1 - 1), (⟨U x.1.2, hUm _ h⟩, bm ⟨gp (1, x.1.2), hUm' _ h⟩)), x.2) := by
    intro x h1 h
    rcases h1.lt_or_eq with h2 | h2
    · show (if _ then _ else _) = _
      rw [if_neg (not_le.2 h2), dif_pos h]
    · rw [t1 x h2.ge, ← h2, clI_zero (by norm_num), a4]
      show Ps (gm (clI (2 * x.1.1.1), gp (clI (2 * x.1.1.1), x.1.2)), x.2) = Ps (am _, x.2)
      rw [← h2, clI_one le_rfl, m7 _ (hUm' _ h)]
      congr 4
      exact Subtype.ext (p5 1 x.1.2)
  have t3 : ∀ x : (I × A) × X6, 1 ≤ 2 * x.1.1.1 → ∀ h : 0 ≤ ci (U x.1.2),
      T x = Tp ((clI (2 * x.1.1.1 - 1), (⟨U x.1.2, hUp _ h⟩, bp ⟨x.1.2, hUp _ h⟩)), x.2) := by
    intro x h1 h
    by_cases h3 : ci (U x.1.2) ≤ 0
    · have h4 : ci (U x.1.2) = 0 := le_antisymm h3 h
      rw [t2 x h1 h3, b7 _ (show _ ∈ B from h4), hF _ (show _ ∈ B from h4)]
      congr 5
      exact Subtype.ext (p7 _ (hUp _ h))
    · rcases h1.lt_or_eq with h2 | h2
      · show (if _ then _ else _) = _
        rw [if_neg (not_le.2 h2), dif_neg h3]
      · rw [t1 x h2.ge, ← h2, clI_zero (by norm_num), b4]
        show Ps (gm (clI (2 * x.1.1.1), gp (clI (2 * x.1.1.1), x.1.2)), x.2) = Ps (gm (1, ap _), x.2)
        rw [← h2, clI_one le_rfl, p7 _ (hUp _ h)]
  have ct : Continuous fun x : (I × A) × X6 => 2 * x.1.1.1 := by fun_prop
  have cU : Continuous fun x : (I × A) × X6 => ci (U x.1.2) := ci_cont.comp (hU.comp (by fun_prop))
  let A1 : Set ((I × A) × X6) := {x | 2 * x.1.1.1 ≤ 1}
  let A2 : Set ((I × A) × X6) := {x | 1 ≤ 2 * x.1.1.1} ∩ {x | ci (U x.1.2) ≤ 0}
  let A3 : Set ((I × A) × X6) := {x | 1 ≤ 2 * x.1.1.1} ∩ {x | 0 ≤ ci (U x.1.2)}
  have c1 : IsClosed A1 := isClosed_le ct continuous_const
  have c2 : IsClosed A2 := (isClosed_le continuous_const ct).inter (isClosed_le cU continuous_const)
  have c3 : IsClosed A3 := (isClosed_le continuous_const ct).inter (isClosed_le continuous_const cU)
  have cs : Continuous fun x : (I × A) × X6 => clI (2 * x.1.1.1 - 1) := clI_cont.comp (ct.sub continuous_const)
  have cs1 : Continuous fun x : (I × A) × X6 => clI (2 * x.1.1.1) := clI_cont.comp ct
  have k1 : ContinuousOn T A1 := by
    have h1 : Continuous fun x : (I × A) × X6 => gp (clI (2 * x.1.1.1), x.1.2) := p1.comp (cs1.prodMk (by fun_prop))
    have h2 : Continuous fun x : (I × A) × X6 => gm (clI (2 * x.1.1.1), gp (clI (2 * x.1.1.1), x.1.2)) := m1.comp (cs1.prodMk h1)
    exact (hPc.comp (h2.prodMk continuous_snd)).continuousOn.congr fun x hx => t1 x hx
  have k2 : ContinuousOn T A2 := by
    rw [continuousOn_iff_continuous_restrict]
    have : A2.domRestrict T = fun x => Tm ((clI (2 * x.1.1.1.1 - 1), (⟨U x.1.1.2, hUm _ x.2.2⟩, bm ⟨gp (1, x.1.1.2), hUm' _ x.2.2⟩)), x.1.2) :=
      funext fun x => t2 x.1 x.2.1 x.2.2
    rw [this]
    have e1 : Continuous fun x : A2 => x.1.1.2 := by fun_prop
    have e2 : Continuous fun x : A2 => bm ⟨gp (1, x.1.1.2), hUm' _ x.2.2⟩ := m2.comp ((p1.comp (continuous_const.prodMk e1)).subtype_mk _)
    have e3 : Continuous fun x : A2 => (⟨U x.1.1.2, hUm _ x.2.2⟩ : Hh (-1)) := (hU.comp e1).subtype_mk _
    exact a1.comp (((cs.comp continuous_subtype_val).prodMk (e3.prodMk e2)).prodMk (continuous_snd.comp continuous_subtype_val))
  have k3 : ContinuousOn T A3 := by
    rw [continuousOn_iff_continuous_restrict]
    have : A3.domRestrict T = fun x => Tp ((clI (2 * x.1.1.1.1 - 1), (⟨U x.1.1.2, hUp _ x.2.2⟩, bp ⟨x.1.1.2, hUp _ x.2.2⟩)), x.1.2) :=
      funext fun x => t3 x.1 x.2.1 x.2.2
    rw [this]
    have e1 : Continuous fun x : A3 => x.1.1.2 := by fun_prop
    have e2 : Continuous fun x : A3 => bp ⟨x.1.1.2, hUp _ x.2.2⟩ := p2.comp (e1.subtype_mk _)
    have e3 : Continuous fun x : A3 => (⟨U x.1.1.2, hUp _ x.2.2⟩ : Hh 1) := (hU.comp e1).subtype_mk _
    exact b1.comp (((cs.comp continuous_subtype_val).prodMk (e3.prodMk e2)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hcov : ∀ x, x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 := fun x => by
    rcases le_total (2 * x.1.1.1) 1 with h | h
    · exact Or.inl h
    · rcases le_total (ci (U x.1.2)) 0 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := k1.union_of_isClosed (k2.union_of_isClosed k3 c2 c3) c1 (c2.union c3)
    rwa [show A1 ∪ (A2 ∪ A3) = univ from eq_univ_of_forall hcov, continuousOn_univ] at h
  · intro x μ
    rcases hcov (x, μ) with h | h | h
    · rw [t1 (x, μ) h, t1 (x, rotX hw μ) h]; exact hPe _ _
    · rw [t2 (x, μ) h.1 h.2, t2 (x, rotX hw μ) h.1 h.2]; exact a2 _ _
    · rw [t3 (x, μ) h.1 h.2, t3 (x, rotX hw μ) h.1 h.2]; exact b2 _ _
  · intro x
    rcases hcov x with h | h | h
    · rw [t1 x h]; exact hP0 _
    · rw [t2 x h.1 h.2]; exact a3 _
    · rw [t3 x h.1 h.2]; exact b3 _
  · intro a μ
    have h0 : 2 * (0 : I).1 = 0 := by rw [Icc.coe_zero, mul_zero]
    rw [t1 _ (by show 2 * (0 : I).1 ≤ 1; rw [h0]; exact zero_le_one)]
    show Ps (gm (clI (2 * (0 : I).1), gp (clI (2 * (0 : I).1), a)), μ) = _
    rw [h0, clI_zero le_rfl, p4, m4]
  · intro a μ
    have h1 : 2 * (1 : I).1 = 2 := by rw [Icc.coe_one, mul_one]
    have h2 : clI (2 * (1 : I).1 - 1) = 1 := clI_one (by rw [h1]; norm_num)
    have h3 : 1 ≤ 2 * (1 : I).1 := by rw [h1]; norm_num
    rcases le_total (ci (U a)) 0 with h' | h'
    · rw [t2 ((1, a), μ) h3 h', h2, a5]
    · rw [t3 ((1, a), μ) h3 h', h2, b5]
  · intro t a μ h
    rcases hcov ((t, a), μ) with h' | h' | h'
    · rw [t1 _ h', clamp_zero (by have : 2 * t.1 ≤ 1 := h'; linarith)]
      show Ps (_, μ) = _
      rw [hP2 _ _ h, m5, p5]
    · rw [t2 _ h'.1 h'.2, a6 _ _ h]; rfl
    · rw [t3 _ h'.1 h'.2, b6 _ _ h]; rfl

end Theta
end OMAX

/-! ### M7g -/
open MeasureTheory Set Topology

namespace OMAX
section PhiMap
open OMA.S_mo_359188
open scoped Quaternion unitInterval

variable {Y : Type} [TopologicalSpace Y]

noncomputable def nuE : SU2 ≃ₜ Nq := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective nuS nuS_inj) (nuS_cont.subtype_mk _)

lemma Psi_contA (f : C(Y, Spin9)) : Continuous fun x : AA f × X6 => Psi f x.1.1.1.1 x.1.1.1.2 x.2.1 := by
  have h1 : Continuous fun x : AA f × X6 => ((x.1.1.1.1, x.1.1.1.2), x.2.1) := by fun_prop
  have h2 := (Psi_cont f).comp h1
  exact h2

theorem theta (f : C(Y, Spin9)) (e : ContinuousMap.HomotopyEquiv SU2 (Fiber (project.comp f))) {w : ℂ} (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    ∃ T : (I × AA f) × X6 → C9, Continuous T ∧ (∀ x μ, T (x, rotX hw μ) = w • T (x, μ)) ∧ (∀ x, T x ≠ 0) ∧
      (∀ a μ, T ((0, a), μ) = Psi f a.1.1.1 a.1.1.2 μ.1) ∧ (∀ a μ, T ((1, a), μ) = io μ.1) ∧
      ∀ t a μ, isX2 μ → T ((t, a), μ) = fo (clamp (2 * t.1 - 1)) a.1.2 μ := by
  let p : C(Fiber (project.comp f), Nq) := (nuE : C(SU2, Nq)).comp e.invFun
  let q : C(Nq, Fiber (project.comp f)) := e.toFun.comp (nuE.symm : C(Nq, SU2))
  have hpq : q.comp p = e.toFun.comp e.invFun := by
    ext1 z
    show e.toFun (nuE.symm (nuE (e.invFun z))) = _
    rw [Homeomorph.symm_apply_apply]; rfl
  have k : (ContinuousMap.id (Fiber (project.comp f))).Homotopy (q.comp p) := by
    rw [hpq]; exact e.right_inv.some.symm
  obtain ⟨gp, bp, ap, p1, p2, p3, p4, p5, p6, p7⟩ := hemi f (Or.inl rfl) p q k
  obtain ⟨gm, bm, am, m1, m2, m3, m4, m5, m6, m7⟩ := hemi f (Or.inr rfl) p q k
  exact theta_abs hw hw1 (fun a : AA f => a.1.2) (by fun_prop) (fun x => Psi f x.1.1.1.1 x.1.1.1.2 x.2.1) (Psi_contA f)
    (fun a μ => Psi_equi f _ _ (norm_w hw) μ.1) (fun x => Psi_ne f _ _ x.1.2.1 x.2)
    (fun a μ h => by
      show Psi f a.1.1.1 a.1.1.2 μ.1 = _
      rw [Psi_X2 f _ _ h.1 h.2, a.2.2, WW_jj, mm_e0 rfl, fo, ka_zero])
    gp bp ap gm bm am p1 p2 p3 p4 p5 p6 p7 m1 m2 m3 m4 m5 m6 m7

/-- the lifted path -/
noncomputable def ytF (γ : C(I, Base)) (p : D7 × Oct) (t : I) : Base :=
  if 2 * t.1 ≤ 1 then γ (clI (2 * t.1)) else project (Em (Hc (clI (2 * t.1 - 1)) p).1.1 (Hc (clI (2 * t.1 - 1)) p).2)

lemma ytF_cont {γ : C(I, Base)} (hγ : γ 1 = project (Em (-o1) 0)) : Continuous fun x : (D7 × Oct) × I => ytF γ x.1 x.2 := by
  have ct : Continuous fun x : (D7 × Oct) × I => 2 * x.2.1 := by fun_prop
  have c1 : Continuous fun x : (D7 × Oct) × I => γ (clI (2 * x.2.1)) := γ.continuous.comp (clI_cont.comp ct)
  have c2 : Continuous fun x : (D7 × Oct) × I => Hc (clI (2 * x.2.1 - 1)) x.1 := by
    have h1 : Continuous fun x : (D7 × Oct) × I => (clI (2 * x.2.1 - 1), x.1) := (clI_cont.comp (ct.sub continuous_const)).prodMk continuous_fst
    have h2 := Hc_cont.comp h1
    exact h2
  have c3 : Continuous fun x : (D7 × Oct) × I => project (Em (Hc (clI (2 * x.2.1 - 1)) x.1).1.1 (Hc (clI (2 * x.2.1 - 1)) x.1).2) := by
    have h2 := project.continuous.comp (Em_cont.comp c2)
    exact h2
  unfold ytF
  refine Continuous.if_le c1 c3 ct continuous_const ?_
  intro x hx
  rw [hx, clI_one le_rfl, clI_zero (by norm_num), Hc_zero, hγ]

noncomputable def yt {γ : C(I, Base)} (hγ : γ 1 = project (Em (-o1) 0)) (p : D7 × Oct) : C(I, Base) :=
  ⟨fun t => ytF γ p t, (ytF_cont hγ).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => (p, t))⟩
lemma yt_cont {γ : C(I, Base)} (hγ : γ 1 = project (Em (-o1) 0)) : Continuous (yt hγ) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (ytF_cont hγ)
lemma yt_zero {γ : C(I, Base)} (hγ : γ 1 = project (Em (-o1) 0)) (p : D7 × Oct) : yt hγ p 0 = γ 0 := by
  show ytF γ p 0 = _
  rw [ytF, Icc.coe_zero, mul_zero, if_pos zero_le_one, clI_zero le_rfl]
lemma yt_one {γ : C(I, Base)} (hγ : γ 1 = project (Em (-o1) 0)) (p : D7 × Oct) : yt hγ p 1 = project (Em p.1.1.1 p.2) := by
  show ytF γ p 1 = _
  rw [ytF, Icc.coe_one, mul_one, if_neg (by norm_num), clI_one (by norm_num), Hc_one]

lemma exists_start (f : C(Y, Spin9)) (z : Fiber (project.comp f)) : ∃ γ : C(I, Base), γ 0 = project (f z.1.1) ∧ γ 1 = project (Em (-o1) 0) := by
  obtain ⟨cp⟩ := joinedIn_univ.1 center_path
  let p1 : Path (project (f z.1.1)) origin := ⟨z.1.2, z.2.1, z.2.2⟩
  let p2 : Path origin (project (Em (-o1) 0)) := cp.map project.continuous
  exact ⟨(p1.trans p2).toContinuousMap, (p1.trans p2).source, (p1.trans p2).target⟩

/-- the direction function -/
noncomputable def MM (ξ : S7 × Oct) : C9 :=
  if LL ξ.1.1 ξ.2 ≤ 2 then mm (act (Em ξ.1.1 ξ.2) e0, act (Em ξ.1.1 ξ.2) e1) else ka (clamp (2 * LL ξ.1.1 ξ.2 - 5)) (ww ξ.1.1 ξ.2)

lemma MM_out {ξ : S7 × Oct} (h : 2 ≤ LL ξ.1.1 ξ.2) : MM ξ = ka (clamp (2 * LL ξ.1.1 ξ.2 - 5)) (ww ξ.1.1 ξ.2) := by
  rcases h.lt_or_eq with h1 | h1
  · exact if_neg (not_le.2 h1)
  · rw [MM, if_pos h1.ge, (Em_St ξ.1.2 h).1, ww_act ξ.1.2 h, mm_e0 rfl, ← h1, clamp_zero (by norm_num), ka_zero]
lemma MM_0 (ξ : S7 × Oct) : MM ξ 0 = 0 := by
  rw [MM]; split_ifs
  · simp [mm, cv, e0, vv]
  · exact ka_0 _ _

lemma re_of_LL {x z : Oct} (h : LL x z ≤ 3) : x.1.re ≤ 7 / 8 := by
  have h1 : qq x ≤ 3 := (le_max_right _ _).trans h
  unfold qq at h1; linarith

set_option maxHeartbeats 4000000 in
theorem phi (f : C(Y, Spin9)) (e : ContinuousMap.HomotopyEquiv SU2 (Fiber (project.comp f))) {w : ℂ} (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    ∃ Φ : (S7 × Oct) × X6 → C9, Continuous Φ ∧ (∀ x μ, Φ (x, rotX hw μ) = w • Φ (x, μ)) ∧ (∀ x, Φ x ≠ 0) ∧
      (∀ ξ μ, 3 ≤ LL ξ.1.1 ξ.2 → Φ (ξ, μ) = io μ.1) ∧ ∀ ξ μ, isX2 μ → Φ (ξ, μ) = μ.1 0 • cv e0 + μ.1 3 • MM ξ := by
  classical
  obtain ⟨T, a1, a2, a3, a4, a5, a6⟩ := theta f e hw hw1
  let z0 : Fiber (project.comp f) := e.toFun ⟨1, by rw [SU2_iff]; exact ⟨Gh_of_G2 (by have := G2_mul (G2_inv (g := 1) (JoinedIn.refl one_lifts)) (JoinedIn.refl one_lifts); simpa using this), fun q => by rw [oa, act_one, oo_vv]⟩⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = z0.1.1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ0, hγ⟩ := exists_start f z0
  rw [← hy0] at hγ0
  let aa : ∀ ξ : S7 × Oct, 2 ≤ LL ξ.1.1 ξ.2 → LL ξ.1.1 ξ.2 ≤ 3 → AA f := fun ξ h1 h2 =>
    ⟨((y0, yt hγ (⟨ξ.1, re_of_LL h2⟩, ξ.2)), ⟨ww ξ.1.1 ξ.2, ww_u ξ.1.2 h1⟩), by
      constructor
      · rw [yt_zero, hγ0]
      · rw [yt_one, jj_ww ξ.1.2 h1]⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (S7 × Oct) × X6 → C9, ∀ x, Φ x = if h : LL x.1.1.1 x.1.2 ≤ 2 then Psi f y0 (yt hγ (⟨x.1.1, re_of_LL (h.trans (by norm_num))⟩, x.1.2)) x.2.1
      else if h' : LL x.1.1.1 x.1.2 ≤ 3 then T ((clI (LL x.1.1.1 x.1.2 - 2), aa x.1 (not_le.1 h).le h'), x.2) else io x.2.1 := ⟨_, fun x => rfl⟩
  have t1 : ∀ x : (S7 × Oct) × X6, ∀ h : LL x.1.1.1 x.1.2 ≤ 2, Φ x = Psi f y0 (yt hγ (⟨x.1.1, re_of_LL (h.trans (by norm_num))⟩, x.1.2)) x.2.1 :=
    fun x h => by rw [hΦ, dif_pos h]
  have t2 : ∀ x : (S7 × Oct) × X6, ∀ (h : 2 ≤ LL x.1.1.1 x.1.2) (h' : LL x.1.1.1 x.1.2 ≤ 3), Φ x = T ((clI (LL x.1.1.1 x.1.2 - 2), aa x.1 h h'), x.2) := by
    intro x h h'
    rcases h.lt_or_eq with h1 | h1
    · rw [hΦ, dif_neg (not_le.2 h1), dif_pos h']
    · rw [t1 x h1.ge, clI_zero (by linarith), a4]
  have t3 : ∀ x : (S7 × Oct) × X6, 3 ≤ LL x.1.1.1 x.1.2 → Φ x = io x.2.1 := by
    intro x h
    rcases h.lt_or_eq with h1 | h1
    · rw [hΦ, dif_neg (by linarith), dif_neg (by linarith)]
    · rw [t2 x (by linarith) h1.ge, clI_one (by linarith), a5]
  have cL : Continuous fun x : (S7 × Oct) × X6 => LL x.1.1.1 x.1.2 := by
    have h1 : Continuous fun x : (S7 × Oct) × X6 => (x.1.1.1, x.1.2) := by fun_prop
    have h2 := LL_cont.comp h1
    exact h2
  let A1 : Set ((S7 × Oct) × X6) := {x | LL x.1.1.1 x.1.2 ≤ 2}
  let A2 : Set ((S7 × Oct) × X6) := {x | 2 ≤ LL x.1.1.1 x.1.2} ∩ {x | LL x.1.1.1 x.1.2 ≤ 3}
  let A3 : Set ((S7 × Oct) × X6) := {x | 3 ≤ LL x.1.1.1 x.1.2}
  have c1 : IsClosed A1 := isClosed_le cL continuous_const
  have c2 : IsClosed A2 := (isClosed_le continuous_const cL).inter (isClosed_le cL continuous_const)
  have c3 : IsClosed A3 := isClosed_le continuous_const cL
  have k1 : ContinuousOn Φ A1 := by
    rw [continuousOn_iff_continuous_restrict]
    have : A1.domRestrict Φ = fun x => Psi f y0 (yt hγ (⟨x.1.1.1, re_of_LL (x.2.trans (by norm_num))⟩, x.1.1.2)) x.1.2.1 := funext fun x => t1 x.1 x.2
    rw [this]
    have e1 : Continuous fun x : A1 => ((⟨x.1.1.1, re_of_LL (x.2.trans (by norm_num))⟩ : D7), x.1.1.2) :=
      (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
    have e2 := (yt_cont hγ).comp e1
    have e3 : Continuous fun x : A1 => x.1.2.1 := by fun_prop
    have e4 := (Psi_cont f).comp ((continuous_const.prodMk e2 : Continuous fun x : A1 => (y0, _)).prodMk e3)
    exact e4
  have k2 : ContinuousOn Φ A2 := by
    rw [continuousOn_iff_continuous_restrict]
    have : A2.domRestrict Φ = fun x => T ((clI (LL x.1.1.1.1 x.1.1.2 - 2), aa x.1.1 x.2.1 x.2.2), x.1.2) := funext fun x => t2 x.1 x.2.1 x.2.2
    rw [this]
    have e1 : Continuous fun x : A2 => ((⟨x.1.1.1, re_of_LL x.2.2⟩ : D7), x.1.1.2) :=
      (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
    have e2 := (yt_cont hγ).comp e1
    have e3 : Continuous fun x : A2 => (x.1.1.1, x.1.1.2) := by fun_prop
    have e4 := ww_cont.comp e3
    have e5 : Continuous fun x : A2 => (⟨ww x.1.1.1.1 x.1.1.2, ww_u x.1.1.1.2 x.2.1⟩ : S7) := e4.subtype_mk _
    have e6 : Continuous fun x : A2 => aa x.1.1 x.2.1 x.2.2 := ((continuous_const.prodMk e2).prodMk e5).subtype_mk _
    have e7 : Continuous fun x : A2 => clI (LL x.1.1.1.1 x.1.1.2 - 2) := clI_cont.comp ((cL.comp continuous_subtype_val).sub continuous_const)
    have e8 := a1.comp ((e7.prodMk e6).prodMk (by fun_prop : Continuous fun x : A2 => x.1.2))
    exact e8
  have k3 : ContinuousOn Φ A3 := (ioc.comp continuous_snd).continuousOn.congr fun x hx => t3 x hx
  have hcov : ∀ x, x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 := fun x => by
    rcases le_total (LL x.1.1.1 x.1.2) 2 with h | h
    · exact Or.inl h
    · rcases le_total (LL x.1.1.1 x.1.2) 3 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  refine ⟨Φ, ?_, ?_, ?_, fun ξ μ h => t3 (ξ, μ) h, ?_⟩
  · have h := k1.union_of_isClosed (k2.union_of_isClosed k3 c2 c3) c1 (c2.union c3)
    rwa [show A1 ∪ (A2 ∪ A3) = univ from eq_univ_of_forall hcov, continuousOn_univ] at h
  · intro x μ
    rcases hcov (x, μ) with h | h | h
    · rw [t1 (x, μ) h, t1 (x, rotX hw μ) h]; exact Psi_equi f _ _ (norm_w hw) μ.1
    · rw [t2 (x, μ) h.1 h.2, t2 (x, rotX hw μ) h.1 h.2]; exact a2 _ _
    · rw [t3 (x, μ) h, t3 (x, rotX hw μ) h]; exact io_rot hw μ
  · intro x
    rcases hcov x with h | h | h
    · rw [t1 x h]; exact Psi_ne f _ _ (by rw [yt_zero, hγ0]) _
    · rw [t2 x h.1 h.2]; exact a3 _
    · rw [t3 x h]; exact fun h0 => X6_ne _ (io_eq_zero h0)
  · intro ξ μ hμ
    rcases hcov (ξ, μ) with h | h | h
    · rw [t1 (ξ, μ) h, Psi_X2 f _ _ hμ.1 hμ.2, yt_one, WW_proj, MM, if_pos (show LL ξ.1.1 ξ.2 ≤ 2 from h)]
    · have h1 : 2 ≤ LL ξ.1.1 ξ.2 := h.1
      have h2 : LL ξ.1.1 ξ.2 ≤ 3 := h.2
      rw [t2 (ξ, μ) h.1 h.2, a6 _ _ _ hμ, fo, MM_out h1]
      show _ = _ + _ • ka (clamp (2 * LL ξ.1.1 ξ.2 - 5)) (ww ξ.1.1 ξ.2)
      rw [clI_val (by linarith) (by linarith)]
      congr 4; ring
    · have h1 : 3 ≤ LL ξ.1.1 ξ.2 := h
      rw [t3 (ξ, μ) h, io_X2 hμ.1 hμ.2, MM_out (by linarith), clamp_one (by linarith), ka_one]

end PhiMap
end OMAX

/-! ### M7h -/
open MeasureTheory Set Topology

namespace OMAX
section ToS
open OMA.S_mo_359188
open scoped Quaternion unitInterval

noncomputable def nX (ν : Fin 4 → ℂ) (h : ν ∈ Cone ∧ ν ≠ 0) : X6 :=
  ⟨(((NN ν)⁻¹ : ℝ) : ℂ) • ν, by
    rw [NN_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (NN_nonneg ν)), inv_mul_cancel₀ (fun h0 => h.2 (NN_eq_zero h0))],
    Cone_rsmul (inv_nonneg.2 (NN_nonneg ν)) h.1⟩

lemma nX_smul {ν : Fin 4 → ℂ} (h : ν ∈ Cone ∧ ν ≠ 0) : ((NN ν : ℝ) : ℂ) • (nX ν h).1 = ν := by
  have h0 : NN ν ≠ 0 := fun h0 => h.2 (NN_eq_zero h0)
  show ((NN ν : ℝ) : ℂ) • ((((NN ν)⁻¹ : ℝ) : ℂ) • ν) = ν
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]

open Classical in
noncomputable def Dh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ξ : Type*} (d : Ξ × X6 → E) (ξ : Ξ) (ν : Fin 4 → ℂ) : E :=
  if h : ν ∈ Cone ∧ ν ≠ 0 then ((NN ν : ℝ) : ℂ) • d (ξ, nX ν h) else 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ξ : Type*}

lemma Dh_pos (d : Ξ × X6 → E) (ξ : Ξ) {ν : Fin 4 → ℂ} (h : ν ∈ Cone ∧ ν ≠ 0) : Dh d ξ ν = ((NN ν : ℝ) : ℂ) • d (ξ, nX ν h) := dif_pos h
lemma Dh_zero (d : Ξ × X6 → E) (ξ : Ξ) : Dh d ξ 0 = 0 := dif_neg (fun h => h.2 rfl)

lemma Dh_contOn [TopologicalSpace Ξ] {d : Ξ × X6 → E} (hd : Continuous d) :
    ContinuousOn (fun q : Ξ × (Fin 4 → ℂ) => Dh d q.1 q.2) {q | q.2 ∈ Cone ∧ q.2 ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  have e : domRestrict {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} (fun q : Ξ × (Fin 4 → ℂ) => Dh d q.1 q.2) =
      fun q => ((NN q.1.2 : ℝ) : ℂ) • d (q.1.1, nX q.1.2 q.2) := funext fun q => Dh_pos d _ q.2
  rw [e]
  have c0 : Continuous fun q : {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} => q.1.2 := continuous_snd.comp continuous_subtype_val
  have c1 : Continuous fun q : {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} => NN q.1.2 := NN_cont.comp c0
  have c2 : Continuous fun q : {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} => (NN q.1.2)⁻¹ :=
    c1.inv₀ fun q h0 => q.2.2 (NN_eq_zero h0)
  have c3 : Continuous fun q : {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} => nX q.1.2 q.2 :=
    ((Complex.continuous_ofReal.comp c2).smul c0).subtype_mk _
  have c4 := hd.comp ((continuous_fst.comp continuous_subtype_val : Continuous fun q : {q : Ξ × (Fin 4 → ℂ) | q.2 ∈ Cone ∧ q.2 ≠ 0} => q.1.1).prodMk c3)
  exact (Complex.continuous_ofReal.comp c1).smul c4

/-- homogeneous extension of a scalar function -/
noncomputable def Gx (G : X6 → ℝ) (ν : Fin 4 → ℂ) : ℂ := Dh (Ξ := Unit) (fun q => (G q.2 : ℂ)) () ν

lemma Gx_contOn {G : X6 → ℝ} (hG : Continuous G) : ContinuousOn (Gx G) Cone := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ μ, ‖G μ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ.bddAbove_image hG.norm.continuousOn)
    exact ⟨C, fun μ => hC ⟨μ, mem_univ _, rfl⟩⟩
  intro ν hν
  by_cases h0 : ν = 0
  · subst h0
    have h1 : Gx G 0 = 0 := Dh_zero _ _
    unfold ContinuousWithinAt
    rw [h1]
    have h2 : Filter.Tendsto (fun ν => NN ν * C) (𝓝[Cone] 0) (𝓝 0) := by
      have h3 : Continuous fun ν => NN ν * C := NN_cont.mul continuous_const
      have h4 := h3.tendsto 0
      have h5 : NN (0 : Fin 4 → ℂ) = 0 := by simpa using NN_smul 0 0
      rw [h5, zero_mul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun ν => ?_) h2
    by_cases h : ν ∈ Cone ∧ ν ≠ 0
    · rw [Gx, Dh_pos _ _ h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (NN_nonneg ν), Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC _) (NN_nonneg ν)
    · rw [Gx, Dh, dif_neg h, norm_zero]
      by_cases h6 : ν = 0
      · subst h6
        have h5 : NN (0 : Fin 4 → ℂ) = 0 := by simpa using NN_smul 0 0
        rw [h5, zero_mul]
      · exact mul_nonneg (NN_nonneg _) ((norm_nonneg _).trans (hC ⟨![1, 0, 0, 0], by
          constructor
          · simp only [NN, pr]
            have : ‖(![(1:ℂ), 0, 0] : Fin 3 → ℂ)‖ = 1 := by
              refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
              · fin_cases i <;> simp
              · simpa using norm_le_pi_norm (![(1:ℂ), 0, 0] : Fin 3 → ℂ) 0
            simpa using this
          · show ((0 : ℂ)) ^ 3 = _
            simp⟩))
  · have hd : Continuous fun q : Unit × X6 => (G q.2 : ℂ) := Complex.continuous_ofReal.comp (hG.comp continuous_snd)
    have h1 := Dh_contOn hd ((), ν) ⟨hν, h0⟩
    have h2 : ContinuousWithinAt (fun ν : Fin 4 → ℂ => ((), ν)) Cone ν := by fun_prop
    have h3 := h1.comp_of_preimage_mem_nhdsWithin h2 (by
      have : {ν' : Fin 4 → ℂ | ν' ≠ 0} ∈ 𝓝 ν := isOpen_ne.mem_nhds h0
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with ν' a b using ⟨a, b⟩)
    exact h3

abbrev PP := Oct × Oct

noncomputable def rr (p : PP) : ℝ := nn p.1 + nn p.2
lemma rr_cont : Continuous rr := (nn_cont.comp continuous_fst).add (nn_cont.comp continuous_snd)
lemma rr_nonneg (p : PP) : 0 ≤ rr p := add_nonneg (nn_nonneg _) (nn_nonneg _)
lemma nn_eq_zero {z : Oct} (h : nn z = 0) : z = 0 := by
  by_contra h1
  have := ip_pos h1
  rw [← nn_sq, h] at this; simp at this
lemma nn_zero' : nn 0 = 0 := by simp [nn, ip]
lemma rr_eq_zero {p : PP} (h : rr p = 0) : p = 0 := by
  have h1 := nn_nonneg p.1
  have h2 := nn_nonneg p.2
  unfold rr at h
  exact Prod.ext (nn_eq_zero (by linarith)) (nn_eq_zero (by linarith))

noncomputable def nu (p : PP) (μ : Fin 4 → ℂ) : Fin 4 → ℂ := ![μ 0, rr p * μ 1, rr p * μ 2, rr p * μ 3]
lemma nu_cont : Continuous fun q : PP × (Fin 4 → ℂ) => nu q.1 q.2 := by
  have h : Continuous fun q : PP × (Fin 4 → ℂ) => ((rr q.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (rr_cont.comp continuous_fst)
  refine continuous_pi fun i => ?_
  fin_cases i
  · show Continuous fun q : PP × (Fin 4 → ℂ) => q.2 0
    exact (continuous_apply 0).comp continuous_snd
  · exact h.mul ((continuous_apply 1).comp continuous_snd)
  · exact h.mul ((continuous_apply 2).comp continuous_snd)
  · exact h.mul ((continuous_apply 3).comp continuous_snd)
lemma nu_smul (w : ℂ) (p : PP) (μ : Fin 4 → ℂ) : nu p (w • μ) = w • nu p μ := by
  ext i; fin_cases i <;> simp [nu] <;> ring
lemma nu_mem (p : PP) {μ : Fin 4 → ℂ} (h : μ ∈ Cone) : nu p μ ∈ Cone := by
  have h1 : (((rr p : ℝ) : ℂ) • μ) ∈ Cone := Cone_rsmul (rr_nonneg p) h
  exact h1

open Classical in
noncomputable def xs (X : Oct) : S7 := if h : X ≠ 0 then ⟨nz X, nz_unit h⟩ else ⟨o1, o1_u⟩
lemma xs_ne {X : Oct} (h : X ≠ 0) : xs X = ⟨nz X, nz_unit h⟩ := dif_pos h
lemma xs_zero : xs 0 = ⟨o1, o1_u⟩ := dif_neg (fun h => h rfl)
lemma xs_contOn : ContinuousOn xs {X | X ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  have e : domRestrict {X : Oct | X ≠ 0} xs = fun X => ⟨nz X.1, nz_unit X.2⟩ := funext fun X => xs_ne X.2
  rw [e]
  exact (nz_cont continuous_subtype_val fun X => X.2).subtype_mk _

noncomputable def xi (p : PP) : S7 × Oct := (xs p.1, (nn p.1)⁻¹ • p.2)
lemma xi_contAt {p : PP} (h : p.1 ≠ 0) : ContinuousAt xi p := by
  have h1 : ContinuousAt xs p.1 := xs_contOn.continuousAt (isOpen_ne.mem_nhds h)
  have h2 : ContinuousAt (fun p : PP => xs p.1) p := ContinuousAt.comp (f := fun p : PP => p.1) h1 continuous_fst.continuousAt
  have h3 : ContinuousAt (fun p : PP => nn p.1) p := (nn_cont.comp continuous_fst).continuousAt
  have h4 : ContinuousAt (fun p : PP => (nn p.1)⁻¹ • p.2) p := (h3.inv₀ (fun h0 => h (nn_eq_zero h0))).smul continuous_snd.continuousAt
  exact h2.prodMk h4

lemma LL_far {p : PP} (h : 3 * nn p.1 ≤ nn p.2) : 3 ≤ LL (xi p).1.1 (xi p).2 := by
  by_cases h0 : p.1 = 0
  · refine le_trans ?_ (le_max_right _ _)
    show 3 ≤ qq (xs p.1).1
    rw [h0, xs_zero]
    show 3 ≤ qq o1
    simp [qq, o1]; norm_num
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : 0 < nn p.1 := lt_of_le_of_ne (nn_nonneg _) fun h2 => h0 (nn_eq_zero h2.symm)
    show 3 ≤ nn ((nn p.1)⁻¹ • p.2)
    rw [nn_smul (inv_nonneg.2 h1.le), inv_mul_eq_div, le_div_iff₀ h1]
    exact h

lemma K_compact : IsCompact {ξ : S7 × Oct | nn ξ.2 ≤ 3} := by
  have h1 : IsCompact {z : Oct | nn z ≤ 3} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le nn_cont continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Oct)) (r := 3)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have h2 := norm_sq_le z
    rw [← nn_sq] at h2
    have h3 : nn z ≤ 3 := hz
    have := nn_nonneg z
    nlinarith [norm_nonneg z]
  have h2 := (isCompact_univ (X := S7)).prod h1
  convert h2 using 1
  ext ξ; simp

lemma bound_G {d : (S7 × Oct) × X6 → C9} (hd : Continuous d) (h3 : ∀ ξ μ, 3 ≤ LL ξ.1.1 ξ.2 → d (ξ, μ) = 0) :
    ∃ G : X6 → ℝ, Continuous G ∧ (∀ ξ μ, ‖d (ξ, μ)‖ ≤ G μ) ∧ ∀ μ, (∀ ξ, d (ξ, μ) = 0) → G μ = 0 := by
  haveI : CompactSpace {ξ : S7 × Oct | nn ξ.2 ≤ 3} := isCompact_iff_compactSpace.1 K_compact
  have c1 : Continuous fun q : X6 × {ξ : S7 × Oct | nn ξ.2 ≤ 3} => d (q.2.1, q.1) := hd.comp (by fun_prop)
  let F : X6 → C({ξ : S7 × Oct | nn ξ.2 ≤ 3}, C9) := fun μ => ⟨fun ξ => d (ξ.1, μ), hd.comp (by fun_prop)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ c1
  refine ⟨fun μ => ‖F μ‖, hF.norm, fun ξ μ => ?_, fun μ h => ?_⟩
  · by_cases h : nn ξ.2 ≤ 3
    · exact (F μ).norm_coe_le_norm ⟨ξ, h⟩
    · rw [h3 ξ μ ((not_le.1 h).le.trans (le_max_left _ _)), norm_zero]; exact norm_nonneg _
  · have : F μ = 0 := by ext1 ξ; exact h ξ.1
    show ‖F μ‖ = 0
    rw [this, norm_zero]

lemma Dh_cont {d : (S7 × Oct) × X6 → C9} (hd : Continuous d) (h3 : ∀ ξ μ, 3 ≤ LL ξ.1.1 ξ.2 → d (ξ, μ) = 0)
    (h4 : ∀ ξ (μ : X6), μ.1 1 = 0 → μ.1 2 = 0 → μ.1 3 = 0 → d (ξ, μ) = 0) :
    ContinuousOn (fun q : PP × (Fin 4 → ℂ) => Dh d (xi q.1) (nu q.1 q.2)) (univ ×ˢ Cone) := by
  obtain ⟨G, hG, hG1, hG2⟩ := bound_G hd h3
  rintro ⟨p, μ⟩ ⟨-, hμ⟩
  have hμ' : μ ∈ Cone := hμ
  have cn : ContinuousWithinAt (fun q : PP × (Fin 4 → ℂ) => nu q.1 q.2) (univ ×ˢ Cone) (p, μ) := nu_cont.continuousWithinAt
  -- the squeeze case
  have key : Gx G (nu p μ) = 0 → ContinuousWithinAt (fun q : PP × (Fin 4 → ℂ) => Dh d (xi q.1) (nu q.1 q.2)) (univ ×ˢ Cone) (p, μ) := by
    intro h0
    have hb : ∀ q : PP × (Fin 4 → ℂ), ‖Dh d (xi q.1) (nu q.1 q.2)‖ ≤ ‖Gx G (nu q.1 q.2)‖ := by
      intro q
      by_cases h : nu q.1 q.2 ∈ Cone ∧ nu q.1 q.2 ≠ 0
      · rw [Gx, Dh_pos _ _ h, Dh_pos _ _ h, norm_smul, norm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Complex.norm_real]
        exact (hG1 _ _).trans (le_abs_self _)
      · rw [Dh, dif_neg h, norm_zero]; exact norm_nonneg _
    have h1 : Dh d (xi p) (nu p μ) = 0 := by
      have := hb (p, μ)
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    unfold ContinuousWithinAt
    show Filter.Tendsto _ _ (𝓝 (Dh d (xi p) (nu p μ)))
    rw [h1]
    refine squeeze_zero_norm hb ?_
    have h2 : ContinuousWithinAt (Gx G) Cone (nu p μ) := Gx_contOn hG _ (nu_mem p hμ')
    have h5 : ContinuousWithinAt (fun q : PP × (Fin 4 → ℂ) => Gx G (nu q.1 q.2)) (univ ×ˢ Cone) (p, μ) :=
      ContinuousWithinAt.comp (g := Gx G) (f := fun q : PP × (Fin 4 → ℂ) => nu q.1 q.2) (x := (p, μ)) h2 cn (fun q hq => nu_mem _ hq.2)
    have h6 := h5.norm
    unfold ContinuousWithinAt at h6
    simp only [h0, norm_zero] at h6
    exact h6
  by_cases hn : nu p μ = 0
  · exact key (by rw [hn]; exact Dh_zero _ _)
  by_cases hX : p.1 = 0
  · by_cases hz : p.2 = 0
    · refine key ?_
      have hr : rr p = 0 := by rw [rr, hX, hz, nn_zero', add_zero]
      rw [Gx, Dh_pos _ _ ⟨nu_mem p hμ', hn⟩]
      show _ • ((G (nX (nu p μ) ⟨nu_mem p hμ', hn⟩) : ℝ) : ℂ) = 0
      rw [hG2 _ fun ξ => h4 ξ _ ?_ ?_ ?_, Complex.ofReal_zero, smul_zero] <;> simp [nX, nu, hr]
    · have hU : {q : PP × (Fin 4 → ℂ) | 3 * nn q.1.1 < nn q.1.2} ∈ 𝓝 (p, μ) := by
        refine (isOpen_lt (continuous_const.mul (nn_cont.comp (continuous_fst.comp continuous_fst))) (nn_cont.comp (continuous_snd.comp continuous_fst))).mem_nhds ?_
        show 3 * nn p.1 < nn p.2
        rw [hX, nn_zero', mul_zero]
        exact lt_of_le_of_ne (nn_nonneg _) fun h => hz (nn_eq_zero h.symm)
      have hz : ∀ q ∈ {q : PP × (Fin 4 → ℂ) | 3 * nn q.1.1 < nn q.1.2}, Dh d (xi q.1) (nu q.1 q.2) = 0 := by
        intro q hq
        by_cases h : nu q.1 q.2 ∈ Cone ∧ nu q.1 q.2 ≠ 0
        · rw [Dh_pos _ _ h, h3 _ _ (LL_far (le_of_lt hq)), smul_zero]
        · rw [Dh, dif_neg h]
      have : ContinuousAt (fun q : PP × (Fin 4 → ℂ) => Dh d (xi q.1) (nu q.1 q.2)) (p, μ) := by
        refine (continuousAt_const (y := (0 : C9))).congr ?_
        filter_upwards [hU] with q hq using (hz q hq).symm
      exact this.continuousWithinAt
  · have h1 := Dh_contOn hd (xi p, nu p μ) ⟨nu_mem p hμ', hn⟩
    have h2 : ContinuousWithinAt (fun q : PP × (Fin 4 → ℂ) => (xi q.1, nu q.1 q.2)) (univ ×ˢ Cone) (p, μ) := by
      refine ContinuousWithinAt.prodMk ?_ cn
      exact (ContinuousAt.comp (f := fun q : PP × (Fin 4 → ℂ) => q.1) (x := (p, μ)) (xi_contAt hX) continuous_fst.continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin (f := fun q : PP × (Fin 4 → ℂ) => (xi q.1, nu q.1 q.2)) (x := (p, μ)) h1 h2 (by
      have hU : {q : PP × (Fin 4 → ℂ) | nu q.1 q.2 ≠ 0} ∈ 𝓝 (p, μ) := (isOpen_ne.preimage nu_cont).mem_nhds hn
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with q a b using ⟨nu_mem _ a.2, b⟩)

/-- the direction function on the whole space -/
noncomputable def mh (p : PP) (j : Fin 8) : ℂ := rr p * MM (xi p) j.succ

lemma nX_rot {w : ℂ} (hw : w ^ 3 = 1) {ν : Fin 4 → ℂ} (h : ν ∈ Cone ∧ ν ≠ 0) (h' : w • ν ∈ Cone ∧ w • ν ≠ 0) :
    nX (w • ν) h' = rotX hw (nX ν h) := by
  apply Subtype.ext
  show (((NN (w • ν))⁻¹ : ℝ) : ℂ) • (w • ν) = w • ((((NN ν)⁻¹ : ℝ) : ℂ) • ν)
  rw [NN_smul, norm_w hw, one_mul, smul_comm]

theorem exists_s {Φ : (S7 × Oct) × X6 → C9} {w : ℂ} (hw : w ^ 3 = 1) (h1 : Continuous Φ) (h2 : ∀ x μ, Φ (x, rotX hw μ) = w • Φ (x, μ))
    (h3 : ∀ x, Φ x ≠ 0) (h4 : ∀ ξ μ, 3 ≤ LL ξ.1.1 ξ.2 → Φ (ξ, μ) = io μ.1)
    (h5 : ∀ ξ μ, isX2 μ → Φ (ξ, μ) = μ.1 0 • cv e0 + μ.1 3 • MM ξ) :
    ∃ s : PP → (Fin 4 → ℂ) → C9, ContinuousOn (Function.uncurry s) (univ ×ˢ Cone) ∧ (∀ z, ∀ μ ∈ Cone, s z (w • μ) = w • s z μ) ∧
      (∀ z, ∀ μ ∈ Cone, μ ≠ 0 → s z μ = 0 → z = 0 ∧ μ 0 = 0) ∧
      ∀ z (a : ℂ) (ρ : ℝ), 0 ≤ ρ → s z ![a, 0, 0, (ρ : ℂ)] = Fin.cons a (fun j => (ρ : ℂ) * mh z j) := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hD : ∀ ξ {ν : Fin 4 → ℂ} (h : ν ∈ Cone ∧ ν ≠ 0), io ν + Dh (fun q => Φ q - io q.2.1) ξ ν = ((NN ν : ℝ) : ℂ) • Φ (ξ, nX ν h) := by
    intro ξ ν h
    rw [Dh_pos _ _ h, smul_sub, ← io_smul, nX_smul h]; abel
  refine ⟨fun p μ => io (nu p μ) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p μ), ?_, ?_, ?_, ?_⟩
  · refine (io_cont.comp nu_cont).continuousOn.add (Dh_cont ?_ ?_ ?_)
    · exact h1.sub (io_cont.comp (continuous_subtype_val.comp continuous_snd))
    · intro ξ μ h; show Φ (ξ, μ) - io μ.1 = 0
      rw [h4 ξ μ h, sub_self]
    · intro ξ μ a b c; show Φ (ξ, μ) - io μ.1 = 0
      rw [h5 ξ μ ⟨a, b⟩, io_X2 a b, c]; simp
  · intro p μ hμ
    show io (nu p (w • μ)) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p (w • μ)) = w • (io (nu p μ) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p μ))
    rw [nu_smul]
    by_cases h0 : nu p μ = 0
    · rw [h0, smul_zero, Dh_zero, add_zero]
      have := io_smul w 0
      rwa [smul_zero] at this
    · have a : nu p μ ∈ Cone ∧ nu p μ ≠ 0 := ⟨nu_mem p hμ, h0⟩
      have b : w • nu p μ ∈ Cone ∧ w • nu p μ ≠ 0 := ⟨Cone_smul hw a.1, smul_ne_zero hw0 h0⟩
      rw [hD _ a, hD _ b, nX_rot hw a b, h2, NN_smul, norm_w hw, one_mul, smul_comm]
  · intro p μ hμ hμ0 h
    replace h : io (nu p μ) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p μ) = 0 := h
    have h0 : nu p μ = 0 := by
      by_contra h0
      have a : nu p μ ∈ Cone ∧ nu p μ ≠ 0 := ⟨nu_mem p hμ, h0⟩
      rw [hD _ a, smul_eq_zero] at h
      rcases h with h | h
      · exact h0 (NN_eq_zero (Complex.ofReal_eq_zero.1 h))
      · exact h3 _ h
    have k0 : μ 0 = 0 := congrFun h0 0
    refine ⟨?_, k0⟩
    by_contra hp
    have hr : ((rr p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => hp (rr_eq_zero h)
    refine hμ0 ?_
    have k1 : (rr p : ℂ) * μ 1 = 0 := congrFun h0 1
    have k2 : (rr p : ℂ) * μ 2 = 0 := congrFun h0 2
    have k3 : (rr p : ℂ) * μ 3 = 0 := congrFun h0 3
    ext i; fin_cases i
    · exact k0
    · exact (mul_eq_zero.1 k1).resolve_left hr
    · exact (mul_eq_zero.1 k2).resolve_left hr
    · exact (mul_eq_zero.1 k3).resolve_left hr
  · intro p a ρ hρ
    have hc : (![a, 0, 0, (ρ : ℂ)] : Fin 4 → ℂ) ∈ Cone := by
      show ((ρ : ℂ)) ^ 3 = ((‖(ρ : ℂ)‖ ^ 3 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hρ]; push_cast; rfl
    show io (nu p ![a, 0, 0, (ρ : ℂ)]) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p ![a, 0, 0, (ρ : ℂ)]) = _
    have hv : io (nu p ![a, 0, 0, (ρ : ℂ)]) + Dh (fun q => Φ q - io q.2.1) (xi p) (nu p ![a, 0, 0, (ρ : ℂ)]) =
        a • cv e0 + ((rr p : ℂ) * ρ) • MM (xi p) := by
      by_cases h0 : nu p ![a, 0, 0, (ρ : ℂ)] = 0
      · have k0 : a = 0 := congrFun h0 0
        have k3 : (rr p : ℂ) * ρ = 0 := congrFun h0 3
        rw [h0, Dh_zero, k0, k3]
        have : io 0 = 0 := by simpa using io_smul 0 0
        rw [this]; simp
      · have b : nu p ![a, 0, 0, (ρ : ℂ)] ∈ Cone ∧ nu p ![a, 0, 0, (ρ : ℂ)] ≠ 0 := ⟨nu_mem p hc, h0⟩
        have hX : isX2 (nX _ b) := by constructor <;> simp [nX, nu]
        rw [hD _ b, h5 _ _ hX, smul_add, smul_smul, smul_smul]
        have e := nX_smul b
        have e1 := congrFun e 0
        have e2 := congrFun e 3
        rw [Pi.smul_apply, smul_eq_mul] at e1 e2
        rw [e1, e2]; rfl
    rw [hv]
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [cv, e0, vv, MM_0]
    · have : cv e0 j.succ = 0 := by fin_cases j <;> simp [cv, e0, vv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, mul_zero, zero_add, Fin.cons_succ, mh]
      ring

end ToS
end OMAX

/-! ### M8a -/
open MeasureTheory Set Topology

namespace OMAX
section Refl
open OMA.S_mo_359188
open scoped Quaternion unitInterval

noncomputable def Rg (u y : Oct) : Oct := (2 * ip u y) • u - y

lemma ip_sub_left (x y z : Oct) : ip (x - y) z = ip x z - ip y z := by rw [sub_eq_add_neg, ip_add_left, ip_neg_left]; ring
lemma ip_sub_right (x y z : Oct) : ip z (x - y) = ip z x - ip z y := by rw [sub_eq_add_neg, ip_add_right, ip_neg_right]; ring
lemma Rg_ip {u : Oct} (hu : ip u u = 1) (x y : Oct) : ip (Rg u x) (Rg u y) = ip x y := by
  simp only [Rg, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, hu, ip_comm x u]; ring
lemma Rg_Rg {u : Oct} (hu : ip u u = 1) (y : Oct) : Rg u (Rg u y) = y := by
  have : ip u (Rg u y) = ip u y := by simp only [Rg, ip_sub_right, ip_smul_right, hu]; ring
  rw [Rg, this, Rg]; abel
lemma Rg_smul (u : Oct) (r : ℝ) (y : Oct) : Rg u (r • y) = r • Rg u y := by
  simp only [Rg, ip_smul_right]; module
lemma Rg_add (u x y : Oct) : Rg u (x + y) = Rg u x + Rg u y := by
  simp only [Rg, ip_add_right]; module
lemma Rg_sub (u x y : Oct) : Rg u (x - y) = Rg u x - Rg u y := by
  simp only [Rg, ip_sub_right]; module
lemma Rg_neg_left (u y : Oct) : Rg (-u) y = Rg u y := by
  simp only [Rg, ip_neg_left]; module
lemma Rg_sgn {ε : ℝ} (h : ε = 1 ∨ ε = -1) (u y : Oct) : Rg (ε • u) y = Rg u y := by
  rcases h with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, Rg_neg_left]
lemma Rg_o1 (y : Oct) : Rg o1 y = oc y := by
  rw [Rg, ip_comm, ip_o1]; apply oct_ext <;> simp [o1, oc] <;> ring
lemma oc_eq' (y : Oct) : oc y = (2 * ip y o1) • o1 - y := by rw [← Rg_o1, Rg, ip_comm]
lemma ip_oc_o1 (y : Oct) : ip (oc y) o1 = ip y o1 := by
  have := ip_oc y o1
  rwa [oc_o1] at this

lemma Rf_vv (s r : ℝ) (x y : Oct) : Rf (vv s x) (vv r y) = vv ((2 * (s * r + ip x y)) * s - r) ((2 * (s * r + ip x y)) • x - y) := by
  rw [Rf, bb_vv, vv_smul, sub_eq_add_neg, ← neg_one_smul ℝ (vv r y), vv_smul, vv_add]
  congr 1
  · ring
  · module
lemma Rf_vv0 (r : ℝ) (u y : Oct) : Rf (vv 0 u) (vv r y) = vv (-r) (Rg u y) := by
  rw [Rf_vv]; congr 1
  · ring
  · rw [Rg, zero_mul, zero_add]
lemma Rf_e0 (r : ℝ) (y : Oct) : Rf e0 (vv r y) = vv r (-y) := by
  rw [e0, Rf_vv]
  have : ip 0 y = 0 := by simp [ip]
  rw [this]; congr 1
  · ring
  · simp

/-! two real parts of a complex vector -/
noncomputable def jc (a b : Oct) : C9 := cv (vv 0 a) + Complex.I • cv (vv 0 b)
lemma mm_jc (h w : V) : mm (h, w) = jc (oo w) (w 0 • oo h) := by
  have hv : ∀ v : V, cv v = (v 0 : ℂ) • cv e0 + cv (vv 0 (oo v)) := by
    intro v
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cv, e0, vv]
    · fin_cases j <;> simp [cv, e0, vv, oo]
  have hs : cv (vv 0 (w 0 • oo h)) = (w 0 : ℂ) • cv (vv 0 (oo h)) := by
    ext i; fin_cases i <;> simp [cv, vv]
  rw [mm, jc, hs]
  show cv w + (-((w 0 : ℂ) + Complex.I * w 0 * h 0)) • cv e0 + (Complex.I * w 0) • cv h = _
  rw [hv w, hv h]
  module

lemma jc_re (a b : Oct) (i : Fin 9) : (jc a b i).re = vv 0 a i := by simp [jc, cv]
lemma jc_im (a b : Oct) (i : Fin 9) : (jc a b i).im = vv 0 b i := by simp [jc, cv]
lemma vv_inj {x y : Oct} (h : vv 0 x = vv 0 y) : x = y := by
  have := congrArg oo h
  rwa [oo_vv, oo_vv] at this
lemma jc_inj {a b a' b' : Oct} (h : jc a b = jc a' b') : a = a' ∧ b = b' := by
  constructor
  · refine vv_inj (funext fun i => ?_)
    rw [← jc_re a b, ← jc_re a' b', h]
  · refine vv_inj (funext fun i => ?_)
    rw [← jc_im a b, ← jc_im a' b', h]
lemma jc_smul (r : ℝ) (a b : Oct) : (r : ℂ) • jc a b = jc (r • a) (r • b) := by
  ext i; fin_cases i <;> simp [jc, cv, vv] <;> ring

variable {u ζ : Oct}

lemma sig_act (hu : ip u u = 1) (hz : ip ζ ζ ≤ 1) (v : V) :
    act (sig u ζ) v = Rf (vv 0 u) (Rf e1 (Rf e0 (Rf (vv (√(1 - ip ζ ζ)) ζ) v))) := by
  have h1 : bb (vv (√(1 - ip ζ ζ)) ζ) (vv (√(1 - ip ζ ζ)) ζ) = 1 := by
    rw [bb_vv, Real.mul_self_sqrt (by linarith)]; ring
  rw [sig, act_mul, act_sp2 e0_u h1, act_sp2 (by rw [bb_iv, hu]) e1_u]

lemma sig_mm (hu : ip u u = 1) (hz : ip ζ ζ ≤ 1) (y : Oct) :
    mm (act (sig u ζ) e0, act (sig u ζ) (vv 0 y)) =
      jc (Rg u (oc (y - (2 * ip ζ y) • ζ))) ((-4 * (1 - ip ζ ζ) * ip ζ y) • Rg u (oc ζ)) := by
  have hr : √(1 - ip ζ ζ) * √(1 - ip ζ ζ) = 1 - ip ζ ζ := Real.mul_self_sqrt (by linarith)
  set r := √(1 - ip ζ ζ)
  have h1 : act (sig u ζ) (vv 0 y) = vv (2 * ip ζ y * r) (Rg u (oc (y - (2 * ip ζ y) • ζ))) := by
    rw [sig_act hu hz, Rf_vv, Rf_e0, e1, Rf_vv0, Rf_vv0, Rg_o1]
    congr 1
    · ring
    · congr 2; simp
  have h2 : oo (act (sig u ζ) e0) = (-(2 * r)) • Rg u (oc ζ) := by
    rw [sig_act hu hz]
    show oo (Rf (vv 0 u) (Rf e1 (Rf e0 (Rf (vv r ζ) (vv 1 0))))) = _
    rw [Rf_vv, Rf_e0, e1, Rf_vv0, Rf_vv0, Rg_o1, oo_vv, ← Rg_smul, ← oc_smul]
    have : ip ζ 0 = 0 := by simp [ip]
    rw [this]; congr 2; module
  rw [mm_jc, h1, h2, oo_vv, vv_0, smul_smul]
  congr 2
  rw [← hr]; ring

noncomputable def fA (u ζ : Oct) : Oct := Rg u o1 - (2 * ip ζ o1) • Rg u (oc ζ)
noncomputable def fB (u ζ : Oct) : Oct := (-4 * (1 - ip ζ ζ) * ip ζ o1) • Rg u (oc ζ)

lemma sig_mm1 (hu : ip u u = 1) (hz : ip ζ ζ ≤ 1) : mm (act (sig u ζ) e0, act (sig u ζ) e1) = jc (fA u ζ) (fB u ζ) := by
  rw [e1, sig_mm hu hz, fA, fB]
  congr 1
  rw [← Rg_smul, ← Rg_sub, ← oc_smul]
  congr 1
  rw [sub_eq_add_neg, oc_add, oc_neg, oc_o1]; rfl

lemma tau_w {z : Oct} (hu : ip u u = 1) (hz : ip z z = 1) : ∃ y, act (tau u z) e1 = vv 0 y ∧ ip (octMul z u) y = ip (octMul z u) o1 := by
  refine ⟨Rg (octMul z u) (Rg u (oc (Rg z o1))), ?_, ?_⟩
  · rw [tau_act hu hz, e1, Rf_vv0, Rf_vv0, Rf_vv0, Rf_vv0, Rg_o1]; simp
  · set n := octMul z u with hn
    have nn1 : ip n n = 1 := zx_u hu hz
    have h1 : ip n u = ip z o1 := by
      have : octMul u (oc u) = o1 := by
        have := mul_oc_left u o1
        rwa [mul_o1, hu, one_smul] at this
      rw [hn, ip_mul_right, this]
    have h2 : ip u (oc z) = ip n o1 := by rw [hn, ip_mul_left, mul_o1]
    have h3 : ip n (oc z) = 2 * ip z o1 * ip n o1 - ip u o1 := by
      have h4 : octMul (oc z) z = o1 := by
        have := oc_mul_left z o1
        rwa [mul_o1, hz, one_smul] at this
      have h5 : octMul (oc z) (oc z) = (2 * ip z o1) • oc z - o1 := by
        conv_lhs => rw [oc_eq' z, ← oc_eq' z]
        nth_rw 2 [oc_eq' z]
        rw [sub_eq_add_neg, mul_add', mul_neg', mul_smul', mul_o1, h4]; abel
      conv_lhs => rw [hn, ip_mul_left, h5, ip_sub_right, ip_smul_right, h2]
    have h6 : ∀ v, ip n (Rg n v) = ip n v := fun v => by simp only [Rg, ip_sub_right, ip_smul_right, nn1]; ring
    have h7 : oc (Rg z o1) = (2 * ip z o1) • oc z - o1 := by
      rw [Rg, sub_eq_add_neg, oc_add, oc_neg, oc_smul, oc_o1]; abel
    rw [h6, h7, Rg_sub, Rg_smul, ip_sub_right, ip_smul_right]
    simp only [Rg, ip_sub_right, ip_smul_right, h1, h2, h3]
    ring

lemma nn_eq (z : Oct) : nn z = √(ip z z) := rfl
lemma nn_le_one {z : Oct} (h : nn z ≤ 1) : ip z z ≤ 1 := by
  rw [← nn_sq]; have := nn_nonneg z; nlinarith

lemma MM_b (ξ : S7 × Oct) : ∃ a b, MM ξ = jc a b ∧ (0 < ip b o1 → nn ξ.2 ≤ 1 ∧ a = fA (ph ξ.1.1) (al ξ.1.1 • ξ.2) ∧ b = fB (ph ξ.1.1) (al ξ.1.1 • ξ.2)) := by
  obtain ⟨⟨x, hx⟩, z⟩ := ξ
  by_cases h2 : LL x z ≤ 2
  · have e : MM (⟨x, hx⟩, z) = mm (act (Em x z) e0, act (Em x z) e1) := if_pos h2
    have ha := clamp_mem (2 - qq x)
    by_cases h1 : nn z ≤ 1
    · refine ⟨fA (ph x) (al x • z), fB (ph x) (al x • z), ?_, fun _ => ⟨h1, rfl, rfl⟩⟩
      rw [e, Em_in h1, sig_mm1 (ph_u hx)]
      rw [ip_smul_smul]
      have h3 := nn_le_one h1
      have h4 := ip_self_nonneg z
      have h5 : al x ^ 2 ≤ 1 := by unfold al; nlinarith [ha.1, ha.2]
      nlinarith [sq_nonneg (al x)]
    · push Not at h1
      have hz : z ≠ 0 := by
        rintro rfl; rw [nn_zero'] at h1; linarith
      obtain ⟨y, hy1, hy2⟩ := tau_w (ph_u hx) (nz_unit hz)
      set n := octMul (nz z) (ph x) with hn
      have n1 : ip n n = 1 := zx_u (ph_u hx) (nz_unit hz)
      obtain ⟨η, hη⟩ : ∃ η, η = al x * max 0 (2 - nn z) := ⟨_, rfl⟩
      have hη0 : 0 ≤ η := by rw [hη]; exact mul_nonneg ha.1 (le_max_left _ _)
      have hη1 : η ≤ 1 := by
        rw [hη]
        have h4 : max 0 (2 - nn z) ≤ 1 := max_le zero_le_one (by linarith)
        have h5 : al x ≤ 1 := ha.2
        have h6 : 0 ≤ al x := ha.1
        have h7 := le_max_left 0 (2 - nn z)
        nlinarith
      have hu : ip (η • n) (η • n) ≤ 1 := by rw [ip_smul_smul, n1]; nlinarith
      have e2 : Em x z = sig o1 (η • n) * tau (ph x) (nz z) := by rw [Em_out hx h1.le, hη]
      refine ⟨Rg o1 (oc (y - (2 * ip (η • n) y) • (η • n))), (-4 * (1 - ip (η • n) (η • n)) * ip (η • n) y) • Rg o1 (oc (η • n)), ?_, ?_⟩
      · rw [e, e2, act_mul, act_mul, (tau_St (ph_u hx) (nz_unit hz)).1, hy1, sig_mm o1_u hu]
      · intro h
        exfalso
        rw [Rg_o1, oc_oc, ip_smul_left, ip_smul_left η n y, ip_smul_left η n o1, hy2] at h
        have h4 : 0 ≤ (1 - ip (η • n) (η • n)) * (η * ip n o1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        nlinarith
  · push Not at h2
    refine ⟨(1 - clamp (2 * LL x z - 5)) • ww x z, clamp (2 * LL x z - 5) • oi, ?_, ?_⟩
    · rw [MM_out h2.le]
      show ka _ (ww x z) = _
      ext i; fin_cases i <;> simp [ka, jc, cv, vv, e2, oi] <;> ring
    · intro h
      rw [ip_smul_left] at h
      have : ip oi o1 = 0 := by simp [ip, oi, o1]
      rw [this, mul_zero] at h
      exact absurd h (lt_irrefl _)

end Refl
end OMAX

/-! ### M8b -/
open MeasureTheory Set Topology

namespace OMAX
section LeftInv
open OMA.S_mo_359188
open scoped Quaternion unitInterval

noncomputable def kf (c : PP) : ℝ := -ip c.1 c.2
noncomputable def bf (c : PP) : ℝ := ip c.2 c.2
noncomputable def sf (c : PP) : ℝ := (√(bf c ^ 2 + 4 * kf c ^ 2) - bf c) / (2 * kf c)
noncomputable def Rc (c : PP) : ℝ := (1 + sf c) / 2
noncomputable def Tz (c : PP) : Oct := c.1 - (2 * Rc c)⁻¹ • c.2
noncomputable def uf (c : PP) : Oct := nz (nz (Tz c) + o1)
noncomputable def tf (c : PP) : ℝ := √(1 - Rc c)
noncomputable def Lf (c : PP) : ℝ := nn (Tz c) / (1 + tf c)
noncomputable def Sf (c : PP) : PP := (Lf c • uf c, (-(Lf c * tf c)) • oc (Rg (uf c) (nz c.2)))

structure Core (c : PP) (U : Oct) (ρ R : ℝ) : Prop where
  R0 : 1 / 2 < R
  R1 : R < 1
  k0 : 0 < kf c
  b0 : 0 < bf c
  hR : Rc c = R
  hT : Tz c = ρ • U

lemma core {U q : Oct} {ρ R t : ℝ} (hρ : 0 < ρ) (hU : ip U U = 1) (hq : ip q q = 1 - R) (ht : ip U q = t) (hR0 : 0 ≤ R)
    (hk : ip (ρ • (U - (2 * t) • q)) (ρ • (-4 * R * t) • q) < 0) :
    t ≠ 0 ∧ Core (ρ • (U - (2 * t) • q), ρ • (-4 * R * t) • q) U ρ R := by
  have e1 : ip (ρ • (U - (2 * t) • q)) (ρ • (-4 * R * t) • q) = -(4 * (ρ * t) ^ 2 * R * (2 * R - 1)) := by
    simp only [ip_smul_left, ip_smul_right, ip_sub_left, hq, ht]; ring
  have e2 : ip (ρ • (-4 * R * t) • q) (ρ • (-4 * R * t) • q) = 16 * (ρ * t) ^ 2 * R ^ 2 * (1 - R) := by
    simp only [ip_smul_left, ip_smul_right, hq]; ring
  rw [e1] at hk
  have hk' : 0 < 4 * (ρ * t) ^ 2 * R * (2 * R - 1) := by linarith
  have ht0 : t ≠ 0 := by rintro rfl; simp at hk'
  have h1 : 0 < (ρ * t) ^ 2 := by positivity
  have hR1 : 1 / 2 < R := by
    by_contra h
    have : 4 * (ρ * t) ^ 2 * R * (2 * R - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hR2 : R < 1 := by
    have h2 : 0 ≤ ip q q := ip_self_nonneg q
    rcases h2.lt_or_eq with h | h
    · linarith
    · exfalso
      have := ip_self_eq h.symm
      rw [this] at ht
      exact ht0 (by rw [← ht]; simp [ip])
  refine ⟨ht0, ?_⟩
  set c : PP := (ρ • (U - (2 * t) • q), ρ • (-4 * R * t) • q) with hc
  have k1 : kf c = 4 * (ρ * t) ^ 2 * R * (2 * R - 1) := by
    show -ip (ρ • (U - (2 * t) • q)) (ρ • (-4 * R * t) • q) = _
    rw [e1, neg_neg]
  have b1 : bf c = 16 * (ρ * t) ^ 2 * R ^ 2 * (1 - R) := e2
  have b0 : 0 < bf c := by
    rw [b1]
    have : 0 < 1 - R := by linarith
    positivity
  have k0 : 0 < kf c := by rw [k1]; exact hk'
  have s1 : √(bf c ^ 2 + 4 * kf c ^ 2) = 2 * kf c * (2 * R - 1) + bf c := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have : 0 < 2 * R - 1 := by linarith
                                                   positivity)]
    rw [k1, b1]; ring
  have hs : Rc c = R := by
    rw [Rc, sf, s1]
    field_simp
    ring
  refine ⟨hR1, hR2, k0, b0, hs, ?_⟩
  rw [Tz, hs]
  show ρ • (U - (2 * t) • q) - (2 * R)⁻¹ • (ρ • (-4 * R * t) • q) = _
  have : R ≠ 0 := by linarith
  have e3 : (2 * R)⁻¹ • (ρ • (-4 * R * t) • q) = (-(2 * ρ * t)) • q := by
    rw [smul_smul, smul_smul]; congr 1; field_simp; ring
  rw [e3]; module

lemma nz_smul_unit {r ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : 0 < ε * r) {u : Oct} (hu : ip u u = 1) : nz (r • u) = ε • u := by
  have h2 : √(ip (r • u) (r • u)) = ε * r := by
    rw [ip_smul_smul, hu, mul_one, Real.sqrt_eq_iff_eq_sq (sq_nonneg _) h.le]
    rcases hε with rfl | rfl <;> ring_nf
  rw [nz, h2, smul_smul]
  congr 1
  have : r ≠ 0 := by rintro rfl; simp at h
  rcases hε with rfl | rfl <;> field_simp

lemma nn_unit {u : Oct} (hu : ip u u = 1) : nn u = 1 := by rw [nn_eq, hu, Real.sqrt_one]

/-- the value of the model map in the inner region -/
noncomputable def Vm (ρ : ℝ) (u ζ : Oct) : PP := (ρ • fA u ζ, ρ • fB u ζ)

lemma core_Vm {ρ : ℝ} {u ζ : Oct} (hρ : 0 < ρ) (hu : ip u u = 1) (hz : ip ζ ζ ≤ 1) (hk : ip (Vm ρ u ζ).1 (Vm ρ u ζ).2 < 0) :
    ip ζ o1 ≠ 0 ∧ Core (Vm ρ u ζ) (Rg u o1) ρ (1 - ip ζ ζ) := by
  refine core (U := Rg u o1) (q := Rg u (oc ζ)) (R := 1 - ip ζ ζ) (t := ip ζ o1) hρ ?_ ?_ ?_ (by linarith) hk
  · rw [Rg_ip hu, o1_u]
  · rw [Rg_ip hu, ip_oc]; ring
  · rw [Rg_ip hu, ip_comm, ip_oc_o1]

lemma Core.nz_T {c : PP} {U : Oct} {ρ R : ℝ} (h : Core c U ρ R) (hρ : 0 < ρ) (hU : ip U U = 1) : nz (Tz c) = U := by
  rw [h.hT, nz_smul_unit (Or.inl rfl) (by linarith) hU, one_smul]
lemma Core.nn_T {c : PP} {U : Oct} {ρ R : ℝ} (h : Core c U ρ R) (hρ : 0 < ρ) (hU : ip U U = 1) : nn (Tz c) = ρ := by
  rw [h.hT, nn_smul hρ.le, nn_unit hU, mul_one]

lemma Sf_Vm {ρ : ℝ} {u ζ : Oct} (hρ : 0 < ρ) (hu : ip u u = 1) (hz : ip ζ ζ ≤ 1) (hk : ip (Vm ρ u ζ).1 (Vm ρ u ζ).2 < 0)
    {ε₁ ε₂ : ℝ} (h1 : ε₁ = 1 ∨ ε₁ = -1) (h2 : ε₂ = 1 ∨ ε₂ = -1) (h3 : 0 < ε₁ * ip u o1) (h4 : 0 < ε₂ * ip ζ o1) :
    Sf (Vm ρ u ζ) = (ε₁ • (ρ / (1 + nn ζ)) • u, ε₂ • (ρ / (1 + nn ζ)) • ζ) := by
  obtain ⟨-, h⟩ := core_Vm hρ hu hz hk
  have hU : ip (Rg u o1) (Rg u o1) = 1 := by rw [Rg_ip hu, o1_u]
  have a1 : uf (Vm ρ u ζ) = ε₁ • u := by
    rw [uf, h.nz_T hρ hU, Rg, sub_add_cancel, nz_smul_unit h1 (by linarith) hu]
  have a2 : tf (Vm ρ u ζ) = nn ζ := by rw [tf, h.hR, nn_eq]; congr 1; ring
  have a3 : Lf (Vm ρ u ζ) = ρ / (1 + nn ζ) := by rw [Lf, h.nn_T hρ hU, a2]
  have hR := h.R1
  have hR0 := h.R0
  have a4 : nn ζ • nz (Vm ρ u ζ).2 = (-ε₂) • Rg u (oc ζ) := by
    have hz0 : 0 < ip ζ ζ := by linarith
    have hn : 0 < nn ζ := Real.sqrt_pos.2 hz0
    have e : (Vm ρ u ζ).2 = (ρ * (-4 * (1 - ip ζ ζ) * ip ζ o1) * nn ζ) • ((nn ζ)⁻¹ • Rg u (oc ζ)) := by
      show ρ • ((-4 * (1 - ip ζ ζ) * ip ζ o1) • Rg u (oc ζ)) = _
      rw [smul_smul, smul_smul]; congr 1; field_simp
    have hq : ip ((nn ζ)⁻¹ • Rg u (oc ζ)) ((nn ζ)⁻¹ • Rg u (oc ζ)) = 1 := by
      rw [ip_smul_smul, Rg_ip hu, ip_oc, ← nn_sq]; field_simp
    rw [e, nz_smul_unit (ε := -ε₂) (by rcases h2 with rfl | rfl <;> simp) ?_ hq, smul_smul, smul_smul]
    · congr 1; field_simp
    · have : -ε₂ * (ρ * (-4 * (1 - ip ζ ζ) * ip ζ o1) * nn ζ) = 4 * ρ * (1 - ip ζ ζ) * nn ζ * (ε₂ * ip ζ o1) := by ring
      rw [this]
      have : 0 < 1 - ip ζ ζ := by linarith
      positivity
  rw [Sf, a1, a2, a3]
  refine Prod.ext ?_ ?_
  · show (ρ / (1 + nn ζ)) • ε₁ • u = ε₁ • (ρ / (1 + nn ζ)) • u
    rw [smul_comm]
  · show (-(ρ / (1 + nn ζ) * nn ζ)) • oc (Rg (ε₁ • u) (nz (Vm ρ u ζ).2)) = ε₂ • (ρ / (1 + nn ζ)) • ζ
    have : (-(ρ / (1 + nn ζ) * nn ζ)) • oc (Rg (ε₁ • u) (nz (Vm ρ u ζ).2)) = (-(ρ / (1 + nn ζ))) • oc (Rg u (nn ζ • nz (Vm ρ u ζ).2)) := by
      rw [Rg_sgn h1, Rg_smul, oc_smul, smul_smul]; congr 1; ring
    rw [this, a4, Rg_smul, Rg_Rg hu, oc_smul, oc_oc]
    module

end LeftInv
end OMAX

/-! ### M8c -/
open MeasureTheory Set Topology

namespace OMAX
section Uniq
open OMA.S_mo_359188
open scoped Quaternion unitInterval

lemma MM_in {ξ : S7 × Oct} (h1 : nn ξ.2 ≤ 1) (h2 : LL ξ.1.1 ξ.2 ≤ 2) :
    MM ξ = jc (fA (ph ξ.1.1) (al ξ.1.1 • ξ.2)) (fB (ph ξ.1.1) (al ξ.1.1 • ξ.2)) := by
  have ha := clamp_mem (2 - qq ξ.1.1)
  rw [MM, if_pos h2, Em_in h1, sig_mm1 (ph_u ξ.1.2)]
  rw [ip_smul_smul]
  have h3 := nn_le_one h1
  have h4 := ip_self_nonneg ξ.2
  have h5 : al ξ.1.1 ^ 2 ≤ 1 := by unfold al; nlinarith [ha.1, ha.2]
  nlinarith [sq_nonneg (al ξ.1.1)]

lemma finrank_H : Module.finrank ℝ ℍ = 4 := by
  rw [Quaternion.finrank_eq_four]
lemma finrank_Oct : Module.finrank ℝ Oct = 8 := by rw [Module.finrank_prod, finrank_H]
lemma finrank_PP : Module.finrank ℝ PP = 16 := by rw [Module.finrank_prod, finrank_Oct]

noncomputable def encL : PP →ₗ[ℝ] (Fin 8 → ℂ) where
  toFun c := fun j => jc c.1 c.2 j.succ
  map_add' c d := by
    ext j; fin_cases j <;> simp [jc, cv, vv] <;> ring
  map_smul' r c := by
    ext j
    have := congrFun (jc_smul r c.1 c.2) j.succ
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    rw [← this]; rfl

lemma jc_0 (a b : Oct) : jc a b 0 = 0 := by simp [jc, cv, vv]
lemma encL_inj : Function.Injective encL := by
  intro c d h
  have : jc c.1 c.2 = jc d.1 d.2 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [jc_0, jc_0]
    · exact congrFun h j
  exact Prod.ext (jc_inj this).1 (jc_inj this).2

noncomputable def enc : PP ≃L[ℝ] (Fin 8 → ℂ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq encL encL_inj (by rw [finrank_PP]; simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).toContinuousLinearEquiv
lemma enc_apply (c : PP) (j : Fin 8) : enc c j = jc c.1 c.2 j.succ := rfl

noncomputable def Mo (p : PP) : PP := Vm (rr p) (nz p.1) ((nn p.1)⁻¹ • p.2)

lemma mh_enc {p : PP} {a b : Oct} (h : MM (xi p) = jc a b) : mh p = enc (rr p • a, rr p • b) := by
  ext j
  rw [mh, h, enc_apply]
  exact congrFun (jc_smul (rr p) a b) j.succ

lemma ip_nz (x : Oct) : ip (nz x) o1 = (nn x)⁻¹ * ip x o1 := ip_smul_left _ _ _

def OO : Set PP := {p | p.1 ≠ 0 ∧ 2 * ip p.1 o1 < nn p.1 ∧ nn p.2 < nn p.1}
lemma OO_open : IsOpen OO := by
  refine (isOpen_ne.preimage continuous_fst).inter ((isOpen_lt ?_ (nn_cont.comp continuous_fst)).inter (isOpen_lt (nn_cont.comp continuous_snd) (nn_cont.comp continuous_fst)))
  exact continuous_const.mul (ip_cont continuous_fst continuous_const)

lemma nn_pos {x : Oct} (h : x ≠ 0) : 0 < nn x := Real.sqrt_pos.2 (ip_pos h)

lemma al_one {x : Oct} (h : x.1.re ≤ 1 / 2) : al x = 1 := by
  rw [al, clamp_one]; unfold qq; linarith

lemma mh_OO {p : PP} (h : p ∈ OO) : mh p = enc (Mo p) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hn := nn_pos h0
  have hx : (nz p.1).1.re ≤ 1 / 2 := by
    rw [← ip_o1, ip_nz, inv_mul_eq_div, div_le_iff₀ hn]; linarith
  have hu := nz_unit h0
  have e : xi p = (⟨nz p.1, hu⟩, (nn p.1)⁻¹ • p.2) := by rw [xi, xs_ne h0]
  have hz : nn ((nn p.1)⁻¹ • p.2) ≤ 1 := by
    rw [nn_smul (inv_nonneg.2 hn.le), inv_mul_eq_div, div_le_iff₀ hn]; linarith
  have hM : MM (xi p) = jc (fA (nz p.1) ((nn p.1)⁻¹ • p.2)) (fB (nz p.1) ((nn p.1)⁻¹ • p.2)) := by
    rw [e, MM_in (ξ := (⟨nz p.1, hu⟩, (nn p.1)⁻¹ • p.2)) hz (max_le (hz.trans (by norm_num)) (by
      show qq (nz p.1) ≤ 2
      unfold qq; linarith))]
    show jc (fA (ph (nz p.1)) (al (nz p.1) • _)) (fB (ph (nz p.1)) (al (nz p.1) • _)) = _
    rw [ph_id hu hx, al_one hx, one_smul]
  rw [mh_enc hM]; rfl

lemma Sf_Mo {p : PP} (h0 : p.1 ≠ 0) (h1 : nn p.2 ≤ nn p.1) (hk : ip (Mo p).1 (Mo p).2 < 0)
    {ε₁ ε₂ : ℝ} (e1 : ε₁ = 1 ∨ ε₁ = -1) (e2 : ε₂ = 1 ∨ ε₂ = -1) (h3 : 0 < ε₁ * ip p.1 o1) (h4 : 0 < ε₂ * ip p.2 o1) :
    Sf (Mo p) = (ε₁ • p.1, ε₂ • p.2) := by
  have hn := nn_pos h0
  have hz : nn ((nn p.1)⁻¹ • p.2) = nn p.2 / nn p.1 := by rw [nn_smul (inv_nonneg.2 hn.le), inv_mul_eq_div]
  have hz1 : ip ((nn p.1)⁻¹ • p.2) ((nn p.1)⁻¹ • p.2) ≤ 1 := nn_le_one (by rw [hz, div_le_one hn]; exact h1)
  have hr : 0 < rr p := by unfold rr; linarith [nn_nonneg p.2]
  rw [Mo, Sf_Vm hr (nz_unit h0) hz1 hk e1 e2 ?_ ?_, hz]
  · have hl : rr p / (1 + nn p.2 / nn p.1) = nn p.1 := by
      have := nn_nonneg p.2
      rw [rr]; field_simp
    rw [hl, nz_smul_nn h0, smul_smul (nn p.1), mul_inv_cancel₀ hn.ne', one_smul]
  · rw [ip_nz]
    have : ε₁ * ((nn p.1)⁻¹ * ip p.1 o1) = (nn p.1)⁻¹ * (ε₁ * ip p.1 o1) := by ring
    rw [this]; positivity
  · rw [ip_smul_left]
    have : ε₂ * ((nn p.1)⁻¹ * ip p.2 o1) = (nn p.1)⁻¹ * (ε₂ * ip p.2 o1) := by ring
    rw [this]; positivity

/-! the base point -/
noncomputable def X0 : Oct := (7 / 25 : ℝ) • o1 + (24 / 25 : ℝ) • oi
noncomputable def Z0 : Oct := (1 / 2 : ℝ) • o1
noncomputable def P0 : PP := (X0, Z0)
lemma oi_o1 : ip oi o1 = 0 := by simp [ip, oi, o1]
lemma X0_u : ip X0 X0 = 1 := by
  simp only [X0, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, o1_u, oi_u, oi_o1, ip_comm o1 oi]; norm_num
lemma X0_1 : ip X0 o1 = 7 / 25 := by
  simp only [X0, ip_add_left, ip_smul_left, o1_u, oi_o1]; norm_num
lemma Z0_1 : ip Z0 o1 = 1 / 2 := by rw [Z0, ip_smul_left, o1_u, mul_one]
lemma Z0_Z0 : ip Z0 Z0 = 1 / 4 := by rw [Z0, ip_smul_smul, o1_u]; norm_num
lemma nn_X0 : nn X0 = 1 := nn_unit X0_u
lemma nn_Z0 : nn Z0 = 1 / 2 := by
  rw [Z0, nn_smul (by norm_num), nn_unit o1_u, mul_one]
lemma X0_ne : X0 ≠ 0 := unit_ne X0_u
lemma Z0_ne : Z0 ≠ 0 := nn_ne (by rw [nn_Z0]; norm_num)
lemma P0_OO : P0 ∈ OO := ⟨X0_ne, by show 2 * ip X0 o1 < nn X0; rw [X0_1, nn_X0]; norm_num, by show nn Z0 < nn X0; rw [nn_X0, nn_Z0]; norm_num⟩

lemma Mo_P0 : Mo P0 = ((3 / 4 : ℝ) • Rg X0 o1, (-9 / 8 : ℝ) • Rg X0 o1) := by
  have e1 : rr P0 = 3 / 2 := by show nn X0 + nn Z0 = _; rw [nn_X0, nn_Z0]; norm_num
  have e2 : oc Z0 = (1 / 2 : ℝ) • o1 := by rw [Z0, oc_smul, oc_o1]
  rw [Mo, e1]
  show Vm (3 / 2) (nz X0) ((nn X0)⁻¹ • Z0) = _
  rw [nz_of_unit X0_u, nn_X0, inv_one, one_smul, Vm, fA, fB, e2, Rg_smul, Z0_1, Z0_Z0]
  refine Prod.ext ?_ ?_
  · show (3 / 2 : ℝ) • (Rg X0 o1 - (2 * (1 / 2) : ℝ) • (1 / 2 : ℝ) • Rg X0 o1) = (3 / 4 : ℝ) • Rg X0 o1
    module
  · show (3 / 2 : ℝ) • ((-4 * (1 - 1 / 4) * (1 / 2) : ℝ) • (1 / 2 : ℝ) • Rg X0 o1) = (-9 / 8 : ℝ) • Rg X0 o1
    module
lemma Mo_P0_neg : ip (Mo P0).1 (Mo P0).2 < 0 := by
  rw [Mo_P0]
  show ip ((3 / 4 : ℝ) • Rg X0 o1) ((-9 / 8 : ℝ) • Rg X0 o1) < 0
  rw [ip_smul_left, ip_smul_right, Rg_ip X0_u, o1_u]; norm_num
lemma Mo_P0_b : 0 < ip (Mo P0).2 o1 := by
  rw [Mo_P0]
  show 0 < ip ((-9 / 8 : ℝ) • Rg X0 o1) o1
  rw [ip_smul_left, Rg, ip_sub_left, ip_smul_left, o1_u, X0_1]; norm_num

lemma Sf_P0 : Sf (Mo P0) = P0 := by
  rw [Sf_Mo (p := P0) X0_ne P0_OO.2.2.le Mo_P0_neg (ε₁ := 1) (ε₂ := 1) (Or.inl rfl) (Or.inl rfl)
    (by show 0 < 1 * ip X0 o1; rw [X0_1]; norm_num) (by show 0 < 1 * ip Z0 o1; rw [Z0_1]; norm_num), one_smul, one_smul]

lemma ph_half {x : Oct} (hx : ip x x = 1) (h : 1 / 2 ≤ x.1.re) : 1 / 2 ≤ ip (ph x) o1 := by
  have hb := clamp_mem (4 * x.1.re - 2)
  have hne := ph_ne hx
  set v := (1 - bt x) • x + bt x • o1 with hv
  have h1 : 1 / 2 ≤ ip v o1 := by
    rw [hv, ip_add_left, ip_smul_left, ip_smul_left, o1_u, ip_o1]
    have b0 : 0 ≤ bt x := hb.1
    have b1 : bt x ≤ 1 := hb.2
    nlinarith
  have h2 : ip v v ≤ 1 := by
    have b0 : 0 ≤ bt x := hb.1
    have b1 : bt x ≤ 1 := hb.2
    have h3 : x.1.re ≤ 1 := by
      have h4 := ip_self_nonneg (x - o1)
      simp only [ip_sub_left, ip_sub_right, hx, o1_u, ip_comm o1 x] at h4
      rw [ip_o1] at h4
      linarith
    rw [hv]
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, o1_u, hx, ip_comm o1 x]
    rw [ip_o1]
    nlinarith [mul_nonneg (mul_nonneg b0 (sub_nonneg.2 b1)) (sub_nonneg.2 h3)]
  have h3 : nn v ≤ 1 := by rw [nn_eq]; exact Real.sqrt_le_one.2 h2
  have h4 := nn_pos hne
  show 1 / 2 ≤ ip (nz v) o1
  rw [ip_nz, inv_mul_eq_div, le_div_iff₀ h4]
  linarith

lemma sgn_of {r : ℝ} (h : r ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * r := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

lemma uniq {p : PP} (h : mh p = enc (Mo P0)) : ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ p = (ε₁ • X0, ε₂ • Z0) := by
  obtain ⟨a, b, hab, hb⟩ := MM_b (xi p)
  rw [mh_enc hab] at h
  have h1 := enc.injective h
  have ha1 : rr p • a = (Mo P0).1 := congrArg Prod.fst h1
  have hb1 : rr p • b = (Mo P0).2 := congrArg Prod.snd h1
  have hr : 0 < rr p := by
    rcases (rr_nonneg p).lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      have h3 := Mo_P0_b
      rw [← hb1, ← h2, zero_smul] at h3
      simp [ip] at h3
  have hb0 : 0 < ip b o1 := by
    have h3 := Mo_P0_b
    rw [← hb1, ip_smul_left] at h3
    exact (mul_pos_iff_of_pos_left hr).1 h3
  obtain ⟨c1, c2, c3⟩ := hb hb0
  set x := (xi p).1.1 with hx
  have hxu : ip x x = 1 := (xi p).1.2
  have hV : Mo P0 = Vm (rr p) (ph x) (al x • (xi p).2) := by
    rw [← h1, c2, c3]; rfl
  have hle : ip (al x • (xi p).2) (al x • (xi p).2) ≤ 1 := by
    have ha := clamp_mem (2 - qq x)
    rw [ip_smul_smul]
    have h3 := nn_le_one c1
    have h4 := ip_self_nonneg (xi p).2
    have h5 : al x ^ 2 ≤ 1 := by unfold al; nlinarith [ha.1, ha.2]
    nlinarith [sq_nonneg (al x)]
  have hneg := Mo_P0_neg
  obtain ⟨-, C1⟩ := core_Vm hr (ph_u hxu) hle (by rw [← hV]; exact hneg)
  have C2 : Core (Mo P0) (Rg X0 o1) (3 / 2) (1 - 1 / 4) := by
    have e1 : rr P0 = 3 / 2 := by show nn X0 + nn Z0 = _; rw [nn_X0, nn_Z0]; norm_num
    have e : Mo P0 = Vm (3 / 2) X0 Z0 := by
      rw [Mo, e1]
      show Vm (3 / 2) (nz X0) ((nn X0)⁻¹ • Z0) = _
      rw [nz_of_unit X0_u, nn_X0, inv_one, one_smul]
    rw [e, ← Z0_Z0]
    refine (core_Vm (by norm_num) X0_u (by rw [Z0_Z0]; norm_num) ?_).2
    rw [← e]; exact hneg
  have hU : Rg (ph x) o1 = Rg X0 o1 := by
    rw [← C2.nz_T (by norm_num) (by rw [Rg_ip X0_u, o1_u]), ← C1.nz_T hr (by rw [Rg_ip (ph_u hxu), o1_u]), hV]
  have h5 : ip (ph x) o1 ^ 2 = (7 / 25) ^ 2 := by
    have := congrArg (fun v => ip v o1) hU
    simp only [Rg, ip_sub_left, ip_smul_left, o1_u, X0_1] at this
    nlinarith
  have h6 : x.1.re ≤ 1 / 2 := by
    by_contra h7
    have := ph_half hxu (not_le.1 h7).le
    nlinarith
  have h0 : p.1 ≠ 0 := by
    intro h0
    have : x = o1 := by rw [hx, xi, h0, xs_zero]
    rw [this] at h6
    simp [o1] at h6; norm_num at h6
  have h7 : x = nz p.1 := by rw [hx, xi, xs_ne h0]
  have hV2 : Mo P0 = Mo p := by
    rw [hV, ph_id hxu h6, al_one h6, one_smul, h7]; rfl
  have k1 : ip p.1 o1 ≠ 0 := by
    intro h8
    rw [ph_id hxu h6, h7, ip_nz, h8] at h5
    norm_num at h5
  have k2 : ip p.2 o1 ≠ 0 := by
    intro h8
    rw [ph_id hxu h6, al_one h6, one_smul] at hV
    have h9 : (Mo P0).2 = 0 := by
      rw [hV]
      show rr p • ((-4 * _ * ip ((nn p.1)⁻¹ • p.2) o1) • _) = (0 : Oct)
      rw [ip_smul_left, h8]; simp
    have h10 := Mo_P0_b
    rw [h9] at h10; simp [ip] at h10
  obtain ⟨ε₁, a1, a2⟩ := sgn_of k1
  obtain ⟨ε₂, b1, b2⟩ := sgn_of k2
  have hn : nn p.2 ≤ nn p.1 := by
    have h8 : nn ((nn p.1)⁻¹ • p.2) ≤ 1 := c1
    have hn := nn_pos h0
    rw [nn_smul (inv_nonneg.2 hn.le), inv_mul_eq_div, div_le_iff₀ hn] at h8; linarith
  have h11 := Sf_Mo h0 hn (by rw [← hV2]; exact hneg) a1 b1 a2 b2
  rw [← hV2, Sf_P0] at h11
  have sq1 : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) → ε * ε = 1 := by rintro ε (rfl | rfl) <;> norm_num
  refine ⟨ε₁, ε₂, a1, b1, ?_⟩
  have g1 : X0 = ε₁ • p.1 := congrArg Prod.fst h11
  have g2 : Z0 = ε₂ • p.2 := congrArg Prod.snd h11
  rw [g1, g2, smul_smul, smul_smul, sq1 a1, sq1 b1, one_smul, one_smul]

end Uniq
end OMAX

/-! ### M8d -/
open MeasureTheory Set Topology

namespace OMAX
section RegF
open OMA.S_mo_359188
open scoped Quaternion unitInterval

noncomputable def ocL : Oct →L[ℝ] Oct :=
  LinearMap.toContinuousLinearMap { toFun := oc, map_add' := oc_add, map_smul' := oc_smul }
lemma ocL_apply (x : Oct) : ocL x = oc x := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → Oct} {x : F}

lemma lin_diff (L : Oct →ₗ[ℝ] ℝ) (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => L (f y)) x := by
  have h := (LinearMap.toContinuousLinearMap L).differentiableAt.comp x hf
  exact h
lemma ip_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => ip (f y) (g y)) x := by
  let L0 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.1.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L1 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.1.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L2 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.1.imJ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L3 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.1.imK, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L4 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.2.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L5 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.2.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L6 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.2.imJ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L7 : Oct →ₗ[ℝ] ℝ := { toFun := fun x => x.2.imK, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have k : ∀ L : Oct →ₗ[ℝ] ℝ, DifferentiableAt ℝ (fun y => L (f y) * L (g y)) x := fun L => (lin_diff L hf).mul (lin_diff L hg)
  have h := (((k L0).add (k L1)).add (k L2)).add (k L3) |>.add ((((k L4).add (k L5)).add (k L6)).add (k L7))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  show ip (f y) (g y) = _
  unfold ip
  rfl
lemma oc_diff (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => oc (f y)) x := by
  have h1 := ocL.differentiableAt.comp x hf
  exact h1
lemma nn_diff (hf : DifferentiableAt ℝ f x) (h : f x ≠ 0) : DifferentiableAt ℝ (fun y => nn (f y)) x := by
  have h1 := (ip_diff hf hf).sqrt (ip_pos h).ne'
  exact h1
lemma nz_diff (hf : DifferentiableAt ℝ f x) (h : f x ≠ 0) : DifferentiableAt ℝ (fun y => nz (f y)) x := by
  have h1 := ((nn_diff hf h).inv (nn_pos h).ne').smul hf
  exact h1
lemma Rg_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => Rg (f y) (g y)) x := by
  have h1 := (((differentiableAt_const (2 : ℝ)).mul (ip_diff hf hg)).smul hf).sub hg
  exact h1

lemma core0 : Core (Mo P0) (Rg X0 o1) (3 / 2) (1 - 1 / 4) := by
  have e1 : rr P0 = 3 / 2 := by show nn X0 + nn Z0 = _; rw [nn_X0, nn_Z0]; norm_num
  have e : Mo P0 = Vm (3 / 2) X0 Z0 := by
    rw [Mo, e1]
    show Vm (3 / 2) (nz X0) ((nn X0)⁻¹ • Z0) = _
    rw [nz_of_unit X0_u, nn_X0, inv_one, one_smul]
  rw [e, ← Z0_Z0]
  refine (core_Vm (by norm_num) X0_u (by rw [Z0_Z0]; norm_num) ?_).2
  rw [← e]; exact Mo_P0_neg

lemma Mo_diff : DifferentiableAt ℝ Mo P0 := by
  have h1 : DifferentiableAt ℝ (fun p : PP => p.1) P0 := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : PP => p.2) P0 := differentiableAt_snd
  have n1 := nn_diff h1 X0_ne
  have n2 := nn_diff h2 Z0_ne
  have r1 : DifferentiableAt ℝ rr P0 := n1.add n2
  have u1 := nz_diff h1 X0_ne
  have z1 := (n1.inv (nn_pos X0_ne).ne').smul h2
  have q1 := Rg_diff u1 (oc_diff z1)
  have t1 := ip_diff z1 (differentiableAt_const o1)
  have a1 := (Rg_diff u1 (differentiableAt_const o1)).sub (((differentiableAt_const (2 : ℝ)).mul t1).smul q1)
  have b1 := (((differentiableAt_const (-4 : ℝ)).mul ((differentiableAt_const (1 : ℝ)).sub (ip_diff z1 z1))).mul t1).smul q1
  have h := (r1.smul a1).prodMk (r1.smul b1)
  exact h

lemma Sf_diff : DifferentiableAt ℝ Sf (Mo P0) := by
  have C := core0
  have h1 : DifferentiableAt ℝ (fun p : PP => p.1) (Mo P0) := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : PP => p.2) (Mo P0) := differentiableAt_snd
  have k1 : DifferentiableAt ℝ kf (Mo P0) := (ip_diff h1 h2).neg
  have b1 : DifferentiableAt ℝ bf (Mo P0) := ip_diff h2 h2
  have k0 := C.k0
  have b0 := C.b0
  have s1 : DifferentiableAt ℝ sf (Mo P0) := by
    have a0 : DifferentiableAt ℝ (fun c => bf c ^ 2 + 4 * kf c ^ 2) (Mo P0) := (b1.pow 2).add ((differentiableAt_const (4 : ℝ)).mul (k1.pow 2))
    have a1 : DifferentiableAt ℝ (fun c => √(bf c ^ 2 + 4 * kf c ^ 2) - bf c) (Mo P0) := (a0.sqrt (by positivity)).sub b1
    have a2 : DifferentiableAt ℝ (fun c => 2 * kf c) (Mo P0) := (differentiableAt_const (2 : ℝ)).mul k1
    have a3 := a1.mul (a2.inv (by positivity))
    exact a3
  have r1 : DifferentiableAt ℝ Rc (Mo P0) := by
    have a0 : DifferentiableAt ℝ (fun c => 1 + sf c) (Mo P0) := (differentiableAt_const (1 : ℝ)).add s1
    have a1 := a0.mul (differentiableAt_const (2 : ℝ)⁻¹)
    exact a1
  have hR := C.hR
  have T1 : DifferentiableAt ℝ Tz (Mo P0) := by
    have a1 := h1.sub ((((differentiableAt_const (2 : ℝ)).mul r1).inv (by show 2 * Rc (Mo P0) ≠ 0; rw [hR]; norm_num)).smul h2)
    exact a1
  have hU : ip (Rg X0 o1) (Rg X0 o1) = 1 := by rw [Rg_ip X0_u, o1_u]
  have T0 : Tz (Mo P0) ≠ 0 := by
    rw [C.hT]; exact smul_ne_zero (by norm_num) (unit_ne hU)
  have u1 : DifferentiableAt ℝ uf (Mo P0) := by
    have a1 := (nz_diff T1 T0).add (differentiableAt_const o1)
    have a2 := nz_diff a1 (by
      show nz (Tz (Mo P0)) + o1 ≠ 0
      rw [C.nz_T (by norm_num) hU, Rg, sub_add_cancel, X0_1]
      exact smul_ne_zero (by norm_num) X0_ne)
    exact a2
  have t1 : DifferentiableAt ℝ tf (Mo P0) := by
    have a1 := ((differentiableAt_const (1 : ℝ)).sub r1).sqrt (by show 1 - Rc (Mo P0) ≠ 0; rw [hR]; norm_num)
    exact a1
  have L1 : DifferentiableAt ℝ Lf (Mo P0) := by
    have a0 : DifferentiableAt ℝ (fun c => 1 + tf c) (Mo P0) := (differentiableAt_const (1 : ℝ)).add t1
    have t0 : 0 ≤ tf (Mo P0) := Real.sqrt_nonneg _
    have a1 := (nn_diff T1 T0).mul (a0.inv (by positivity))
    exact a1
  have hb : (Mo P0).2 ≠ 0 := by
    intro h
    have : bf (Mo P0) = 0 := by rw [bf, h]; simp [ip]
    linarith
  have h := (L1.smul u1).prodMk ((L1.mul t1).neg.smul (oc_diff (Rg_diff u1 (nz_diff h2 hb))))
  exact h

noncomputable def DM : PP →L[ℝ] PP := fderiv ℝ Mo P0

lemma DM_det : DM.det ≠ 0 := by
  have h1 : HasFDerivAt Mo DM P0 := Mo_diff.hasFDerivAt
  have h2 := Sf_diff.hasFDerivAt.comp P0 h1
  have h3 : (Sf ∘ Mo) =ᶠ[𝓝 P0] id := by
    have c1 : ContinuousAt (fun p => ip (Mo p).1 (Mo p).2) P0 := by
      have a1 : Continuous fun p : PP => ip p.1 p.2 := ip_cont continuous_fst continuous_snd
      have a2 := a1.continuousAt.comp Mo_diff.continuousAt
      exact a2
    have c2 : ∀ᶠ p in 𝓝 P0, ip (Mo p).1 (Mo p).2 < 0 := c1.eventually (Iio_mem_nhds Mo_P0_neg)
    have c3 : ∀ᶠ p : PP in 𝓝 P0, 0 < ip p.1 o1 :=
      (ip_cont continuous_fst continuous_const).continuousAt.eventually (Ioi_mem_nhds (by show 0 < ip X0 o1; rw [X0_1]; norm_num))
    have c4 : ∀ᶠ p : PP in 𝓝 P0, 0 < ip p.2 o1 :=
      (ip_cont continuous_snd continuous_const).continuousAt.eventually (Ioi_mem_nhds (by show 0 < ip Z0 o1; rw [Z0_1]; norm_num))
    filter_upwards [OO_open.mem_nhds P0_OO, c2, c3, c4] with p a b c d
    show Sf (Mo p) = p
    rw [Sf_Mo a.1 a.2.2.le b (ε₁ := 1) (ε₂ := 1) (Or.inl rfl) (Or.inl rfl) (by linarith) (by linarith), one_smul, one_smul]
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id P0)
  intro h0
  have h5 : LinearMap.det (((fderiv ℝ Sf (Mo P0)).comp DM : PP →L[ℝ] PP) : PP →ₗ[ℝ] PP) = 1 := by
    rw [h4]; exact LinearMap.det_id
  have h6 : LinearMap.det (DM : PP →ₗ[ℝ] PP) = 0 := h0
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h6, mul_zero] at h5
  exact zero_ne_one h5

/-! symmetries -/
lemma sq_sgn {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases h with rfl | rfl <;> norm_num
lemma nn_sgn {ε : ℝ} (h : ε = 1 ∨ ε = -1) (z : Oct) : nn (ε • z) = nn z := by
  rw [nn_eq, nn_eq, ip_smul_smul, sq, sq_sgn h, one_mul]
lemma nz_sgn {ε : ℝ} (h : ε = 1 ∨ ε = -1) (z : Oct) : nz (ε • z) = ε • nz z := by
  have e : ∀ z, nz z = (nn z)⁻¹ • z := fun z => rfl
  rw [e, e, nn_sgn h, smul_comm]
lemma nz_pos {r : ℝ} (h : 0 < r) (z : Oct) : nz (r • z) = nz z := by
  have e : ∀ z, nz z = (nn z)⁻¹ • z := fun z => rfl
  rw [e, e, nn_smul h.le, smul_smul]; congr 1
  rw [mul_inv]; field_simp

noncomputable def Ls (a b : ℝ) : PP →L[ℝ] PP := (a • ContinuousLinearMap.id ℝ Oct).prodMap (b • ContinuousLinearMap.id ℝ Oct)
lemma Ls_apply (a b : ℝ) (p : PP) : Ls a b p = (a • p.1, b • p.2) := rfl
lemma Ls_det {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : LinearMap.det (Ls a b : PP →ₗ[ℝ] PP) = 1 := by
  have e : (Ls a b : PP →ₗ[ℝ] PP) = LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id) := rfl
  have h8 : ∀ {c : ℝ}, (c = 1 ∨ c = -1) → LinearMap.det (c • (LinearMap.id : Oct →ₗ[ℝ] Oct)) = 1 := by
    intro c hc
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_Oct]
    rcases hc with rfl | rfl <;> norm_num
  rw [e, LinearMap.det_prodMap, h8 ha, h8 hb, one_mul]

lemma Mo_Ls {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (p : PP) : Mo (Ls a b p) = Mo p := by
  have hr : rr (Ls a b p) = rr p := by rw [Ls_apply, rr, rr, nn_sgn ha, nn_sgn hb]
  rw [Mo, hr, Ls_apply]
  show Vm (rr p) (nz (a • p.1)) ((nn (a • p.1))⁻¹ • b • p.2) = Vm (rr p) (nz p.1) ((nn p.1)⁻¹ • p.2)
  rw [nz_sgn ha, nn_sgn ha, smul_comm _ b]
  set u := nz p.1
  set ζ := (nn p.1)⁻¹ • p.2
  have h1 : ip (b • ζ) (b • ζ) = ip ζ ζ := by rw [ip_smul_smul, sq, sq_sgn hb, one_mul]
  have h2 : ∀ y, Rg (a • u) y = Rg u y := Rg_sgn ha u
  have h3 : fA (a • u) (b • ζ) = fA u ζ := by
    rw [fA, fA, h2, h2, oc_smul, Rg_smul, ip_smul_left b ζ o1, smul_smul]
    congr 2
    linear_combination (2 * ip ζ o1) * sq_sgn hb
  have h4 : fB (a • u) (b • ζ) = fB u ζ := by
    rw [fB, fB, h1, h2, oc_smul, Rg_smul, ip_smul_left b ζ o1, smul_smul]
    congr 1
    linear_combination (-4 * (1 - ip ζ ζ) * ip ζ o1) * sq_sgn hb
  rw [Vm, Vm, h3, h4]

lemma rr_pos {r : ℝ} (h : 0 < r) (p : PP) : rr (r • p) = r * rr p := by
  show nn (r • p.1) + nn (r • p.2) = _
  rw [nn_smul h.le, nn_smul h.le, rr]; ring
lemma zz_pos {r : ℝ} (h : 0 < r) (p : PP) : (nn (r • p.1))⁻¹ • r • p.2 = (nn p.1)⁻¹ • p.2 := by
  rw [nn_smul h.le, smul_smul]; congr 1
  rw [mul_inv]; field_simp
lemma Mo_pos {r : ℝ} (h : 0 < r) (p : PP) : Mo (r • p) = r • Mo p := by
  rw [Mo, rr_pos h]
  show Vm (r * rr p) (nz (r • p.1)) ((nn (r • p.1))⁻¹ • r • p.2) = _
  rw [nz_pos h, zz_pos h]
  exact Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)
lemma xs_pos {r : ℝ} (h : 0 < r) (X : Oct) : xs (r • X) = xs X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  · have h1 : r • X ≠ 0 := smul_ne_zero h.ne' h0
    rw [xs_ne h0, xs_ne h1]
    exact Subtype.ext (nz_pos h X)
lemma mh_pos {r : ℝ} (h : 0 < r) (p : PP) : mh (r • p) = r • mh p := by
  have e : xi (r • p) = xi p := Prod.ext (xs_pos h p.1) (zz_pos h p)
  ext j
  rw [mh, e, rr_pos h, Pi.smul_apply, mh, Complex.real_smul]
  push_cast; ring

lemma OO_Ls {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : Ls a b P0 ∈ OO := by
  refine ⟨?_, ?_, ?_⟩
  · show a • X0 ≠ 0
    exact smul_ne_zero (by rcases ha with rfl | rfl <;> norm_num) X0_ne
  · show 2 * ip (a • X0) o1 < nn (a • X0)
    rw [nn_sgn ha, nn_X0, ip_smul_left, X0_1]
    rcases ha with rfl | rfl <;> norm_num
  · show nn (b • Z0) < nn (a • X0)
    rw [nn_sgn ha, nn_sgn hb, nn_X0, nn_Z0]; norm_num
lemma OO_pos {r : ℝ} (h : 0 < r) {p : PP} (hp : p ∈ OO) : r • p ∈ OO := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨smul_ne_zero h.ne' h1, ?_, ?_⟩
  · show 2 * ip (r • p.1) o1 < nn (r • p.1)
    rw [nn_smul h.le, ip_smul_left]; nlinarith
  · show nn (r • p.2) < nn (r • p.1)
    rw [nn_smul h.le, nn_smul h.le]; exact mul_lt_mul_of_pos_left h3 h

lemma mh_deriv {a b r : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hr : 0 < r) :
    HasFDerivAt mh ((enc : PP →L[ℝ] (Fin 8 → ℂ)).comp (DM.comp (Ls a b))) (r • Ls a b P0) := by
  have h1 : HasFDerivAt Mo DM P0 := Mo_diff.hasFDerivAt
  have hLL : Ls a b (Ls a b P0) = P0 := by
    rw [Ls_apply, Ls_apply]
    refine Prod.ext ?_ ?_
    · show a • a • X0 = X0
      rw [smul_smul, sq_sgn ha, one_smul]
    · show b • b • Z0 = Z0
      rw [smul_smul, sq_sgn hb, one_smul]
  have h2 : HasFDerivAt (fun p : PP => Ls a b (r⁻¹ • p)) ((Ls a b).comp (r⁻¹ • ContinuousLinearMap.id ℝ PP)) (r • Ls a b P0) := by
    have a1 : HasFDerivAt (fun p : PP => r⁻¹ • p) (r⁻¹ • ContinuousLinearMap.id ℝ PP) (r • Ls a b P0) := (hasFDerivAt_id _).const_smul r⁻¹
    have a2 := (Ls a b).hasFDerivAt.comp _ a1
    exact a2
  have e0 : Ls a b (r⁻¹ • r • Ls a b P0) = P0 := by rw [inv_smul_smul₀ hr.ne', hLL]
  have h3 : HasFDerivAt (fun p : PP => Mo (Ls a b (r⁻¹ • p))) (DM.comp ((Ls a b).comp (r⁻¹ • ContinuousLinearMap.id ℝ PP))) (r • Ls a b P0) := by
    have h1' : HasFDerivAt Mo DM (Ls a b (r⁻¹ • r • Ls a b P0)) := by rw [e0]; exact h1
    exact HasFDerivAt.comp (f := fun p : PP => Ls a b (r⁻¹ • p)) _ h1' h2
  have h4 := h3.const_smul r
  have h5 : r • DM.comp ((Ls a b).comp (r⁻¹ • ContinuousLinearMap.id ℝ PP)) = DM.comp (Ls a b) := by
    refine ContinuousLinearMap.ext fun p => ?_
    show r • DM (Ls a b (r⁻¹ • p)) = DM (Ls a b p)
    rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [h5] at h4
  have h6 : HasFDerivAt Mo (DM.comp (Ls a b)) (r • Ls a b P0) := by
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    show Mo p = r • Mo (Ls a b (r⁻¹ • p))
    rw [Mo_Ls ha hb, Mo_pos (inv_pos.2 hr), smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h7 := (enc : PP →L[ℝ] (Fin 8 → ℂ)).hasFDerivAt.comp _ h6
  refine h7.congr_of_eventuallyEq ?_
  filter_upwards [OO_open.mem_nhds (OO_pos hr (OO_Ls ha hb))] with p hp using mh_OO hp

theorem mh_reg : ∃ (J : PP ≃L[ℝ] (Fin 8 → ℂ)) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ δ > 0, ∃ c : Fin 8 → ℂ, ‖c‖ < δ ∧
    ∃ Z : Finset PP, Z.card = 4 ∧ (∀ z, mh z = c ↔ z ∈ Z) ∧ ∀ z ∈ Z, ‖z‖ < 1 ∧ ∃ D : PP →L[ℝ] (Fin 8 → ℂ),
      HasFDerivAt mh D z ∧ ((J.symm : (Fin 8 → ℂ) →L[ℝ] PP).comp D).det ≠ 0 ∧
        sg ((J.symm : (Fin 8 → ℂ) →L[ℝ] PP).comp D).det = s := by
  classical
  refine ⟨enc, sg DM.det, by unfold sg; split_ifs <;> simp, fun δ hδ => ?_⟩
  set c0 := enc (Mo P0) with hc0
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r * ‖c0‖ < δ := by
    have h0 := norm_nonneg c0
    refine ⟨min (1 / 2) (δ / (‖c0‖ + 1)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc min (1 / 2) (δ / (‖c0‖ + 1)) * ‖c0‖ ≤ δ / (‖c0‖ + 1) * ‖c0‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) h0
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hm : ∀ {a : ℝ}, a ∈ ({1, -1} : Finset ℝ) ↔ a = 1 ∨ a = -1 := by intro a; simp
  refine ⟨r • c0, by rw [norm_smul, Real.norm_of_nonneg hr.le]; exact hr2,
    (({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ)).image (fun e => r • Ls e.1 e.2 P0), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_pair (by norm_num)]
    intro e e' h
    have h1 : Ls e.1 e.2 P0 = Ls e'.1 e'.2 P0 := smul_right_injective _ hr.ne' h
    have h2 : e.1 • X0 = e'.1 • X0 := congrArg Prod.fst h1
    have h3 : e.2 • Z0 = e'.2 • Z0 := congrArg Prod.snd h1
    exact Prod.ext (smul_left_injective ℝ X0_ne h2) (smul_left_injective ℝ Z0_ne h3)
  · intro z
    rw [Finset.mem_image]
    constructor
    · intro h
      have h1 : mh (r⁻¹ • z) = c0 := by rw [mh_pos (inv_pos.2 hr), h, inv_smul_smul₀ hr.ne']
      obtain ⟨a, b, ha, hb, e⟩ := uniq h1
      refine ⟨(a, b), Finset.mk_mem_product (hm.2 ha) (hm.2 hb), ?_⟩
      show r • Ls a b P0 = z
      have : Ls a b P0 = r⁻¹ • z := e.symm
      rw [this, smul_inv_smul₀ hr.ne']
    · rintro ⟨e, he, rfl⟩
      rw [Finset.mem_product] at he
      have ha := hm.1 he.1
      have hb := hm.1 he.2
      rw [mh_pos hr, mh_OO (OO_Ls ha hb), Mo_Ls ha hb]
  · intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨e, he, rfl⟩ := hz
    rw [Finset.mem_product] at he
    have ha := hm.1 he.1
    have hb := hm.1 he.2
    refine ⟨?_, _, mh_deriv ha hb hr, ?_⟩
    · have h1 : ‖Ls e.1 e.2 P0‖ ≤ 1 := by
        rw [Ls_apply, Prod.norm_def]
        refine max_le (norm_le_one ?_) ?_
        · show ip (e.1 • X0) (e.1 • X0) = 1
          rw [ip_smul_smul, X0_u, sq, sq_sgn ha, one_mul]
        · have h2 := norm_sq_le (e.2 • Z0)
          rw [ip_smul_smul, Z0_Z0, sq e.2, sq_sgn hb] at h2
          have h3 := norm_nonneg (e.2 • Z0)
          show ‖e.2 • Z0‖ ≤ 1
          nlinarith
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg (Ls e.1 e.2 P0)]
    · have h1 : ((enc.symm : (Fin 8 → ℂ) →L[ℝ] PP).comp ((enc : PP →L[ℝ] (Fin 8 → ℂ)).comp (DM.comp (Ls e.1 e.2)))) = DM.comp (Ls e.1 e.2) := by
        refine ContinuousLinearMap.ext fun p => ?_
        exact enc.symm_apply_apply _
      have h2 : (DM.comp (Ls e.1 e.2)).det = DM.det := by
        show LinearMap.det ((DM.comp (Ls e.1 e.2) : PP →L[ℝ] PP) : PP →ₗ[ℝ] PP) = _
        rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Ls_det ha hb, mul_one]
      rw [h1, h2]
      exact ⟨DM_det, rfl⟩

end RegF
end OMAX

/-! ### M9 -/
open MeasureTheory Set Topology

namespace OMAX
section Fin9
open OMA.S_mo_359188
open scoped Quaternion unitInterval

theorem no_pullback (Y : Type) [TopologicalSpace Y] (f : C(Y, Spin9))
    (e : ContinuousMap.HomotopyEquiv SU2 (Fiber (project.comp f))) : False := by
  obtain ⟨w, hw, hw1⟩ : ∃ w : ℂ, w ^ 3 = 1 ∧ w ≠ 1 := by
    have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    exact ⟨_, h.pow_eq_one, h.ne_one (by norm_num)⟩
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := phi f e hw hw1
  obtain ⟨s, k1, k2, k3, k4⟩ := exists_s hw h1 h2 h3 h4 h5
  have D : SData PP w :=
    { s := s, m := mh, cont := k1, equi := k2, zero := k3, form := k4, reg := mh_reg }
  obtain ⟨E⟩ := exists_TData (P := PP) finrank_PP hw
  exact main_contra hw hw1 D E

end Fin9
end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359188.main) := by
  rintro ⟨Y, tY, f, e, -⟩
  exact OMAX.no_pullback Y f e

