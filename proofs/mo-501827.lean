import OMAStatements.S_mo_501827
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

open OMA.S_mo_501827
open Set Metric Filter InnerProductSpace
open scoped Laplacian Topology

namespace OMA.P_mo_501827

lemma second_nonpos {g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax g a)
    (hc : ContinuousAt g a) : iteratedDeriv 2 g a ≤ 0 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 a] (fun _ => g a) := by
    filter_upwards [hm, hmin] with t ht ht'
    exact le_antisymm ht ht'
  have hd := he.deriv.deriv_eq
  have hd0 : deriv (deriv g) a = 0 := by simpa using hd
  linarith

lemma lap_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {a : E}
    (hm : IsLocalMax f a) (hf : ContDiffAt ℝ 2 f a) : (Δ f) a ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  let v := stdOrthonormalBasis ℝ E i
  let p : ℝ → E := fun t => a + t • v
  have hp : ContDiff ℝ 2 p := by
    dsimp [p]
    fun_prop
  have hp0 : p 0 = a := by simp [p]
  have hp' : deriv p = fun _ => v := by
    funext t
    simpa [p] using (((hasDerivAt_id t).smul_const v).const_add a).deriv
  have hpm : IsLocalMax (f ∘ p) 0 := by
    apply IsLocalMax.comp_continuous _ hp.continuous.continuousAt
    rwa [hp0]
  have hc : ContinuousAt f (p 0) := hp0.symm ▸ hf.continuousAt
  have h := second_nonpos hpm (hc.comp hp.continuous.continuousAt)
  rw [iteratedDeriv_vcomp_two (hp0.symm ▸ hf) hp.contDiffAt, hp0, hp',
    show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [hp'] at h
  simp only [deriv_const, map_zero, add_zero] at h
  change iteratedFDeriv ℝ 2 f a ![v, v] ≤ 0
  have he : (![v, v] : Fin 2 → E) = fun _ => v := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact h

lemma lap_norm_sq (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    (Δ (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)) a = 2 * (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)
    a ![b i, b i]) = _
  simp only [iteratedFDeriv_two_apply, fderiv_norm_sq]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (2 : ℝ) • innerSL ℝ
  have hder : fderiv ℝ (⇑L) a = L := L.fderiv
  have hL : (2 • ⇑(innerSL ℝ (E := EuclideanSpace ℝ (Fin n)))) = ⇑L := by
    funext z
    simp [L, two_smul]
  rw [hL, hder]
  calc
    _ = ∑ _i : Fin n, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (2 : ℝ) * (innerSL ℝ (b i)) (b i) = 2
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.norm_eq_one]
      norm_num
    _ = _ := by simp [mul_comm]

lemma max_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {g : E → ℝ} (hg : Continuous g) (hs : ContDiffOn ℝ 2 g Ω)
    (hd : ∀ y ∈ Ω, 0 < (Δ g) y) {R B : ℝ} {x : E}
    (hx : x ∈ closedBall 0 R)
    (hb : ∀ y ∈ sphere 0 R, g y ≤ B)
    (ho : ∀ y ∈ closedBall 0 R, y ∉ Ω → g y ≤ B) : g x ≤ B := by
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨x, hx⟩ hg.continuousOn
  refine (hm hx).trans ?_
  by_cases hyo : y ∈ Ω
  · by_cases hyr : ‖y‖ = R
    · exact hb y (mem_sphere_zero_iff_norm.mpr hyr)
    · have hyb : y ∈ ball 0 R := mem_ball_zero_iff.mpr
        (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy) hyr)
      have hnb : closedBall (0 : E) R ∈ 𝓝 y :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall
      exact False.elim ((not_lt_of_ge (lap_nonpos (hm.isLocalMax hnb)
        (hs.contDiffAt (hΩ.mem_nhds hyo)))) (hd y hyo))
  · exact ho y hy hyo

end OMA.P_mo_501827

open OMA.P_mo_501827

theorem OMA.solution : type_of% @OMA.S_mo_501827.main := by
  intro n hn Ω hΩ u hu hz hs hd R C hR hC hb x hx
  let E := EuclideanSpace ℝ (Fin n)
  let q : E → ℝ := (1 / (n : ℝ)) • (fun y => ‖y‖ ^ 2)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : ContDiff ℝ 2 q := by
    change ContDiff ℝ 2 (fun y : E => (1 / (n : ℝ)) • ‖y‖ ^ 2)
    exact (contDiff_norm_sq ℝ).const_smul _
  have hqd (y : E) : (Δ q) y = 2 := by
    dsimp [q]
    rw [laplacian_smul _ (contDiff_norm_sq ℝ).contDiffAt, lap_norm_sq]
    simp only [smul_eq_mul]
    field_simp
    <;> ring
  have qle (y : E) (hy : y ∈ closedBall 0 R) : q y ≤ R ^ 2 / (n : ℝ) := by
    have hh := mem_closedBall_zero_iff.mp hy
    change (1 / (n : ℝ)) * ‖y‖ ^ 2 ≤ _
    rw [one_div, div_eq_mul_inv, mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (by positivity)
  have qnon (y : E) : 0 ≤ q y := by
    change 0 ≤ (1 / (n : ℝ)) * ‖y‖ ^ 2
    positivity
  have hplus : (u + q) x ≤ C * R ^ 2 + R ^ 2 / (n : ℝ) := by
    refine max_bound hΩ (hu.add hq.continuous) (hs.add hq.contDiffOn) ?_ hx ?_ ?_
    · intro y hy
      rw [(hs.contDiffAt (hΩ.mem_nhds hy)).laplacian_add hq.contDiffAt, hd y hy, hqd]
      norm_num
    · intro y hy
      exact add_le_add ((abs_le.mp (hb y hy)).2) (qle y (sphere_subset_closedBall hy))
    · intro y hy hy'
      change u y + q y ≤ _
      rw [hz y hy']
      linarith [qle y hy, mul_nonneg hC (sq_nonneg R)]
  have hminus : (-u + q) x ≤ C * R ^ 2 + R ^ 2 / (n : ℝ) := by
    refine max_bound hΩ (hu.neg.add hq.continuous) (hs.neg.add hq.contDiffOn) ?_ hx ?_ ?_
    · intro y hy
      have hneg : ContDiffAt ℝ 2 (-u) y := (hs.contDiffAt (hΩ.mem_nhds hy)).neg
      rw [hneg.laplacian_add hq.contDiffAt,
        laplacian_neg, hqd]
      norm_num [hd y hy]
    · intro y hy
      change -u y + q y ≤ _
      exact add_le_add (by linarith [(abs_le.mp (hb y hy)).1]) (qle y (sphere_subset_closedBall hy))
    · intro y hy hy'
      change -u y + q y ≤ _
      rw [hz y hy']
      linarith [qle y hy, mul_nonneg hC (sq_nonneg R)]
  change u x + q x ≤ _ at hplus
  change -u x + q x ≤ _ at hminus
  exact abs_le.mpr ⟨by linarith [qnon x], by linarith [qnon x]⟩
