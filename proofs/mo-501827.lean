import OMAStatements.S_mo_501827
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

open Set Filter Metric
open scoped Topology Laplacian

private lemma second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y h₁ h₂ using le_antisymm h₂ h₁
  have hz := hconst.deriv.deriv_eq
  simp at hz
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma line_second {f : E → ℝ} {x : E} (v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ => x + t • v |> f)) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  let g := fun t : ℝ => x + t • v
  have hg (t : ℝ) : HasDerivAt g v t :=
    (hasDerivAt_id t).smul_const v |>.const_add x |>.congr_deriv (one_smul ℝ v)
  have hg0 : g 0 = x := by simp [g]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (g t) := by
    apply ((hg 0).continuousAt.tendsto).eventually
    rw [hg0]
    exact hf.eventually (by simp)
  have heq : deriv (f ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ f (g t) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hg t)).deriv
  change deriv (deriv (f ∘ g)) 0 = _
  rw [heq.deriv_eq, iteratedFDeriv_two_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdfg : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (g 0) :=
    hg0 ▸ hdf.hasFDerivAt
  have hcomp := hdfg.comp_hasDerivAt (0 : ℝ) (hg 0)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp).deriv

private lemma laplacian_nonpos [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : (Δ f) x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  let v := stdOrthonormalBasis ℝ E i
  let g := fun t : ℝ => x + t • v
  have hg0 : g 0 = x := by simp [g]
  have hg : ContinuousAt g 0 := by fun_prop
  have h : IsLocalMax f (g 0) := hg0 ▸ hm
  exact (line_second v hf) ▸ second_deriv_nonpos (h.comp_continuous hg)
    (hf.continuousAt.comp_of_eq hg hg0)

private lemma poly_second (a b c : ℝ) :
    deriv (deriv (fun t : ℝ => a + b * t + c * t ^ 2)) 0 = 2 * c := by
  have h (t : ℝ) :
      HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) (b + (2 * c) * t) t := by
    have H := (((hasDerivAt_id t).const_mul b).const_add a).add
       (((hasDerivAt_id t).pow 2).const_mul c)
    convert H using 1 <;> try rfl
    simp only [id_eq]
    ring
  have h' : deriv (fun t : ℝ => a + b * t + c * t ^ 2) =
      fun t => b + (2 * c) * t := funext fun t => (h t).deriv
  rw [h']
  simp

private lemma laplacian_norm_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (Δ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2)) x = 2 * (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have h (i : Fin n) :
      iteratedFDeriv ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2)
        x ![b i, b i] = 2 := by
    rw [← line_second (b i) (contDiff_norm_sq ℝ).contDiffAt]
    convert poly_second (‖x‖ ^ 2) (2 * inner ℝ x (b i)) 1 using 1
    · congr 2
      funext t
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, b.norm_eq_one,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    · norm_num
  simp [h, mul_comm]

private lemma bound_one_side (n : ℕ) (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Continuous u)
    (hzero : ∀ x ∉ Ω, u x = 0) (hsmooth : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, -1 ≤ (Δ u) x)
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hboundary : ∀ x ∈ sphere 0 R, u x ≤ C * R ^ 2) :
    ∀ x ∈ closedBall 0 R, u x ≤ C * R ^ 2 + R ^ 2 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let q := fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2
  let v := fun z => u z + (1 / (n : ℝ)) • q z
  have hcq : Continuous q := (contDiff_norm_sq ℝ (n := 2)).continuous
  have hv : Continuous v := hu.add (show Continuous ((1 / (n : ℝ)) • q) from
    hcq.const_smul (1 / (n : ℝ)))
  have hball : (closedBall 0 R : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn hball hv.continuousOn
  have vm (z : EuclideanSpace ℝ (Fin n)) : v z = u z + ‖z‖ ^ 2 / (n : ℝ) := by
    simp [v, q, div_eq_mul_inv, mul_comm]
  have hnorm : ‖m‖ ≤ R := by simpa using hm
  have hq : ‖m‖ ^ 2 / (n : ℝ) ≤ R ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [norm_nonneg m]) hn'.le
  have hmv : v m ≤ C * R ^ 2 + R ^ 2 / (n : ℝ) := by
    by_cases hms : ‖m‖ = R
    · rw [vm]
      exact add_le_add (hboundary m (by simpa using hms)) hq
    by_cases hmΩ : m ∈ Ω
    · exfalso
      have hmB : m ∈ ball 0 R := by simpa using lt_of_le_of_ne hnorm hms
      have hnB : closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∈ 𝓝 m :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hmB) ball_subset_closedBall
      have hu' := hsmooth.contDiffAt (hΩ.mem_nhds hmΩ)
      have hq' : ContDiffAt ℝ 2 q m := (contDiff_norm_sq ℝ).contDiffAt
      have hcq' : ContDiffAt ℝ 2 ((1 / (n : ℝ)) • q) m := hq'.const_smul (1 / (n : ℝ))
      have hv' : ContDiffAt ℝ 2 v m := hu'.add hcq'
      have hnonpos := laplacian_nonpos hv' (hmax.isLocalMax hnB)
      change (Δ (u + (1 / (n : ℝ)) • q)) m ≤ 0 at hnonpos
      rw [hu'.laplacian_add hcq', InnerProductSpace.laplacian_smul _ hq'] at hnonpos
      change (Δ u) m + (1 / (n : ℝ)) * (Δ q) m ≤ 0 at hnonpos
      rw [laplacian_norm_sq] at hnonpos
      have heq : (1 / (n : ℝ)) * (2 * (n : ℝ)) = 2 := by field_simp
      rw [heq] at hnonpos
      linarith [hΔ m hmΩ]
    · rw [vm, hzero m hmΩ, zero_add]
      linarith [mul_nonneg hC (sq_nonneg R)]
  intro x hx
  have hvmx := hmax hx
  change v x ≤ v m at hvmx
  rw [vm] at hvmx
  linarith [div_nonneg (sq_nonneg ‖x‖) hn'.le]

theorem OMA.solution : type_of% @OMA.S_mo_501827.main := by
  intro n hn Ω hΩ u hu hzero hsmooth hΔ R C hR hC hboundary
  have hpos := bound_one_side n hn Ω hΩ u hu hzero hsmooth
    (fun x hx => (hΔ x hx).ge) R C hR hC
    (fun x hx => (le_abs_self (u x)).trans (hboundary x hx))
  have hneg := bound_one_side n hn Ω hΩ (-u) hu.neg
    (fun x hx => by simp [hzero x hx]) hsmooth.neg
    (fun x hx => by rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, hΔ x hx]; norm_num)
    R C hR hC (fun x hx => (neg_le_abs (u x)).trans (hboundary x hx))
  intro x hx
  exact abs_le.mpr ⟨by simpa using neg_le_neg (hneg x hx), hpos x hx⟩
