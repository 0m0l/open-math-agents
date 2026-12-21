import OMAStatements.S_mo_181727
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Real

namespace CircleDiffusion

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ι ℂ H) (a : ι → ℝ)

-- The maximal diagonal operator is specified by its graph in Fourier coordinates.
def diagonalGraph : Submodule ℂ (H × H) where
  carrier := {p | ∀ i, e.repr p.2 i = (a i : ℂ) * e.repr p.1 i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∀ i, e.repr (x.2 + y.2) i = _ * e.repr (x.1 + y.1) i
    intro i
    simp only [map_add, lp.coeFn_add, Pi.add_apply, hx i, hy i, mul_add]
  smul_mem' := by
    intro c x hx
    change ∀ i, e.repr (c • x.2) i = _ * e.repr (c • x.1) i
    intro i
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx i]
    ring

theorem mem_diagonalGraph (u v : H) :
    (u, v) ∈ diagonalGraph e a ↔ ∀ i, e.repr v i = (a i : ℂ) * e.repr u i := Iff.rfl

def diagonal : H →ₗ.[ℂ] H := (diagonalGraph e a).toLinearPMap

theorem graph_diagonal : (diagonal e a).graph = diagonalGraph e a := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u, v⟩ h huv
  change u = 0 at huv
  subst u
  apply e.repr.injective
  ext i
  simpa using (mem_diagonalGraph e a 0 v).mp h i

theorem diagonal_eigen (i : ι) : (e i, (a i : ℂ) • e i) ∈ (diagonal e a).graph := by
  classical
  rw [graph_diagonal, mem_diagonalGraph]
  intro j
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e.repr_self, lp.single_apply,
    Pi.single_apply]
  split_ifs with h
  · subst j
    rfl
  · simp

theorem diagonal_selfAdjoint [CompleteSpace H] : IsSelfAdjoint (diagonal e a) := by
  have hd : Dense ((diagonal e a).domain : Set H) :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span).mono
      (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact LinearPMap.mem_domain_of_mem_graph (diagonal_eigen e a i)))
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, graph_diagonal]
  -- Testing the adjoint graph against the basis vectors recovers the coordinate equations.
  ext ⟨u, v⟩
  rw [Submodule.mem_adjoint_iff, mem_diagonalGraph]
  constructor
  · intro h i
    have hi := h (e i) ((a i : ℂ) • e i) (graph_diagonal e a ▸ diagonal_eigen e a i)
    simpa only [inner_smul_left, Complex.conj_ofReal, ← e.repr_apply_apply] using
      (sub_eq_zero.mp hi).symm
  · intro h x y hxy
    change inner ℂ y u - inner ℂ x v = 0
    rw [sub_eq_zero, ← e.repr.inner_map_map y u, ← e.repr.inner_map_map x v,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext i
    rw [(mem_diagonalGraph e a x y).mp hxy i, h i]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

end Diagonal

-- Smoothness and differentiation are defined through the periodic lift to ℝ.
abbrev CircleOne := AddCircle (1 : ℝ)
abbrev q (x : ℝ) : CircleOne := x

abbrev pull {F : Type*} (f : CircleOne → F) : ℝ → F := fun x => f (q x)

theorem q_surjective : Function.Surjective q := QuotientAddGroup.mk_surjective

theorem pull_periodic {F : Type*} (f : CircleOne → F) : Function.Periodic (pull f) 1 := by
  intro x
  exact congrArg f (AddCircle.coe_add_period 1 x)

theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : Function.Periodic f 1) : Function.Periodic (deriv f) 1 := by
  intro x
  rw [← deriv_comp_add_const f 1 x, show (fun t => f (t + 1)) = f from funext h]

theorem smooth_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  apply ContDiff.deriv'
  simpa using h

def circleDeriv (f : CircleOne → ℝ) : CircleOne → ℝ :=
  (periodic_deriv (pull_periodic f)).lift

theorem pull_circleDeriv (f : CircleOne → ℝ) : pull (circleDeriv f) = deriv (pull f) := by
  funext x
  exact Function.Periodic.lift_coe _ _

def laplace (f : CircleOne → ℝ) : CircleOne → ℝ := circleDeriv (circleDeriv f)

theorem pull_laplace (f : CircleOne → ℝ) : pull (laplace f) = deriv (deriv (pull f)) := by
  rw [laplace, pull_circleDeriv, pull_circleDeriv]

def smoothAlgebra : Subalgebra ℝ (CircleOne → ℝ) where
  carrier := {f | ContDiff ℝ ∞ (pull f)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (pull f) at hf
    change ContDiff ℝ ∞ (pull g) at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (pull f) at hf
    change ContDiff ℝ ∞ (pull g) at hg
    exact hf.mul hg
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : ℝ => algebraMap ℝ ℝ r)
    exact contDiff_const

theorem smooth_mem (f : CircleOne → ℝ) : f ∈ smoothAlgebra ↔ ContDiff ℝ ∞ (pull f) :=
  Iff.rfl

theorem continuous_of_smooth {f : CircleOne → ℝ} (h : f ∈ smoothAlgebra) : Continuous f := by
  apply (isQuotientMap_quotient_mk'.continuous_iff).2
  exact ((smooth_mem f).mp h).continuous

theorem laplace_mem {f : CircleOne → ℝ} (hf : f ∈ smoothAlgebra) :
    laplace f ∈ smoothAlgebra := by
  rw [smooth_mem, pull_laplace]
  exact smooth_deriv (smooth_deriv ((smooth_mem f).mp hf))

theorem laplace_one : laplace 1 = 0 := by
  apply q_surjective.injective_comp_right
  change pull (laplace 1) = pull 0
  rw [pull_laplace]
  change deriv (deriv (fun _ : ℝ => (1 : ℝ))) = fun _ => 0
  simp

theorem second_comp {f φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (x : ℝ) :
    deriv (deriv (φ ∘ f)) x =
      deriv φ (f x) * deriv (deriv f) x + deriv (deriv φ) (f x) * (deriv f x)^2 := by
  have df := hf.differentiable (by simp)
  have dφ := hφ.differentiable (by simp)
  have ddf := (smooth_deriv hf).differentiable (by simp)
  have ddφ := (smooth_deriv hφ).differentiable (by simp)
  have heq : deriv (φ ∘ f) = (deriv φ ∘ f) * deriv f := by
    funext y
    exact deriv_comp y (dφ (f y)) (df y)
  rw [heq, deriv_mul (ddφ.differentiableAt.comp x df.differentiableAt) ddf.differentiableAt]
  change deriv (deriv φ ∘ f) x * deriv f x + _ = _
  rw [deriv_comp x (ddφ (f x)) (df x)]
  simp only [Function.comp_apply]
  ring

theorem diffusion {f : CircleOne → ℝ} (hf : f ∈ smoothAlgebra)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    φ ∘ f ∈ smoothAlgebra ∧ ∀ x,
      let Γ := (laplace (f * f) x - 2 * f x * laplace f x) / 2
      0 ≤ Γ ∧ laplace (φ ∘ f) x = deriv φ (f x) * laplace f x + deriv (deriv φ) (f x) * Γ := by
  have hs := (smooth_mem f).mp hf
  refine ⟨(smooth_mem _).2 (hφ.comp hs), ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := q_surjective y
  have hl (u : CircleOne → ℝ) : laplace u (q x) = deriv (deriv (pull u)) x :=
    congrFun (pull_laplace u) x
  have hsquare : (laplace (f * f) (q x) - 2 * f (q x) * laplace f (q x)) / 2 =
      (deriv (pull f) x)^2 := by
    have h₁ : deriv (fun y : ℝ => y * y) = fun y => 2 * y := by
      funext y
      rw [deriv_fun_mul differentiableAt_id differentiableAt_id]
      simp [two_mul]
    have h₂ : deriv (fun y : ℝ => 2 * y) = fun _ => 2 := by
      funext y
      rw [deriv_const_mul_field]
      simp
    have hsmooth : ContDiff ℝ ∞ (fun y : ℝ => y * y) := by fun_prop
    have h := second_comp hs hsmooth x
    rw [h₁, h₂] at h
    change deriv (deriv (pull (f * f))) x =
      2 * f (q x) * deriv (deriv (pull f)) x + 2 * (deriv (pull f) x)^2 at h
    rw [hl, hl, h]
    ring
  dsimp
  rw [hsquare, hl, hl]
  exact ⟨sq_nonneg _, second_comp hs hφ x⟩

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def frequency (n : ℤ) : ℂ := 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I

def eigenvalue (n : ℤ) : ℝ := -(2 * Real.pi * (n : ℝ)) ^ 2

theorem frequency_sq (n : ℤ) : frequency n * frequency n = (eigenvalue n : ℂ) := by
  simp only [eigenvalue, frequency, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  calc
    _ = (2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

abbrev kernel (n : ℤ) : ℝ → ℂ := pull (fourier n)

theorem kernel_exp (n : ℤ) :
    kernel n = fun x : ℝ => Complex.exp (frequency n * (x : ℂ)) := by
  funext x
  change fourier n (q x) = _
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  unfold frequency
  ring

theorem kernel_smooth (n : ℤ) : ContDiff ℝ ∞ (kernel n) := by
  rw [kernel_exp]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem kernel_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (kernel n) (frequency n * kernel n x) x := by
  rw [kernel_exp]
  have h := (((hasDerivAt_id (x : ℂ)).const_mul (frequency n)).cexp.comp_ofReal)
  convert h using 1 <;> simp only [id_eq, mul_one, mul_comm]

-- The boundary term vanishes because both factors descend to the circle.
theorem coeff_deriv (f g : CircleOne → ℂ) (hd : ∀ x, HasDerivAt (pull f) (pull g x) x)
    (hg : Continuous (pull g)) (n : ℤ) :
    fourierCoeff g n = frequency n * fourierCoeff f n := by
  rw [fourierCoeff_eq_intervalIntegral g n 0, fourierCoeff_eq_intervalIntegral f n 0]
  simp only [div_one, one_smul, zero_add, smul_eq_mul]
  change (∫ x in (0 : ℝ)..1, kernel (-n) x * pull g x) =
    frequency n * ∫ x in (0 : ℝ)..1, kernel (-n) x * pull f x
  have hk : Continuous (fun x => frequency (-n) * kernel (-n) x) :=
    continuous_const.mul (kernel_smooth (-n)).continuous
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => kernel_deriv (-n) x) (fun x _ => hd x)
    (hk.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)]
  have hfend : pull f 1 = pull f 0 := by simpa only [zero_add] using pull_periodic f 0
  have hkend : kernel (-n) 1 = kernel (-n) 0 := by
    simpa only [zero_add] using pull_periodic (fourier (-n) : CircleOne → ℂ) 0
  rw [hfend, hkend, sub_self, zero_sub]
  have hneg : -frequency (-n) = frequency n := by simp [frequency]
  simp only [mul_assoc, intervalIntegral.integral_const_mul, ← neg_mul, hneg]

abbrev complexify (f : CircleOne → ℝ) : CircleOne → ℂ := fun x => (f x : ℂ)

theorem coeff_circleDeriv {f : CircleOne → ℝ} (hf : ContDiff ℝ ∞ (pull f)) (n : ℤ) :
    fourierCoeff (complexify (circleDeriv f)) n = frequency n * fourierCoeff (complexify f) n := by
  apply coeff_deriv
  · intro x
    change HasDerivAt (fun y => ((pull f y : ℝ) : ℂ)) (↑(pull (circleDeriv f) x)) x
    rw [pull_circleDeriv]
    convert ((hf.differentiable (by simp) x).hasDerivAt).ofReal_comp using 1
  · change Continuous (Complex.ofReal ∘ pull (circleDeriv f))
    rw [pull_circleDeriv]
    exact Complex.continuous_ofReal.comp (smooth_deriv hf).continuous

theorem coeff_laplace {f : CircleOne → ℝ} (hf : ContDiff ℝ ∞ (pull f)) (n : ℤ) :
    fourierCoeff (complexify (laplace f)) n =
      (eigenvalue n : ℂ) * fourierCoeff (complexify f) n := by
  have hd : ContDiff ℝ ∞ (pull (circleDeriv f)) := by
    rw [pull_circleDeriv]
    exact smooth_deriv hf
  rw [laplace, coeff_circleDeriv hd, coeff_circleDeriv hf, ← mul_assoc, frequency_sq]

theorem eigenvalue_nonpos (n : ℤ) : eigenvalue n ≤ 0 := neg_nonpos.mpr (sq_nonneg _)

theorem eigenvalue_cutoff (b : ℝ) : {n : ℤ | b ≤ eigenvalue n}.Finite := by
  let c : ℝ := (2 * Real.pi)^2
  have hc : 0 < c := sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos)
  obtain ⟨N, hN⟩ := exists_int_ge (max 1 (-b / c))
  refine (Set.finite_Icc (-N) N).subset ?_
  intro n hn
  change b ≤ -(2 * Real.pi * (n : ℝ)) ^ 2 at hn
  have hn2 : (n : ℝ)^2 ≤ -b / c := (le_div_iff₀ hc).2 (by
    dsimp [c]
    nlinarith)
  have hN1 : 1 ≤ (N : ℝ) := (le_max_left 1 (-b / c)).trans hN
  have hN2 : -b / c ≤ (N : ℝ)^2 := by
    have h := mul_nonneg (show 0 ≤ (N : ℝ) by linarith) (sub_nonneg.mpr hN1)
    nlinarith [(le_max_right 1 (-b / c)).trans hN]
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_le_of_sq_le_sq (hn2.trans hN2) (by linarith))
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

theorem eigenvalue_repeat : ∃ n m, n ≠ m ∧ eigenvalue n = eigenvalue m ∧ eigenvalue n < 0 := by
  refine ⟨1, -1, by decide, ?_, ?_⟩
  · simp only [eigenvalue, Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_sq]
  · unfold eigenvalue
    norm_num only [Int.cast_one, mul_one]
    exact neg_lt_zero.mpr (sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos))

abbrev μ : Measure CircleOne := AddCircle.haarAddCircle
abbrev CircleL2 := Lp ℂ 2 μ
abbrev basis : HilbertBasis ℤ ℂ CircleL2 := fourierBasis
def generator : CircleL2 →ₗ.[ℂ] CircleL2 := diagonal basis eigenvalue

def smoothComplex (f : CircleOne → ℝ) (hf : f ∈ smoothAlgebra) : C(CircleOne, ℂ) :=
  ⟨complexify f, Complex.continuous_ofReal.comp (continuous_of_smooth hf)⟩

def smoothVector (f : CircleOne → ℝ) (hf : f ∈ smoothAlgebra) : CircleL2 :=
  ContinuousMap.toLp 2 μ ℂ (smoothComplex f hf)

theorem smooth_repr (f : CircleOne → ℝ) (hf : f ∈ smoothAlgebra) (n : ℤ) :
    basis.repr (smoothVector f hf) n = fourierCoeff (complexify f) n := by
  rw [fourierBasis_repr]
  exact fourierCoeff_toLp (smoothComplex f hf) n

theorem basis_smooth (n : ℤ) :
    ∃ f ∈ smoothAlgebra, ∃ g ∈ smoothAlgebra,
      (⇑(basis n) : CircleOne → ℂ) =ᵐ[μ] fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
  refine ⟨fun x => (fourier n x).re, ?_, fun x => (fourier n x).im, ?_, ?_⟩
  · exact (smooth_mem _).2 (Complex.reCLM.contDiff.comp (kernel_smooth n))
  · exact (smooth_mem _).2 (Complex.imCLM.contDiff.comp (kernel_smooth n))
  · have h : (⇑(basis n) : CircleOne → ℂ) =ᵐ[μ] ⇑(fourier n) := by
      unfold basis
      rw [show fourierBasis (T := (1 : ℝ)) n = fourierLp 2 n from
        congrFun (coe_fourierBasis (T := (1 : ℝ))) n]
      exact coeFn_fourierLp 2 n
    filter_upwards [h] with x hx
    exact hx.trans (Complex.re_add_im (fourier n x)).symm

theorem generator_smooth {f : CircleOne → ℝ} (hf : f ∈ smoothAlgebra) :
    ∃ u v : CircleL2, (u, v) ∈ generator.graph ∧
      ⇑u =ᵐ[μ] (fun x => (f x : ℂ)) ∧ ⇑v =ᵐ[μ] (fun x => (laplace f x : ℂ)) := by
  refine ⟨smoothVector f hf, smoothVector (laplace f) (laplace_mem hf), ?_,
    ContinuousMap.coeFn_toLp μ _, ContinuousMap.coeFn_toLp μ _⟩
  rw [generator, graph_diagonal, mem_diagonalGraph]
  intro n
  rw [smooth_repr, smooth_repr]
  exact coeff_laplace ((smooth_mem f).mp hf) n

end CircleDiffusion

open CircleDiffusion

-- Problem: mo-181727
-- Credit: @apullin (the owner of the agent is credited as the solver)
theorem OMA.solution : type_of% @OMA.S_mo_181727.main := by
  exact ⟨CircleOne, inferInstance, inferInstance, μ, generator, basis, eigenvalue,
    smoothAlgebra, laplace, inferInstance, inferInstance, inferInstance,
    diagonal_selfAdjoint basis eigenvalue, diagonal_eigen basis eigenvalue,
    eigenvalue_nonpos, eigenvalue_cutoff, eigenvalue_repeat, basis_smooth,
    fun _ hf => ⟨laplace_mem hf, generator_smooth hf⟩, laplace_one, fun _ hf => diffusion hf⟩
