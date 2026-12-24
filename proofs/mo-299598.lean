import OMAStatements.S_mo_299598
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For a finite subgroup, a compression of a direct sum of copies of an operator
gives a normal completely positive contraction into the finite group algebra.
On the right regular commutant it cuts off the Fourier coefficients outside
that subgroup. The limit of the recursive convex combinations fixes the whole
commutant. Finitary permutations give scalar center, and transpositions moving
out to infinity rule out every nonzero minimal projection.
-/

open OMA.S_mo_299598
open Filter ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProductSpace Topology BigOperators

namespace OMA.S_mo_299598.Counterexample

noncomputable section

open Classical

private abbrev L2 (I : Type*) := lp (fun _ : I => ℂ) 2

private def basisVec {I : Type*} (i : I) : L2 I := lp.single 2 i 1

private theorem inner_basis {I : Type*} (i : I) (x : L2 I) :
    ⟪basisVec i, x⟫_ℂ = x i := by simp [basisVec, lp.inner_single_left]

private theorem norm_basis {I : Type*} (i : I) : ‖basisVec i‖ = 1 := by
  simp [basisVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private theorem op_ext_basis {I K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {A B : L2 I →L[ℂ] K} (h : ∀ i, A (basisVec i) = B (basisVec i)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change A (lp.single 2 i z) = B (lp.single 2 i z)
  have hsz : lp.single 2 i z = z • basisVec i := by
    rw [basisVec, ← lp.single_smul]
    simp
  rw [hsz, map_smul, map_smul, h i]

private theorem l2_summable {I K : Type*} [NormedAddCommGroup K]
    (x : lp (fun _ : I => K) 2) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    x.property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem l2_norm_sq {I K : Type*} [NormedAddCommGroup K]
    (x : lp (fun _ : I => K) 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private def onFibers {I K U : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (A : K →L[ℂ] U) :
    lp (fun _ : I => K) 2 →L[ℂ] lp (fun _ : I => U) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun i => A (x i), by
          apply memℓp_gen
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ ((l2_summable x).mul_left (‖A‖ ^ 2))
          intro i
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x i)) _⟩
      map_add' := fun x y => by ext i; exact map_add A (x i) (y i)
      map_smul' := fun c x => by ext i; exact map_smul A c (x i) }
    ‖A‖ (by
      intro x
      apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [mul_pow, l2_norm_sq x, ← tsum_mul_left, l2_norm_sq]
      apply (l2_summable _).tsum_le_tsum _ ((l2_summable x).mul_left (‖A‖ ^ 2))
      intro i
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x i)) _)

@[simp] private theorem onFibers_apply {I K U : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (A : K →L[ℂ] U)
    (x : lp (fun _ : I => K) 2) (i : I) : onFibers A x i = A (x i) := rfl

private theorem norm_onFibers {I K U : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (A : K →L[ℂ] U) :
    ‖onFibers (I := I) A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private def reindex {I J : Type*} (e : I ≃ J) : L2 I ≃ₗᵢ[ℂ] L2 J where
  toFun x := ⟨fun j => x (e.symm j), memℓp_gen <| e.symm.summable_iff.mpr <|
    x.property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)⟩
  invFun x := ⟨fun i => x (e i), memℓp_gen <| e.summable_iff.mpr <|
    x.property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)⟩
  left_inv x := by ext i; exact congrArg x (e.symm_apply_apply i)
  right_inv x := by ext j; exact congrArg x (e.apply_symm_apply j)
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    · rw [l2_norm_sq, l2_norm_sq]
      exact (e.symm.tsum_eq (fun i => ‖x i‖ ^ 2)).le
    · rw [l2_norm_sq, l2_norm_sq]
      exact (e.symm.tsum_eq (fun i => ‖x i‖ ^ 2)).ge

@[simp] private theorem reindex_apply {I J : Type*} (e : I ≃ J) (x : L2 I) (j : J) :
    reindex e x j = x (e.symm j) := rfl

@[simp] private theorem reindex_basis {I J : Type*} (e : I ≃ J) (i : I) :
    reindex e (basisVec i) = basisVec (e i) := by
  ext j
  simp only [reindex_apply, basisVec, lp.single_apply, Function.update_apply]
  by_cases hj : j = e i
  · subst j; simp
  · have h : e.symm j ≠ i := fun h => hj (by simpa using congrArg e h)
    simp [hj, h]

variable {G : Type*} [Group G]

private def lambda (g : G) : Operators (L2 G) :=
  (reindex (Equiv.mulLeft g)).toLinearIsometry.toContinuousLinearMap

private def rho (g : G) : Operators (L2 G) :=
  (reindex (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap

@[simp] private theorem lambda_apply (g : G) (x : L2 G) (j : G) :
    lambda g x j = x (g⁻¹ * j) := rfl

@[simp] private theorem rho_apply (g : G) (x : L2 G) (j : G) :
    rho g x j = x (j * g⁻¹) := rfl

@[simp] private theorem lambda_basis (g h : G) : lambda g (basisVec h) = basisVec (g * h) :=
  reindex_basis _ _

@[simp] private theorem rho_basis (g h : G) : rho g (basisVec h) = basisVec (h * g) :=
  reindex_basis _ _

@[simp] private theorem lambda_one : lambda (1 : G) = 1 := by
  apply op_ext_basis
  simp

private theorem lambda_mul (g h : G) : lambda (g * h) = lambda g * lambda h := by
  apply op_ext_basis
  simp [mul_assoc]

private theorem lambda_rho_commute (g h : G) : Commute (lambda g) (rho h) := by
  apply op_ext_basis
  simp [mul_assoc]

private theorem star_lambda (g : G) : star (lambda g) = lambda g⁻¹ := by
  rw [star_eq_adjoint]
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  have h := (reindex (Equiv.mulLeft g)).inner_map_map (lambda g⁻¹ x) y
  change ⟪lambda g (lambda g⁻¹ x), lambda g y⟫_ℂ = _ at h
  have hx : lambda g (lambda g⁻¹ x) = x := by
    ext i; simp [mul_assoc]
  rw [hx] at h
  exact h.symm

private theorem star_rho (g : G) : star (rho g) = rho g⁻¹ := by
  rw [star_eq_adjoint]
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  have h := (reindex (Equiv.mulRight g)).inner_map_map (rho g⁻¹ x) y
  have hx : (reindex (Equiv.mulRight g)) (rho g⁻¹ x) = x := by
    ext i; simp [mul_assoc]
  rw [hx] at h
  exact h.symm


private abbrev Fibers (G : Type*) := lp (fun _ : G => L2 G) 2

private def insertFiber (f : G) : L2 G →L[ℂ] Fibers G :=
  onFibers (lp.singleContinuousLinearMap ℂ (fun _ : G => ℂ) 2 f) ∘L lambda f⁻¹

private theorem insertFiber_basis (f g : G) :
    insertFiber f (basisVec g) = lp.single 2 (f⁻¹ * g) (basisVec f) := by
  ext i j
  simp only [insertFiber, comp_apply, onFibers_apply, lambda_basis,
    lp.singleContinuousLinearMap_apply, basisVec, lp.single_apply]
  by_cases hi : i = f⁻¹ * g
  · subst i; simp
  · have hj : f * i ≠ g := fun h => hi ((eq_inv_mul_iff_mul_eq).mpr h)
    simp [hi, hj]

private theorem onFibers_single {I K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : K →L[ℂ] K) (i : I) (x : K) :
    onFibers A (lp.single 2 i x) = lp.single 2 i (A x) := by
  ext j
  by_cases h : j = i <;> simp [lp.single_apply, Function.update, h]

private theorem insert_sandwich (A : Operators (L2 G)) (f k : G) :
    (insertFiber f).adjoint ∘L onFibers A ∘L insertFiber k =
      (A (basisVec k) f) • lambda (f * k⁻¹) := by
  apply op_ext_basis
  intro h
  ext g
  rw [← inner_basis]
  simp only [comp_apply, adjoint_inner_right, insertFiber_basis, onFibers_single,
    smul_apply, inner_smul_right, lambda_basis]
  rw [lp.inner_single_left]
  have he : f⁻¹ * g = k⁻¹ * h ↔ g = f * k⁻¹ * h := by
    simp [← mul_assoc, inv_mul_eq_iff_eq_mul, mul_assoc]
  by_cases hg : g = f * k⁻¹ * h
  · rw [he.mpr hg]
    subst g
    simp [basisVec, lp.inner_single_left, mul_assoc]
  · simp [lp.single_apply, hg, he.not.mpr hg, basisVec]

private def fiberSum (F : Subgroup G) [Fintype F] : L2 G →L[ℂ] Fibers G :=
  ∑ f : F, insertFiber (f : G)

private theorem sum_sandwich (F : Subgroup G) [Fintype F] (A : Operators (L2 G)) :
    (fiberSum F).adjoint ∘L onFibers A ∘L fiberSum F =
      ∑ f : F, ∑ k : F, (A (basisVec (k : G)) f) • lambda ((f : G) * (k : G)⁻¹) := by
  simp only [fiberSum, map_sum, finsetSum_comp, comp_finsetSum, insert_sandwich]
  exact Finset.sum_comm

private theorem fiberSum_norm_sq (F : Subgroup G) [Fintype F] :
    ‖fiberSum F‖ ^ 2 = (Fintype.card F : ℝ) := by
  have h : (fiberSum F).adjoint ∘L onFibers (1 : Operators (L2 G)) ∘L fiberSum F =
      (Fintype.card F : ℂ) • (1 : Operators (L2 G)) := by
    rw [sum_sandwich]
    have key : ∀ f k : F, basisVec (k : G) f = if f = k then 1 else 0 := by
      intro f k
      by_cases h : f = k
      · subst k; simp [basisVec]
      · have h' : (f : G) ≠ (k : G) := (fun h' => h (Subtype.ext h'))
        simp [basisVec, lp.single_apply_ne _ _ _ h', h]
    simp [key, ite_smul, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
  have hId : onFibers (I := G) (1 : Operators (L2 G)) = 1 := by
    ext x j
    rfl
  rw [hId] at h
  change (fiberSum F).adjoint ∘L fiberSum F = _ at h
  rw [pow_two, ← norm_adjoint_comp_self, h, norm_smul]
  have hnt : Nontrivial (L2 G) := nontrivial_of_ne (basisVec (1 : G)) 0 (by
    intro he; have := congrArg norm he; simpa [norm_basis] using this)
  simp

private def average (F : Subgroup G) [Fintype F] :
    Operators (L2 G) →L[ℂ] Operators (L2 G) :=
  LinearMap.mkContinuous
    { toFun := fun A => (Fintype.card F : ℂ)⁻¹ •
        ((fiberSum F).adjoint ∘L onFibers A ∘L fiberSum F)
      map_add' := fun A B => by
        simp only [sum_sandwich, add_apply, lp.coeFn_add, Pi.add_apply,
          add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c A => by
        simp only [sum_sandwich, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          mul_smul, Finset.smul_sum]
        simp [smul_comm c ((Fintype.card F : ℂ)⁻¹)] }
    1 (by
      intro A
      change ‖(Fintype.card F : ℂ)⁻¹ •
        ((fiberSum F).adjoint ∘L onFibers A ∘L fiberSum F)‖ ≤ 1 * ‖A‖
      have hc : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [norm_smul, norm_inv, Complex.norm_natCast, one_mul]
      calc
        _ ≤ (Fintype.card F : ℝ)⁻¹ * (‖fiberSum F‖ * (‖A‖ * ‖fiberSum F‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (opNorm_comp_le _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (norm_onFibers _) (norm_nonneg _)
        _ = ‖A‖ := by
          rw [show ‖fiberSum F‖ * (‖A‖ * ‖fiberSum F‖) = ‖fiberSum F‖ ^ 2 * ‖A‖ by ring,
            fiberSum_norm_sq, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])

private theorem average_formula (F : Subgroup G) [Fintype F] (A : Operators (L2 G)) :
    average F A = (Fintype.card F : ℂ)⁻¹ •
      ∑ f : F, ∑ k : F, (A (basisVec (k : G)) f) • lambda ((f : G) * (k : G)⁻¹) := by
  change (Fintype.card F : ℂ)⁻¹ • ((fiberSum F).adjoint ∘L onFibers A ∘L fiberSum F) = _
  rw [sum_sandwich]

private theorem norm_average (F : Subgroup G) [Fintype F] : ‖average F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private theorem matrixPositive_onFibers {I K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {k : ℕ}
    {A : Fin k → Fin k → Operators K} (hA : MatrixPositive A)
    (x : Fin k → lp (fun _ : I => K) 2) :
    0 ≤ ∑ i, ∑ j, ⟪x i, onFibers (A i j) (x j)⟫_ℂ := by
  simp only [lp.inner_eq_tsum, onFibers_apply]
  have hs (i j : Fin k) : Summable (fun a : I => ⟪x i a, A i j (x j a)⟫_ℂ) :=
    lp.summable_inner (x i) (onFibers (A i j) (x j))
  simp_rw [← Summable.tsum_finsetSum (fun j _ => hs _ j)]
  rw [← Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hs i j))]
  exact tsum_nonneg fun a => hA (fun i => x i a)

private theorem cp_average (F : Subgroup G) [Fintype F] : CP (average F) := by
  intro k A hA x
  have h := matrixPositive_onFibers hA (fun i => fiberSum F (x i))
  have he (i j : Fin k) : ⟪x i, average F (A i j) (x j)⟫_ℂ =
      (Fintype.card F : ℂ)⁻¹ * ⟪fiberSum F (x i), onFibers (A i j) (fiberSum F (x j))⟫_ℂ := by
    change ⟪x i, ((Fintype.card F : ℂ)⁻¹ • (_ ∘L onFibers (A i j) ∘L _)) (x j)⟫_ℂ = _
    simp only [smul_apply, inner_smul_right, comp_apply, adjoint_inner_right]
  simp only [he, ← Finset.mul_sum]
  exact mul_nonneg (by apply inv_nonneg.mpr; exact_mod_cast Nat.zero_le _) h


section Normality

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def paired (x y : lp (fun _ : ℕ => K) 2) : Operators K →ₗ[ℂ] ℂ where
  toFun A := ⟪x, onFibers A y⟫_ℂ
  map_add' A B := by
    rw [← inner_add_right]
    congr 1
  map_smul' c A := by
    change ⟪x, onFibers (c • A) y⟫_ℂ = c * ⟪x, onFibers A y⟫_ℂ
    rw [← inner_smul_right]
    congr 1

private theorem normal_iff_continuous_paired (L : Operators K →L[ℂ] Operators K) :
    Normal L ↔ ∀ x y : lp (fun _ : ℕ => K) 2,
      Continuous[ultraweakTopology, inferInstance] (fun A => paired x y (L A)) := by
  rw [Normal]
  unfold ultraweakTopology at *
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
  constructor
  · intro h x y
    simpa only [paired, LinearMap.coe_mk, AddHom.coe_mk, lp.inner_eq_tsum,
      onFibers_apply] using h x y (l2_summable x) (l2_summable y)
  · intro h x y hx hy
    let x' : lp (fun _ : ℕ => K) 2 := ⟨x, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hx)⟩
    let y' : lp (fun _ : ℕ => K) 2 := ⟨y, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hy)⟩
    simpa only [paired, LinearMap.coe_mk, AddHom.coe_mk, lp.inner_eq_tsum,
      onFibers_apply] using h x' y'

private theorem continuous_coefficient (x y : K) :
    Continuous[ultraweakTopology, inferInstance] (fun A : Operators K => ⟪x, A y⟫_ℂ) := by
  let f := lp.single (E := fun _ : ℕ => K) 2 0 x
  let g := lp.single (E := fun _ : ℕ => K) 2 0 y
  have hh : Continuous[ultraweakTopology, inferInstance]
      (fun A : Operators K => ∑' i, ⟪f i, A (g i)⟫_ℂ) := by
    apply continuous_le_dom (t₂ := ultraweakTopology)
      (t₁ := TopologicalSpace.induced (fun A : Operators K => ∑' i, ⟪f i, A (g i)⟫_ℂ) _)
    · unfold ultraweakTopology
      exact (iInf_le _ (f : ℕ → K)).trans ((iInf_le _ (g : ℕ → K)).trans
        ((iInf_le _ (l2_summable f)).trans (iInf_le _ (l2_summable g))))
    · exact continuous_induced_dom
  convert hh using 1
  funext A
  rw [tsum_eq_single 0]
  · simp [f, g]
  · intro i hi
    simp [f, hi]

private theorem normal_zero : Normal (0 : Operators K →L[ℂ] Operators K) := by
  rw [normal_iff_continuous_paired]
  intro x y
  letI : TopologicalSpace (Operators K) := ultraweakTopology
  simpa only [zero_apply, map_zero] using
    (continuous_const : Continuous (fun _ : Operators K => (0 : ℂ)))

private theorem normal_add {A B : Operators K →L[ℂ] Operators K}
    (hA : Normal A) (hB : Normal B) : Normal (A + B) := by
  rw [normal_iff_continuous_paired] at *
  intro x y
  letI : TopologicalSpace (Operators K) := ultraweakTopology
  simpa only [add_apply, map_add, Pi.add_apply] using (hA x y).fun_add (hB x y)

private theorem normal_smul {A : Operators K →L[ℂ] Operators K}
    (c : ℂ) (hA : Normal A) : Normal (c • A) := by
  rw [normal_iff_continuous_paired] at *
  intro x y
  letI : TopologicalSpace (Operators K) := ultraweakTopology
  simpa only [smul_apply, map_smul, smul_eq_mul, Pi.mul_apply] using continuous_const.fun_mul (hA x y)

end Normality

private theorem normal_average (F : Subgroup G) [Fintype F] : Normal (average F) := by
  rw [normal_iff_continuous_paired]
  intro x y
  letI : TopologicalSpace (Operators (L2 G)) := ultraweakTopology
  simp only [average_formula, map_smul, map_sum, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum _ (fun f _ =>
    continuous_finsetSum _ (fun k _ => ?_)))
  simpa only [Pi.mul_apply, inner_basis] using
    (continuous_coefficient (basisVec (f : G)) (basisVec (k : G))).fun_mul
      (continuous_const : Continuous (fun _ : Operators (L2 G) =>
        paired x y (lambda ((f : G) * (k : G)⁻¹))))

private def level (F : Subgroup G) : Submodule ℂ (Operators (L2 G)) :=
  Submodule.span ℂ (Set.range fun f : F => lambda (f : G))

private theorem level_mono {F K : Subgroup G} (h : F ≤ K) : level F ≤ level K := by
  apply Submodule.span_mono
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f, h f.property⟩, rfl⟩

private theorem average_mem_level (F : Subgroup G) [Fintype F] (A : Operators (L2 G)) :
    average F A ∈ level F := by
  rw [average_formula]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro f _
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨f * k⁻¹, rfl⟩

private def rightCommutant (G : Type*) [Group G] : VonNeumannAlgebra (L2 G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (rho (G := G)))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer ((StarSubalgebra.centralizer ℂ
      (Set.range (rho (G := G)))) : Set (Operators (L2 G)))) = _
    rw [StarSubalgebra.coe_centralizer]
    apply Set.centralizer_centralizer_centralizer

private theorem mem_rightCommutant {A : Operators (L2 G)} :
    A ∈ rightCommutant G ↔ ∀ g : G, Commute A (rho g) := by
  change A ∈ StarSubalgebra.centralizer ℂ _ ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h _ ⟨g, rfl⟩).1.symm
  · intro h
    rintro _ ⟨g, rfl⟩
    exact ⟨(h g).symm, by rw [star_rho]; exact (h g⁻¹).symm⟩

private theorem lambda_mem_rightCommutant (g : G) : lambda g ∈ rightCommutant G :=
  mem_rightCommutant.mpr (lambda_rho_commute g)

private theorem level_le_rightCommutant (F : Subgroup G) :
    ∀ A ∈ level F, A ∈ rightCommutant G := by
  change level F ≤ (rightCommutant G).toStarSubalgebra.toSubmodule
  rw [level, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact lambda_mem_rightCommutant (f : G)

private theorem apply_basis_of_mem {A : Operators (L2 G)} (hA : A ∈ rightCommutant G) (h : G) :
    A (basisVec h) = rho h (A (basisVec 1)) := by
  have hc := congrArg (fun T : Operators (L2 G) => T (basisVec 1))
    (mem_rightCommutant.mp hA h).eq
  simpa only [ContinuousLinearMap.mul_apply, rho_basis, one_mul] using hc

private theorem vacuum_separating {A B : Operators (L2 G)} (ha : A ∈ rightCommutant G)
    (hb : B ∈ rightCommutant G) (hh : A (basisVec 1) = B (basisVec 1)) : A = B := by
  apply op_ext_basis
  intro g
  rw [apply_basis_of_mem ha, apply_basis_of_mem hb, hh]

private theorem average_coeff (F : Subgroup G) [Fintype F] {A : Operators (L2 G)}
    (hA : A ∈ rightCommutant G) (g : G) :
    average F A (basisVec 1) g = if g ∈ F then A (basisVec 1) g else 0 := by
  rw [average_formula]
  simp only [smul_apply, sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_sum, Finset.sum_apply, lambda_basis, mul_one]
  have h (f k : F) : A (basisVec (k : G)) f * basisVec ((f : G) * (k : G)⁻¹) g =
      if (f : G) * (k : G)⁻¹ = g then A (basisVec 1) g else 0 := by
    rw [apply_basis_of_mem hA, rho_apply]
    by_cases hh : (f : G) * (k : G)⁻¹ = g
    · simp [hh, basisVec]
    · simp [hh, basisVec, lp.single_apply_ne _ _ _ (Ne.symm hh)]
  simp only [h]
  rw [Finset.sum_comm]
  split_ifs with hg
  · have he (k : F) : (∑ f : F, if (f : G) * (k : G)⁻¹ = g then A (basisVec 1) g else 0) =
        A (basisVec 1) g := by
      have hf (f : F) : (f : G) * (k : G)⁻¹ = g ↔ f = ⟨g * k, F.mul_mem hg k.property⟩ := by
        rw [mul_inv_eq_iff_eq_mul]
        exact ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
      simp [hf]
    rw [Finset.sum_congr rfl (fun k _ => he k)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · have he (f k : F) : (f : G) * (k : G)⁻¹ ≠ g :=
      fun e => hg (e ▸ F.mul_mem f.property (F.inv_mem k.property))
    simp [he]

private theorem average_fixes_level {F K : Subgroup G} [Fintype K] (hFK : F ≤ K)
    {A : Operators (L2 G)} (hA : A ∈ level F) : average K A = A := by
  let p : Submodule ℂ (Operators (L2 G)) := LinearMap.ker
    ((average K : Operators (L2 G) →ₗ[ℂ] Operators (L2 G)) - LinearMap.id)
  have h : level F ≤ p := Submodule.span_le.mpr (by
    rintro _ ⟨f, rfl⟩
    change average K (lambda (f : G)) - lambda (f : G) = 0
    rw [sub_eq_zero]
    have hm := lambda_mem_rightCommutant (f : G)
    apply vacuum_separating (level_le_rightCommutant K _ (average_mem_level K _)) hm
    ext g
    rw [average_coeff K hm, lambda_basis, mul_one]
    split_ifs with hg
    · rfl
    · have hne : g ≠ (f : G) := fun h => hg (h ▸ hFK f.property)
      exact (lp.single_apply_ne (E := fun _ : G => ℂ) 2 (f : G) 1 hne).symm)
  exact sub_eq_zero.mp (h hA)


section Resolvents

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private abbrev OperatorMap (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  Operators K →L[ℂ] Operators K

private theorem cp_zero : CP (0 : OperatorMap K) := by
  intro n A _ x
  simp

private theorem cp_one : CP (1 : OperatorMap K) := by
  intro n A hA
  exact hA

private theorem cp_add {A B : OperatorMap K} (hA : CP A) (hB : CP B) : CP (A + B) := by
  intro n M hM x
  simpa only [add_apply, inner_add_right, Finset.sum_add_distrib] using
    add_nonneg (hA n M hM x) (hB n M hM x)

private theorem cp_mul {A B : OperatorMap K} (hA : CP A) (hB : CP B) : CP (A * B) :=
  fun n M hM => hA n _ (hB n M hM)

private theorem cp_smul {A : OperatorMap K} (c : ℂ) (hc : 0 ≤ c) (hA : CP A) :
    CP (c • A) := by
  intro n M hM x
  simpa only [smul_apply, inner_smul_right, Finset.mul_sum] using
    mul_nonneg hc (hA n M hM x)

private theorem cp_finset_sum {I : Type*} (s : Finset I) (A : I → OperatorMap K)
    (h : ∀ i ∈ s, CP (A i)) : CP (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cp_zero
  | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact cp_add (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem cp_of_tendsto {I : Type*} {U : Filter I} [U.NeBot]
    {A : I → OperatorMap K} {B : OperatorMap K}
    (h : Tendsto A U (𝓝 B)) (hA : ∀ᶠ i in U, CP (A i)) : CP B := by
  intro n M hM x
  have hc : IsClosed {z : ℂ | 0 ≤ z} := by
    simp only [Complex.nonneg_iff, Set.setOf_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  have hcontinuous : Continuous (fun T : OperatorMap K => ∑ i, ∑ j, ⟪x i, T (M i j) (x j)⟫_ℂ) := by
    apply continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
    exact ((innerSL ℂ (x i)).continuous.comp
      ((ContinuousLinearMap.apply ℂ K (x j)).continuous.comp
        (ContinuousLinearMap.apply ℂ (Operators K) (M i j)).continuous))
  exact hc.mem_of_tendsto (hcontinuous.continuousAt.tendsto.comp h)
    (hA.mono (fun i hi => hi n M hM x))

set_option maxHeartbeats 500000 in
private theorem cp_resolvent {A : OperatorMap K} (hA : CP A) (h : ‖A‖ < 1) :
    CP (resolvent A) := by
  have hs : Summable (fun n : ℕ => A ^ n) := summable_geometric_of_norm_lt_one (x := A) h
  have hpow (j : ℕ) : CP (A ^ j) := by
    induction j with
    | zero => simpa using (cp_one (K := K))
    | succ j ih => simpa only [pow_succ] using cp_mul ih hA
  exact cp_of_tendsto hs.hasSum (Eventually.of_forall fun s => cp_finset_sum s _ (fun j _ => hpow j))

private theorem resolvent_mul_sub {A : OperatorMap K} (h : ‖A‖ < 1) :
    resolvent A * (1 - A) = 1 := geom_series_mul_neg A h

private theorem sub_mul_resolvent {A : OperatorMap K} (h : ‖A‖ < 1) :
    (1 - A) * resolvent A = 1 :=
  mul_neg_geom_series A h

/-- The next finite-group average fixes the previous map's range.
This identity expresses the resolvent difference as a positive scalar
multiple of a composition of completely positive maps. -/
private theorem resolvent_increment {A B E : OperatorMap K} {a b : ℂ}
    (ha : ‖A‖ < 1) (hb : ‖B‖ < 1) (hs : a + b = 1)
    (hB : B = a • A + b • E) (hE : E * A = A) :
    resolvent B - resolvent A = b • (resolvent B * E) := by
  have hQ : resolvent A = 1 + A * resolvent A := by
    have h := sub_mul_resolvent ha
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
    exact h
  have hEQ : E * resolvent A = E + A * resolvent A := by
    nth_rw 1 [hQ]
    rw [mul_add, mul_one, ← mul_assoc, hE]
  have hsmul_left (c : ℂ) (X Y : OperatorMap K) : (c • X) * Y = c • (X * Y) := by
    ext T v
    rfl
  have hsmul_right (c : ℂ) (X Y : OperatorMap K) : X * (c • Y) = c • (X * Y) := by
    apply ContinuousLinearMap.ext
    intro T
    exact map_smul X c (Y T)
  have h : (1 - B) * resolvent A = 1 - b • E := by
    rw [sub_mul, one_mul, hB, add_mul, hsmul_left, hsmul_left, hEQ, smul_add]
    nth_rw 1 [hQ]
    have hscale : a • (A * resolvent A) + b • (A * resolvent A) =
        A * resolvent A := by
      calc
        _ = (a + b) • (A * resolvent A) := (add_smul a b _).symm
        _ = _ := by rw [hs, one_smul]
    rw [show a • (A * resolvent A) + (b • E + b • (A * resolvent A)) =
      b • E + (a • (A * resolvent A) + b • (A * resolvent A)) by abel, hscale]
    abel
  have he := congrArg (fun T => resolvent B * T) h
  rw [← mul_assoc, resolvent_mul_sub hb, one_mul, mul_sub, mul_one, hsmul_right] at he
  rw [he]
  abel

end Resolvents

section Sequence

variable (F : ℕ → Subgroup G) [∀ n, Fintype (F n)]

private def weight (n : ℕ) : ℝ := 1 / (n + 2)

private theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  rw [weight, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def approximant : ℕ → OperatorMap (L2 G)
  | 0 => 0
  | n + 1 =>
      (weight n : ℂ) • approximant n + ((1 - weight n : ℝ) : ℂ) • average (F (n + 1))

private theorem norm_approximant (n : ℕ) : ‖approximant F n‖ < 1 := by
  induction n with
  | zero =>
      change ‖(0 : OperatorMap (L2 G))‖ < 1
      have hz : ‖(0 : OperatorMap (L2 G))‖ = 0 := ContinuousLinearMap.opNorm_zero
      rw [hz]
      norm_num
  | succ n ih =>
      simp only [approximant]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans_lt ?_
      refine (add_le_add (opNorm_smul_le _ _) (opNorm_smul_le _ _)).trans_lt ?_
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (weight_pos n), abs_of_nonneg (sub_nonneg.mpr (weight_le_one n))]
      have hbound : ‖average (F (n + 1))‖ ≤ 1 := norm_average (F (n + 1))
      have hscale := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr (weight_le_one n))
      calc
        _ ≤ weight n * ‖approximant F n‖ + (1 - weight n) * 1 :=
          add_le_add (le_refl (weight n * ‖approximant F n‖)) hscale
        _ < 1 := by nlinarith [mul_pos (weight_pos n) (sub_pos.mpr ih)]

private theorem cp_approximant (n : ℕ) : CP (approximant F n) := by
  induction n with
  | zero => exact cp_zero
  | succ n ih =>
      exact cp_add (cp_smul _ (Complex.zero_le_real.mpr (weight_pos n).le) ih)
        (cp_smul _ (Complex.zero_le_real.mpr (sub_nonneg.mpr (weight_le_one n))) (cp_average _))

private theorem normal_approximant (n : ℕ) : Normal (approximant F n) := by
  induction n with
  | zero => exact normal_zero
  | succ n ih => exact normal_add (normal_smul _ ih) (normal_smul _ (normal_average _))

variable (hF : Monotone F)

include hF

private theorem approximant_mem (n : ℕ) (A : Operators (L2 G)) :
    approximant F n A ∈ level (F n) := by
  induction n with
  | zero => exact (level (F 0)).zero_mem
  | succ n ih =>
      simp only [approximant, add_apply, smul_apply]
      exact (level _).add_mem ((level _).smul_mem _ (level_mono (hF n.le_succ) ih))
        ((level _).smul_mem _ (average_mem_level _ A))

private theorem cp_adjacent_resolvents (n : ℕ) :
    CP (resolvent (approximant F (n + 1)) - resolvent (approximant F n)) := by
  have hE : average (F (n + 1)) * approximant F n = approximant F n := by
    apply ContinuousLinearMap.ext
    intro A
    exact average_fixes_level (hF n.le_succ) (approximant_mem F hF n A)
  rw [resolvent_increment (norm_approximant F n) (norm_approximant F (n + 1))
    (a := (weight n : ℂ)) (b := ((1 - weight n : ℝ) : ℂ)) (by push_cast; ring) rfl hE]
  exact cp_smul _ (Complex.zero_le_real.mpr (sub_nonneg.mpr (weight_le_one n)))
    (cp_mul (cp_resolvent (cp_approximant F _) (norm_approximant F _)) (cp_average _))

private theorem cp_increasing_resolvents {m n : ℕ} (hmn : m ≤ n) :
    CP (resolvent (approximant F n) - resolvent (approximant F m)) := by
  induction n, hmn using Nat.le_induction with
  | base => simpa using (cp_zero (K := L2 G))
  | succ n _ ih =>
      have h := cp_add (cp_adjacent_resolvents F hF n) ih
      convert h using 1
      abel

omit hF in
private theorem norm_approximant_sub_average (n : ℕ) :
    ‖approximant F (n + 1) - average (F (n + 1))‖ ≤ 2 * weight n := by
  have h : approximant F (n + 1) - average (F (n + 1)) =
      (weight n : ℂ) • (approximant F n - average (F (n + 1))) := by
    simp only [approximant, Complex.ofReal_sub, Complex.ofReal_one]
    module
  rw [h]
  refine (opNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos n)]
  have hab : ‖approximant F n - average (F (n + 1))‖ ≤
      ‖approximant F n‖ + ‖average (F (n + 1))‖ := by
    exact norm_sub_le (E := OperatorMap (L2 G)) _ _
  calc
    _ ≤ weight n * (‖approximant F n‖ + ‖average (F (n + 1))‖) :=
      mul_le_mul_of_nonneg_left hab (weight_pos n).le
    _ ≤ _ := by
      have hb := add_le_add (norm_approximant F n).le (norm_average (F (n + 1)))
      nlinarith [mul_nonneg (weight_pos n).le (sub_nonneg.mpr hb)]

omit hF in
private theorem weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa [Function.comp_def, Nat.cast_add, add_assoc, ← one_add_one_eq_two] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht

omit hF in
private theorem approximant_sub_average_tendsto :
    Tendsto (fun n => approximant F n - average (F n)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (tendsto_zero_iff_norm_tendsto_zero (f := fun n =>
    approximant F (n + 1) - average (F (n + 1)))).mpr ?_
  exact squeeze_zero (fun n => norm_nonneg _) (norm_approximant_sub_average F)
    (by simpa using tendsto_const_nhds.mul weight_tendsto (a := (2 : ℝ)))

private theorem norm_fix_eventually (m : ℕ) (A : Operators (L2 G)) :
    Tendsto (fun n => approximant F n (approximant F m A)) atTop
      (𝓝 (approximant F m A)) := by
  let B := approximant F m A
  have hh : ∀ᶠ n in atTop, average (F n) B = B :=
    (eventually_ge_atTop m).mono (fun n hn =>
      average_fixes_level (hF hn) (approximant_mem F hF m A))
  have ht := ((ContinuousLinearMap.apply ℂ (Operators (L2 G)) B).continuous.tendsto 0).comp
    (approximant_sub_average_tendsto F)
  apply tendsto_sub_nhds_zero_iff.mp
  apply (show Tendsto (fun n => (approximant F n - average (F n)) B) atTop (𝓝 0) by
    simpa [Function.comp_def] using ht).congr'
  exact hh.mono (fun n hn => by simp [sub_apply, hn, B])

end Sequence


section FinitaryPermutations
universe u

private def fixedOutside (n : ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∀ i, n ≤ i → g i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb i hi := by
    change a (b i) = i
    rw [hb i hi, ha i hi]
  inv_mem' {a} ha i hi := a.injective (by simpa using (ha i hi).symm)

private def finitary : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∃ n, g ∈ fixedOutside n}
  one_mem' := ⟨0, (fixedOutside 0).one_mem⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨na, ha⟩ := ha
    obtain ⟨nb, hb⟩ := hb
    refine ⟨max na nb, (fixedOutside _).mul_mem ?_ ?_⟩
    · exact fun i hi => ha i ((le_max_left _ _).trans hi)
    · exact fun i hi => hb i ((le_max_right _ _).trans hi)
  inv_mem' {a} ha := by
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, (fixedOutside n).inv_mem hn⟩

private abbrev PermFinite := ULift.{u} ↥finitary

private def asPerm : PermFinite →* Equiv.Perm ℕ where
  toFun g := g.down
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem asPerm_injective : Function.Injective asPerm.{u} :=
  fun _ _ h => ULift.ext _ _ (Subtype.ext h)

private def finiteLevel (n : ℕ) : Subgroup PermFinite :=
  (fixedOutside n).comap asPerm

private theorem monotone_finiteLevel : Monotone finiteLevel.{u} :=
  fun _ _ h _ hg i hi => hg i (h.trans hi)

private theorem finiteLevel_exhausts (g : PermFinite) : ∃ n, g ∈ finiteLevel n :=
  g.down.property

private theorem finiteLevel_finite (n : ℕ) : Finite (finiteLevel.{u} n) := by
  have bound (p : finiteLevel n) (i : Fin n) : asPerm p.val i < n := by
    by_contra! h
    have hh := p.property _ h
    have he : asPerm p.val i = i := (asPerm p.val).injective hh
    exact (not_le_of_gt i.isLt) (he ▸ h)
  apply Finite.of_injective (fun (p : finiteLevel n) (i : Fin n) => (⟨asPerm p.val i, bound p i⟩ : Fin n))
  intro a b h
  apply Subtype.ext
  apply asPerm_injective
  ext i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · exact (a.property i (le_of_not_gt hi)).trans (b.property i (le_of_not_gt hi)).symm

private instance instFiniteLevel (n : ℕ) : Fintype (finiteLevel.{u} n) :=
  letI : Finite (finiteLevel.{u} n) := finiteLevel_finite n
  Fintype.ofFinite _

private def swapInGroup (i j : ℕ) : PermFinite :=
  ⟨⟨Equiv.swap i j, ⟨max i j + 1, by
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩⟩⟩

private theorem perm_infinite_conjugates (g : PermFinite) (hg : g ≠ 1) :
    ∃ f : ℕ → PermFinite, Function.Injective f ∧ ∀ i, ∃ h : PermFinite, f i = h * g * h⁻¹ := by
  obtain ⟨x, hx⟩ : ∃ x, asPerm g x ≠ x := by
    by_contra! hh
    apply hg
    apply asPerm_injective
    ext x
    exact hh x
  let y := asPerm g x
  let b := max x y + 1
  let s : ℕ → PermFinite := fun i => swapInGroup y (b + i)
  refine ⟨fun i => s i * g * (s i)⁻¹, ?_, fun i => ⟨s i, rfl⟩⟩
  have hval (i : ℕ) : asPerm (s i * g * (s i)⁻¹) x = b + i := by
    change (Equiv.swap y (b + i)) (asPerm g ((Equiv.swap y (b + i)).symm x)) = _
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (by dsimp [b]; omega)]
    exact Equiv.swap_apply_left _ _
  intro i j hij
  have hh := congrArg (fun v : PermFinite => asPerm v x) hij
  rw [hval, hval] at hh
  omega

private def tailSwap (n : ℕ) : PermFinite :=
  swapInGroup (2 * n) (2 * n + 1)

private theorem tailSwap_injective : Function.Injective tailSwap.{u} := by
  intro i j h
  by_contra hij
  have hh := congrArg (fun g : PermFinite => asPerm g (2 * i)) h
  change Equiv.swap (2 * i) (2 * i + 1) (2 * i) =
    Equiv.swap (2 * j) (2 * j + 1) (2 * i) at hh
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hh
  omega

private theorem tailSwap_commutes (g : PermFinite) : ∀ᶠ n in atTop, Commute g (tailSwap n) := by
  obtain ⟨N, hN⟩ := finiteLevel_exhausts g
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₁ := hN (2 * n) (by omega)
  have h₂ := hN (2 * n + 1) (by omega)
  apply asPerm_injective
  change asPerm g * Equiv.swap (2 * n) (2 * n + 1) =
    Equiv.swap (2 * n) (2 * n + 1) * asPerm g
  ext k
  change (asPerm g) (Equiv.swap (2 * n) (2 * n + 1) k) =
    Equiv.swap (2 * n) (2 * n + 1) ((asPerm g) k)
  by_cases hk₁ : k = 2 * n
  · subst k
    rw [Equiv.swap_apply_left, h₁, h₂, Equiv.swap_apply_left]
  by_cases hk₂ : k = 2 * n + 1
  · subst k
    rw [Equiv.swap_apply_right, h₁, h₂, Equiv.swap_apply_right]
  have hk₁' : (asPerm g) k ≠ 2 * n := fun hh =>
    hk₁ ((asPerm g).injective (hh.trans h₁.symm))
  have hk₂' : (asPerm g) k ≠ 2 * n + 1 := fun hh =>
    hk₂ ((asPerm g).injective (hh.trans h₂.symm))
  rw [Equiv.swap_apply_of_ne_of_ne hk₁ hk₂, Equiv.swap_apply_of_ne_of_ne hk₁' hk₂']

end FinitaryPermutations

private theorem coord_tends_to_zero {I : Type*} (v : L2 I) {f : ℕ → I}
    (hf : Function.Injective f) : Tendsto (fun n => v (f n)) atTop (𝓝 0) := by
  have hs := (l2_summable v).comp_injective hf
  have ht := hs.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg] using
    (Real.continuous_sqrt.tendsto 0).comp ht

private theorem rightCommutant_factor
    (hG : ∀ g : G, g ≠ 1 → ∃ f : ℕ → G, Function.Injective f ∧ ∀ i, ∃ h : G, f i = h * g * h⁻¹) :
    IsFactor (rightCommutant G) := by
  constructor
  · intro h
    have hh := congrArg (fun T : Operators (L2 G) => ‖T (basisVec (1 : G))‖) h
    simpa [norm_basis] using hh
  · intro A hA hcentral
    let v := A (basisVec 1)
    have he (s : G) : rho s v = lambda s v := by
      have ht := congrArg (fun T : Operators (L2 G) => T (basisVec 1))
        (hcentral _ (lambda_mem_rightCommutant s)).eq
      simpa [v, mul_apply_eq_comp, apply_basis_of_mem hA s] using ht
    have hv (g : G) (hg : g ≠ 1) : v g = 0 := by
      obtain ⟨f, hf, hfg⟩ := hG g hg
      have hc (n : ℕ) : v (f n) = v g := by
        obtain ⟨s, hs⟩ := hfg n
        rw [hs]
        simpa [mul_assoc] using congrArg (fun x : L2 G => x (s * g)) (he s)
      exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (hc n).symm)) (coord_tends_to_zero v hf)
    refine ⟨v 1, vacuum_separating hA ((rightCommutant G).toStarSubalgebra.smul_mem (one_mem _) _) ?_⟩
    ext g
    by_cases hg : g = 1
    · subst g; simp [v, basisVec]
    · change v g = v 1 * basisVec (1 : G) g
      rw [hv g hg, basisVec, lp.single_apply_ne _ _ _ hg, mul_zero]

private theorem lambda_norm_apply (g : G) (v : L2 G) : ‖lambda g v‖ = ‖v‖ :=
  (reindex (Equiv.mulLeft g)).norm_map v

private theorem rho_norm_apply (g : G) (v : L2 G) : ‖rho g v‖ = ‖v‖ :=
  (reindex (Equiv.mulRight g)).norm_map v

private theorem left_right_asymptotic {s : ℕ → G}
    (hs : ∀ g, ∀ᶠ n in atTop, Commute g (s n)) (v : L2 G) :
    Tendsto (fun n => lambda (s n) v - rho (s n) v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v
  have hclose := Metric.tendsto_nhds.mp hsum (ε / 2) (half_pos hε)
  obtain ⟨t, ht⟩ := hclose.exists
  let w := ∑ i ∈ t, lp.single 2 i (v i)
  have hw : ‖v - w‖ < ε / 2 := by
    rw [← norm_sub_rev]
    simpa [dist_eq_norm, w] using ht
  have he : ∀ᶠ n in atTop, ∀ i ∈ t, Commute i (s n) :=
    (Filter.eventually_all_finset t).mpr (fun i _ => hs i)
  filter_upwards [he] with n hn
  have h₀ : lambda (s n) w = rho (s n) w := by
    simp only [w, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_one (v i), ← smul_eq_mul, lp.single_smul]
    simp only [basisVec, map_smul]
    change (v i) • lambda (s n) (basisVec i) = (v i) • rho (s n) (basisVec i)
    rw [lambda_basis, rho_basis, (hn i hi).eq]
  rw [dist_zero_right, show lambda (s n) v - rho (s n) v =
      lambda (s n) (v - w) - rho (s n) (v - w) by simp [map_sub, h₀]]
  exact (norm_sub_le _ _).trans_lt (by rw [lambda_norm_apply, rho_norm_apply]; linarith)

private theorem rightCommutant_no_minimal {s : ℕ → G} (hs : Function.Injective s)
    (hcomm : ∀ g, ∀ᶠ n in atTop, Commute g (s n)) :
    ¬ HasMinimalProjection (rightCommutant G) := by
  rintro ⟨p, hp, hp₀, hpP, hminimal⟩
  let v := p (basisVec 1)
  have hv : v ≠ 0 := by
    intro h
    exact hp₀ (vacuum_separating hp (zero_mem _) (by simpa using h))
  obtain ⟨g, hg⟩ : ∃ g, v g ≠ 0 := by
    by_contra! h
    exact hv (by ext a; exact h a)
  choose c hc using fun n => hminimal (lambda (s n)) (lambda_mem_rightCommutant (s n))
  have hcv (n : ℕ) : c n • v = p (lambda (s n) v) := by
    have h := congrArg (fun T : Operators (L2 G) => T (basisVec 1)) (hc n)
    exact h.symm
  have hvp : p v = v := congrArg (fun T : Operators (L2 G) => T (basisVec 1)) hpP.isIdempotentElem.eq
  have hd (n : ℕ) : c n • v - rho (s n) v = p (lambda (s n) v - rho (s n) v) := by
    have h := congrArg (fun T : Operators (L2 G) => T v) (mem_rightCommutant.mp hp (s n)).eq
    change p (rho (s n) v) = rho (s n) (p v) at h
    rw [hvp] at h
    rw [map_sub, hcv, h]
  have ht : Tendsto (fun n => c n • v - rho (s n) v) atTop (𝓝 0) := by
    simp only [hd]
    simpa [Function.comp_def] using (p.continuous.tendsto 0).comp (left_right_asymptotic hcomm v)
  have hvcoord : Tendsto (fun n => rho (s n) v g) atTop (𝓝 0) :=
    coord_tends_to_zero v (fun i j h => hs (by simpa using h))
  have hct : Tendsto (fun n => c n * v g) atTop (𝓝 0) := by
    have huv : Tendsto (fun n => (c n • v - rho (s n) v) g) atTop (𝓝 0) := by
      simpa [inner_basis, Function.comp_def] using ((innerSL ℂ (basisVec g)).continuous.tendsto 0).comp ht
    have h := huv.add hvcoord
    change Tendsto (fun n => c n * v g - rho (s n) v g + rho (s n) v g) atTop (𝓝 (0 + 0)) at h
    simpa only [sub_add_cancel, zero_add] using h
  have hc₀ : Tendsto c atTop (𝓝 0) := by
    simpa [mul_assoc, mul_inv_cancel₀ hg] using hct.mul_const (v g)⁻¹
  have hρ : Tendsto (fun n => rho (s n) v) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hc₀.smul (tendsto_const_nhds (x := v))).sub ht
  have hn := hρ.norm
  simp_rw [rho_norm_apply, norm_zero] at hn
  exact hv (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hn))


section WeakLimits

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem exists_weak_limit (U : Ultrafilter ℕ) (v : ℕ → K) (r : ℝ)
    (hv : ∀ n, ‖v n‖ ≤ r) :
    ∃ w, ‖w‖ ≤ r ∧ ∀ x : K, Tendsto (fun n => ⟪x, v n⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪x, w⟫_ℂ) := by
  let f : ℕ → WeakDual ℂ K := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ K (v n))
  have hf : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ K) r := by
    intro n
    simpa [f, Metric.mem_closedBall, dist_zero_right] using hv n
  obtain ⟨z, hz, hlim⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ K) r).ultrafilter_le_nhds'
      (U.map f) (by
        change {n | f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall
          (0 : StrongDual ℂ K) r} ∈ (U : Filter ℕ)
        exact Eventually.of_forall hf)
  refine ⟨(InnerProductSpace.toDual ℂ K).symm (WeakDual.toStrongDual z), ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hz
  · intro x
    have hh := (WeakDual.eval_continuous x).continuousAt.tendsto.comp
      (show Tendsto f (U : Filter ℕ) (𝓝 z) from hlim)
    have hg := Complex.continuous_conj.continuousAt.tendsto.comp hh
    have he : ⟪(InnerProductSpace.toDual ℂ K).symm (WeakDual.toStrongDual z), x⟫_ℂ = z x :=
      InnerProductSpace.toDual_symm_apply
    have he' := congrArg (starRingEnd ℂ) he
    rw [inner_conj_symm] at he'
    rw [he']
    simpa [Function.comp_def, f, InnerProductSpace.toDual_apply_apply, inner_conj_symm] using hg

private theorem weak_limit_map (U : Ultrafilter ℕ) (L : ℕ → OperatorMap K)
    (hL : ∀ n, ‖L n‖ ≤ 1) :
    ∃ P : OperatorMap K, ∀ A x y,
      Tendsto (fun n => ⟪x, L n A y⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪x, P A y⟫_ℂ) := by
  have bound (A : Operators K) (y : K) (n : ℕ) : ‖L n A y‖ ≤ ‖A‖ * ‖y‖ :=
    (L n A).le_of_opNorm_le (by simpa using (L n).le_of_opNorm_le (hL n) A) y
  choose V hV hlim using fun (A : Operators K) (y : K) =>
    exists_weak_limit U (fun n => L n A y) (‖A‖ * ‖y‖) (bound A y)
  let P₀ (A : Operators K) : Operators K :=
    LinearMap.mkContinuous
      { toFun := V A
        map_add' := fun x y => by
          apply ext_inner_left ℂ
          intro z
          exact tendsto_nhds_unique
            (by simpa only [map_add, inner_add_right] using hlim A (x + y) z)
            (by simpa only [inner_add_right] using (hlim A x z).add (hlim A y z))
        map_smul' := fun c y => by
          apply ext_inner_left ℂ
          intro z
          exact tendsto_nhds_unique
            (by simpa only [map_smul, inner_smul_right] using hlim A (c • y) z)
            (by simpa only [inner_smul_right, RingHom.id_apply] using (hlim A y z).const_mul c) }
      ‖A‖ (hV A)
  have hP₀ (A : Operators K) (y : K) : P₀ A y = V A y := rfl
  let P : OperatorMap K :=
    LinearMap.mkContinuous
      { toFun := P₀
        map_add' := fun A B => by
          apply ContinuousLinearMap.ext
          intro y
          apply ext_inner_left ℂ
          intro z
          exact tendsto_nhds_unique
            (by simpa only [map_add, add_apply, inner_add_right, hP₀] using hlim (A + B) y z)
            (by simpa only [hP₀, add_apply, inner_add_right] using (hlim A y z).add (hlim B y z))
        map_smul' := fun c A => by
          apply ContinuousLinearMap.ext
          intro y
          apply ext_inner_left ℂ
          intro z
          exact tendsto_nhds_unique
            (by simpa only [map_smul, smul_apply, inner_smul_right, hP₀] using hlim (c • A) y z)
            (by simpa only [hP₀, smul_apply, inner_smul_right, RingHom.id_apply] using (hlim A y z).const_mul c) }
      1 (fun A => by simpa using (opNorm_le_bound (P₀ A) (norm_nonneg _) (hV A)))
  exact ⟨P, fun A x y => hlim A y x⟩

end WeakLimits

private theorem cluster_range (F : ℕ → Subgroup G) [∀ n, Fintype (F n)]
    (hF : Monotone F) (hexhaust : ∀ g, ∃ n, g ∈ F n) :
    ∃ P, PointwiseWeakCluster (approximant F) P ∧ Set.range P = (rightCommutant G : Set _) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨P, hP⟩ := weak_limit_map U (approximant F) (fun n => (norm_approximant F n).le)
  have hlim (A : Operators (L2 G)) (g h : G) :
      Tendsto (fun n => approximant F n A (basisVec h) g) (U : Filter ℕ)
        (𝓝 (P A (basisVec h) g)) := by
    simpa [inner_basis] using hP A (basisVec g) (basisVec h)
  refine ⟨P, ⟨U, inferInstance, hU, hP⟩, ?_⟩
  have hinto (A : Operators (L2 G)) : P A ∈ rightCommutant G := by
    have he (g h : G) : P A (basisVec h) g = P A (basisVec 1) (g * h⁻¹) := by
      apply tendsto_nhds_unique (hlim A g h)
      apply (hlim A (g * h⁻¹) 1).congr
      intro n
      simp [apply_basis_of_mem (level_le_rightCommutant _ _ (approximant_mem F hF n A)) h]
    apply mem_rightCommutant.mpr
    intro h
    apply op_ext_basis
    intro g
    ext i
    simp only [mul_apply_eq_comp, Function.comp_apply, rho_basis, rho_apply]
    rw [he i (g * h), he (i * h⁻¹) g]
    simp [mul_assoc]
  ext A
  constructor
  · rintro ⟨A, rfl⟩
    exact hinto A
  · intro hA
    refine ⟨A, vacuum_separating (hinto A) hA ?_⟩
    ext g
    apply tendsto_nhds_unique (hlim A g 1)
    have hdiff : Tendsto (fun n => ((approximant F n - average (F n)) A) (basisVec 1) g)
        (U : Filter ℕ) (𝓝 0) := by
      have hc := (innerSL ℂ (basisVec g)).continuous.comp
        ((ContinuousLinearMap.apply ℂ (L2 G) (basisVec 1)).continuous.comp
          (ContinuousLinearMap.apply ℂ (Operators (L2 G)) A).continuous)
      simpa [Function.comp_def, inner_basis] using
        (hc.tendsto 0).comp ((approximant_sub_average_tendsto F).mono_left hU)
    have hcoeff : ∀ᶠ n in (U : Filter ℕ), average (F n) A (basisVec 1) g = A (basisVec 1) g := by
      obtain ⟨m, hm⟩ := hexhaust g
      apply hU
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [average_coeff _ hA, if_pos (hF hn hm)]
    have hsum := hdiff.add ((tendsto_const_nhds (x := A (basisVec 1) g)).congr' (hcoeff.mono fun _ h => h.symm))
    simpa [sub_apply, lp.coeFn_sub, Pi.sub_apply] using hsum

private theorem notMain.{u} : ¬ (type_of% @OMA.S_mo_299598.main.{u}) := by
  intro h
  let F := finiteLevel.{u}
  have hF : Monotone F := monotone_finiteLevel
  obtain ⟨P, hP, hrange⟩ := cluster_range F hF finiteLevel_exhausts
  apply rightCommutant_no_minimal (G := PermFinite.{u}) tailSwap_injective tailSwap_commutes
  apply h (L2 (PermFinite.{u})) (approximant F) P (rightCommutant PermFinite)
  · intro n
    exact ⟨normal_approximant F n, cp_approximant F n, norm_approximant F n⟩
  · intro m A x
    exact ((ContinuousLinearMap.apply ℂ _ x).continuous.tendsto _).comp (norm_fix_eventually F hF m A)
  · exact fun m n hmn => cp_increasing_resolvents F hF hmn.le
  · exact hP
  · exact hrange
  · exact rightCommutant_factor perm_infinite_conjugates

end
end OMA.S_mo_299598.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299598.main) :=
  OMA.S_mo_299598.Counterexample.notMain
