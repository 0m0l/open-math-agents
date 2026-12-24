import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
section Aux
theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf
theorem lipschitzOnWith_deriv_circleMap_smul {α : Type*} [PseudoEMetricSpace α]
    {t : Set α} {g : α → E} {θ b : ℝ} (hg : LipschitzOnWith ‖b‖₊ g t) :
    LipschitzOnWith ‖|R| * b‖₊ (fun x ↦ deriv (circleMap c R) θ • g x) t := by
  have := (lipschitzWith_smul (deriv (circleMap c R) θ)).comp_lipschitzOnWith hg
  refine this.weaken (le_of_eq ?_)
  ext
  simp [deriv_circleMap]
theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg R)
end Aux
theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end ParametricCircleIntegralBackport

theorem Multiset.coe_toFinset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (s.toFinset : Set α) = {a | a ∈ s} := by
  ext; simp

-- ==== EHP.BivariatePolynomial
section
open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt

end EHP
end

-- ==== EHP.Definitions
section
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/-- Exact algebraic description of the equality family. -/
def IsExtremalForm (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = extremalPolynomial n z₀ v

/-- Finite length must be proved separately; it is not an implicit convention. -/
def LengthFiniteness : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → length p < ⊤

/-- This definition records the open main inequality; it is not a proof. -/
def MainInequality : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    length p ≤ length (model n)

/-- This definition records the open equality classification. -/
def EqualityClassification : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (length p = length (model n) ↔ IsExtremalForm n p)

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
    IsExtremalForm n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [extremalPolynomial, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩

end EHP
end

-- ==== EHP.CriticalValues
section
open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}

/-- Multiplicities are not discarded in the proof: the derivative roots,
together with one copy of every distinct root, recover the entire root multiset. -/
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']

/-- If every critical point of a nonconstant monic polynomial is a zero,
then that polynomial is a power of a monic linear polynomial. -/
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- Algebraic classification of polynomials with one finite critical value.
For degree one the hypothesis is vacuous, and the conclusion still holds. -/
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)

end EHP
end

-- ==== EHP.Symmetries
section
open Polynomial
open scoped MeasureTheory

namespace EHP

theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]

/-- Rotations and translations of the source preserve geometric length. -/
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a

theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]

/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]

/-- Every monic linear polynomial has the model length. -/
theorem length_eq_model_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p = length (model 1) := by
  have hpoly : (model 1).comp (X + C (p.coeff 0 + 1)) = p := by
    rw [hp.eq_X_add_C hn]
    simp [model]
    ring
  rw [← hpoly]
  exact length_comp_translate (model 1) (p.coeff 0 + 1)

/-- The equality classification has no exceptional linear case. -/
theorem isExtremalForm_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : IsExtremalForm 1 p := by
  refine ⟨-(p.coeff 0 + 1), 1, by simp, ?_⟩
  rw [hp.eq_X_add_C hn]
  simp [extremalPolynomial]
  ring

/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv

theorem length_eq_model_of_isExtremalForm {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : IsExtremalForm n p) : length p = length (model n) := by
  rcases hp with ⟨z₀, v, hv, rfl⟩
  exact length_extremalPolynomial n hn z₀ v hv

theorem degree_one_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 1) :
    length p ≤ length (model 1) ∧
      (length p = length (model 1) ↔ IsExtremalForm 1 p) := by
  have h := length_eq_model_of_natDegree_one p hp hn
  exact ⟨h.le, ⟨fun _ => isExtremalForm_of_natDegree_one p hp hn, fun _ => h⟩⟩

end EHP
end

-- ==== EHP.Normalization
section
open Polynomial

namespace EHP

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))

/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring

end EHP
end

-- ==== EHP.AlgebraicReduction
section
open Polynomial

namespace EHP

/-- A global maximizer, with the admissible degree and leading coefficient
included in its definition. This predicate does not assert existence. -/
def IsMaximizer (n : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p

theorem isExtremalForm_of_single_unit_critical_value (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    IsExtremalForm p.natDegree p := by
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hn v hc
  refine ⟨z₀, -v, by simpa using hv, ?_⟩
  simpa [extremalPolynomial] using hz₀

theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀

/-- The exact algebraic last step of the length comparison. Its hypothesis
about a dominating polynomial is explicit and remains an analytic obligation. -/
theorem comparison_of_dominating_single_critical_value
    (n : ℕ) (hn : 0 < n) (p q : ℂ[X])
    (hq : q.Monic) (hqn : q.natDegree = n) (hdom : length p ≤ length q)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint q ζ → q.eval ζ = v) :
    length p ≤ length (model n) := by
  have hform := isExtremalForm_of_single_unit_critical_value q hq (by omega) v hv hc
  rw [hqn] at hform
  exact hdom.trans_eq (length_eq_model_of_isExtremalForm hn hform)

/-- A polynomial attaining the model length is a maximizer once the
global inequality has been established. The inequality is not assumed silently. -/
theorem isMaximizer_of_model_equality
    (hmain : MainInequality) (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hpn : p.natDegree = n) (heq : length p = length (model n)) :
    IsMaximizer n p := by
  refine ⟨hp, hpn, fun q hq hqn => ?_⟩
  rw [heq]
  exact hmain n q hn hq hqn

end EHP
end

-- ==== EHP.RootContinuity
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coefficient convergence in a fixed degree allows each root of the limit,
including a multiple root, to be approached by roots of the sequence.
No continuous labeling of all roots is assumed. -/
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero

/-- Evaluation is continuous when the coefficients and evaluation points
converge and all degrees are bounded by one fixed integer. -/
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)

/-- A monic normalization of the derivative, used only in positive degree. -/
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative

theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]

theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]

theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]

theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩

/-- The critical-value bound is sequentially closed in fixed monic degree;
multiple critical points are included. -/
theorem critical_value_bound_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℝ) (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ M := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto he.norm (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

/-- The contradiction limit in the compactness argument: a centered monic
limit with vanishing critical values must be the power map. -/
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit

end EHP
end

-- ==== EHP.CoefficientSpace
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a

theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]

theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]

theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const

theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff

theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]

theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]

/-- The coefficient-space set occurring in the critical compactness lemma. -/
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}

theorem isClosed_criticalBoundedCoefficients (n : ℕ) (hn : 0 < n) (M : ℝ) :
    IsClosed (criticalBoundedCoefficients n M) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a v hv hlim
  have hc : ∀ j, Tendsto (fun k => (monicFromCoefficients n (a k)).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  refine ⟨?_, ?_⟩
  · change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a k)).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using (hv k).1
    exact tendsto_nhds_unique (hc (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  · exact fun ζ hζ => critical_value_bound_of_coeff_tendsto
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a k))
      (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
      (fun k => monicFromCoefficients_monic n (a k))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hc M
      (fun k => (hv k).2) hζ

/-- A uniform nonzero critical-value bound on the normalized coefficient
sphere. This is the qualitative estimate needed for properness. -/
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv

end EHP
end

-- ==== EHP.LemniscateUniformBound
section
open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))

theorem norm_le_of_monic_eval_le_one (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖z‖ ≤ C₀ + 2 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + 1
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
  change ‖z‖ ≤ (C₀ + 1) + 1 at HR
  linarith

/-- A coefficient-convergent sequence of monic polynomials of one fixed
positive degree has all unit lemniscates in one fixed source disk. -/
theorem exists_uniform_lemniscate_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z, z ∈ lemniscate (P k) → ‖z‖ ≤ B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro k z hz
  apply norm_le_of_monic_eval_le_one (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
  · intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · exact le_of_eq hz

end EHP
end

-- ==== EHP.PolynomialSublevelBound
section
open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H

/-- A fixed bounded target disk has a common bounded inverse image for
the entire coefficient-convergent monic sequence and its limit. -/
theorem exists_uniform_sublevel_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hp : p.Monic) (hdp : p.natDegree = n)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ (∀ k z, ‖(P k).eval z‖ ≤ R → ‖z‖ < B) ∧
      ∀ z, ‖p.eval z‖ ≤ R → ‖z‖ < B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  have hlimit : ‖fun j : Fin n => p.coeff j‖ ≤ C₀ :=
    le_of_tendsto ha.norm (Eventually.of_forall (fun k => hbound (a k) ⟨k, rfl⟩))
  refine ⟨C₀ + R + 2, by linarith, ?_, ?_⟩
  · intro k z hz
    apply (norm_le_of_monic_eval_le (P k) (hP k) (by rw [hd k]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · intro z hz
    apply (norm_le_of_monic_eval_le p hp (by rw [hdp]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hdp] at hj
    exact (norm_le_pi_norm (fun j : Fin n => p.coeff j) ⟨j, hjn⟩).trans hlimit

end EHP
end

-- ==== EHP.HomogenizedPolynomial
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/-- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂

theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow

end EHP
end

-- ==== EHP.HomogenizedRootBounds
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩

/-- The inverse partial derivative is uniformly bounded on each compact
parameter subdisk. Nonvanishing is derived from the critical-value bound. -/
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)

end EHP
end

-- ==== EHP.Deformation.Picard
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z

theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)

theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring

end EHP
end

-- ==== EHP.Deformation.HolomorphicODE
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel

/-- Complex local existence is obtained from entire Picard iterates and
locally uniform convergence of both the functions and their derivatives. -/
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))

theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩

end EHP
end

-- ==== EHP.Deformation.ODEUniqueness
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))

theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H

theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0

end EHP
end

-- ==== EHP.Deformation.UniformExistence
section
open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H

theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩

end EHP
end

-- ==== EHP.Deformation.Continuation
section
open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'

theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H

/-- Uniform local existence extends a bounded solution on a disk by a
fixed positive amount. Agreement on overlaps follows from uniqueness. -/
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩

end EHP
end

-- ==== EHP.Deformation.GlobalExistence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k

/-- Boundedness on each compact parameter subdisk yields a solution on
the open unit disk. -/
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)

end EHP
end

-- ==== EHP.Deformation.LinearODE
section
namespace EHP

theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)

end EHP
end

-- ==== EHP.PolynomialImplicitFlow
section
open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/-- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]

theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))

theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz

/-- A bounded implicit root and reciprocal partial derivative extend
holomorphically throughout the disk. The bounds are hypotheses to be
verified from the particular polynomial, not added axioms. -/
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq

end EHP
end

-- ==== EHP.PolynomialImplicitUniqueness
section
open MvPolynomial Metric Set Filter
open scoped Topology

namespace EHP

def implicitRootState (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![z, g z, (bivariateEval (pderiv 1 P) z (g z))⁻¹]

theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt

theorem implicitRootState_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt (implicitRootState P g)
      (implicitPolynomialVectorField P (implicitRootState P g z)) z := by
  have hd := implicit_root_hasDerivAt P g b z hg heq hne
  have hQ := bivariateEval_hasDerivAt (pderiv 1 P) (fun t => t) g 1 _ z
    (hasDerivAt_id z) hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [implicitRootState, implicitPolynomialVectorField] using! hasDerivAt_id z
  · simpa [implicitRootState, implicitPolynomialVectorField] using hd
  · convert! hQ.inv hne using 1
    simp [implicitRootState, implicitPolynomialVectorField, mul_one, inv_pow, div_eq_mul_inv]
    ring

/-- Analytic branches over a connected parameter domain cannot collide
where the partial derivative in the root variable is nonzero. -/
theorem polynomial_implicit_root_unique (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hgP : ∀ z ∈ U, bivariateEval P z (g z) = b)
    (hhP : ∀ z ∈ U, bivariateEval P z (h z) = b)
    (hgQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (g z) ≠ 0)
    (hhQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (h z) ≠ 0)
    (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
  have H := holomorphic_ode_unique_at (implicitPolynomialVectorField P)
    (implicitPolynomialVectorField_analytic P) (implicitRootState P g) (implicitRootState P h)
    U hU hUc c hc
    (fun z hz => implicitRootState_hasDerivAt P g b z (hg z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
    (fun z hz => implicitRootState_hasDerivAt P h b z (hh z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
    (by simp only [implicitRootState, hgh])
  intro z hz
  exact congrArg (fun x : Fin 3 → ℂ => x 1) (H hz)

end EHP
end

-- ==== EHP.BasicGeometry
section
open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

def sublevel (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ < 1}

theorem frontier_sublevel_eq_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    frontier (sublevel p) = lemniscate p := by
  have he : sublevel p = p.eval ⁻¹' Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [sublevel]
  have hopen := (p.isOpenQuotientMap_eval hn.ne').isOpenMap
  rw [he, ← hopen.preimage_frontier_eq_frontier_preimage p.continuous
    (Metric.ball 0 1), frontier_ball (0 : ℂ) one_ne_zero]
  ext z
  simp [lemniscate]

theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]

theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous

theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)

/-- A direct Hausdorff measure upper bound on the unit circle. This proof
uses the Lipschitz circle parameterization, and does not assume an arclength identity. -/
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h

theorem length_X_lt_top : length (X : ℂ[X]) < ⊤ := by
  have hset : lemniscate (X : ℂ[X]) = Metric.sphere 0 1 := by
    ext z
    simp [lemniscate]
  unfold length
  rw [hset]
  exact lt_of_le_of_lt hausdorffMeasure_unitCircle_le ENNReal.ofReal_lt_top

theorem length_model_one_lt_top : length (model 1) < ⊤ := by
  have h : length (model 1) = length (X : ℂ[X]) := by
    simpa [model, sub_eq_add_neg] using length_comp_translate (X : ℂ[X]) (-1)
  rw [h]
  exact length_X_lt_top

theorem length_lt_top_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p < ⊤ := by
  rw [length_eq_model_of_natDegree_one p hp hn]
  exact length_model_one_lt_top

end EHP
end

-- ==== EHP.RegularLength
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)

/-- The Hausdorff length is finite when the unit circle contains no critical
value. The singular critical-level case is a separate proof obligation. -/
theorem length_lt_top_of_regular_level (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hregular : ∀ z ∈ lemniscate p, p.derivative.eval z ≠ 0) :
    length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro z hz
  have h := finiteAtFilter_preimage_of_nonzero_derivative p.eval z (p.derivative.eval z)
    (p.hasStrictDerivAt z) (hregular z hz) (Metric.sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
  rwa [← lemniscate_eq_preimage_sphere] at h

end EHP
end

-- ==== EHP.LocalPower
section
open Polynomial

namespace EHP

/-- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    all_goals first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he

end EHP
end

-- ==== EHP.ExteriorCoordinate
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)

theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]

theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, Complex.slitPlane])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])

theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, Complex.slitPlane]))
    (by simp [reverse_eval_zero p hp])

theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹

/-- The local coordinate converts the polynomial at infinity into a power.
This is an exact identity, not just a leading-term asymptotic. -/
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]

/-- A normalized analytic inverse in the reciprocal variable. It is
constructed by the inverse function theorem, without assuming an exterior
uniformization or a polynomial inverse branch. -/
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn

/-- The analytic multiplier of the normalized inverse near infinity.
The coefficient of its linear term is retained explicitly. -/
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]

/-- Centering removes the constant term of the exterior inverse. This
analytic remainder identity implies f(w)=w+O(1/w) near infinity. -/
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0

end EHP
end

-- ==== EHP.ExteriorDiskMultiplier
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩

theorem homogenizedPolynomial_homogeneous (p : ℂ[X]) (s t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) (s * t) (s * y) =
      s ^ p.natDegree * bivariateEval (homogenizedPolynomial p) t y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  calc
    p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
        s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjn]

/-- The n branches determined at infinity stay distinct throughout the
exterior disk; this rules out a hidden sheet-multiplicity assumption. -/
theorem exterior_multiplier_rotated_branch_eq (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
    (he : g t = ω * g (t / ω)) : ω = 1 := by
  have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
  have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
  let h : ℂ → ℂ := fun z => ω * g (z / ω)
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
      analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hdiv z hz)).comp
      (f := fun z : ℂ => z / ω) (x := z) hd)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      bivariateEval (homogenizedPolynomial p) z (h z) = 1 := by
    have H := homogenizedPolynomial_homogeneous p ω (z / ω) (g (z / ω))
    have hez : ω * (z / ω) = z := by field_simp
    rw [hez, hω, hg _ (hdiv z hz), one_mul] at H
    exact H
  have H := polynomial_implicit_root_unique (homogenizedPolynomial p) g h 1
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (g z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (h z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
    t (by simpa only [mem_ball, dist_zero_right] using ht) he
  have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
  simpa only [h, hg0, zero_div, mul_one] using H0.symm

end EHP
end

-- ==== EHP.ExteriorGerm
section
open Polynomial Filter Metric Asymptotics
open scoped Topology

namespace EHP

def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹

theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))

theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring

theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0 < R ∧ Set.InjOn (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)

/-- Both asymptotic estimates are uniform in direction; the filter is the
complement of bounded subsets of the complex plane. -/
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (Filter.Eventually.of_forall fun w => mul_one _))

/-- An actual centered inverse near infinity, with the derivative error
needed to integrate the unbounded ends of an inverse line. -/
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0 < R ∧ Set.InjOn f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw

end EHP
end

-- ==== EHP.RegularFibers
section
open Polynomial

namespace EHP

theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)

theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn

theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz

theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)

/-- A regular value has exactly n distinct preimages. -/
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]

end EHP
end

-- ==== EHP.PowerCurves
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite

theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num

/-- The two radial directions solving the unit-circle equation after taking
the modulus. Only the values on the real interval [0,1] are used. -/
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)

def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)

theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]

theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'

theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩

theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr

/-- Every point of the power-model curve in the unit disk belongs to one
of the radial arms, up to multiplication by an m-th root of unity. -/
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm

theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS

theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩

theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    have hXC : (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 := by simp
    rw [hXC, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h

theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm

theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm

end EHP
end

-- ==== EHP.LengthFiniteness
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h

/-- The exact general finiteness target, separate from the extremal inequality. -/
theorem lengthFiniteness : LengthFiniteness := by
  intro p hn
  exact length_lt_top p hn

end EHP
end

-- ==== EHP.HausdorffDistortion
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)

/-- The reverse bound follows from the local inverse. The constants may be
chosen arbitrarily close to the reciprocal derivative norm. -/
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h

end EHP
end

-- ==== EHP.ImageLengthMeasure
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- Pull geometric image length back to the original compact set. -/
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))

theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩

theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)

theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)

end EHP
end

-- ==== EHP.ConformalLength
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)

/-- Any limit of local image/source length ratios equals the modulus of
the conformal derivative. This is a pointwise statement on the support
of the source length measure. -/
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)

/-- The image length, pulled back to the source, has density equal to
the modulus of the conformal derivative. -/
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm

/-- The exact change in geometric length under an injective conformal map
on a compact finite-length set. It includes singular source curves. -/
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm

/-- The same identity on arbitrary Borel pieces of the compact source set.
This permits disjoint partitions of a target curve into inverse charts. -/
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass

theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf

end EHP
end

-- ==== EHP.CircleLength
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- This checks the geometric normalization of the length measure exactly. -/
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]

end EHP
end

-- ==== EHP.PowerLine
section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

namespace EHP

theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]

def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R

theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = ENNReal.ofReal R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, Real.volume_Icc]

theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) heq).symm)

/-- The target truncation for a power map equals a union of its 2n radial
segments. This uses the target segment, not a different source cutoff. -/
theorem power_line_truncation_eq (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0 < 2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnz))]
        simpa only [norm_pow, Complex.ofReal_pow, pow_mul, Nat.mul_comm] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine Set.mem_iUnion.mpr ⟨z / (‖z‖ : ℂ),
        Set.mem_iUnion.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hz |>.imp fun u h => Set.mem_iUnion.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, Nat.mul_comm] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, Complex.mul_im, ← Complex.ofReal_pow, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, Complex.ext (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n

/-- Exact normalization of the truncated power-map inverse line. -/
theorem power_line_truncation_length (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        ENNReal.ofReal ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), ENNReal.ofReal R := by
              apply Finset.sum_congr rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • ENNReal.ofReal R := by
        rw [Finset.sum_const, (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset]
      _ = ENNReal.ofReal ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).measurableSet

end EHP
end

-- ==== EHP.ExteriorSheets
section
open Polynomial Filter Metric
open scoped Topology

namespace EHP

/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]

/-- The full inverse image of a sufficiently distant target point is
covered by the normalized inverse, in all directions simultaneously. -/
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree

/-- All normalization and covering properties are available beyond one
common radius, together with the analytic inverse and its error bounds. -/
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧
      Set.InjOn f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hinjR : Set.InjOn f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩

end EHP
end

-- ==== EHP.ExteriorUnitDisk
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹

theorem inverseFromMultiplier_analyticAt (g : ℂ → ℂ) (w : ℂ) (hw : 1 < ‖w‖)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticAt ℂ (inverseFromMultiplier g) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  exact analyticAt_id.mul ((hg _ ht).comp hi)

theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'

theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} := by
  intro w hw v hv heq
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hpw := inverseFromMultiplier_power p g hg w hw
  have hpv := inverseFromMultiplier_power p g hg v hv
  have hpowers : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
  have hω : (v / w) ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have ht : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have he : g w⁻¹ = (v / w) * g (w⁻¹ / (v / w)) := by
    have hi : w⁻¹ / (v / w) = v⁻¹ := by field_simp
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc
      w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (v / w * g v⁻¹) := by field_simp
  have H := exterior_multiplier_rotated_branch_eq p hp hn hcv g hg0 hga hg
    (v / w) hω w⁻¹ ht he
  exact ((div_eq_one_iff_eq hw0).mp H).symm

/-- The inverse normalized at infinity extends injectively to the whole
exterior disk when all finite critical values lie in the closed unit disk. -/
theorem exists_exterior_inverse_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} ∧
      ∀ w, 1 < ‖w‖ → AnalyticAt ℂ (inverseFromMultiplier g) w ∧
        p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  refine ⟨g, hg0, hga, inverseFromMultiplier_injOn p hp hn hcv g hg0 hga
    (fun t ht => (hg t ht).1), ?_⟩
  intro w hw
  exact ⟨inverseFromMultiplier_analyticAt g w hw hga,
    inverseFromMultiplier_power p g (fun t ht => (hg t ht).1) w hw⟩

end EHP
end

-- ==== EHP.ExteriorMultiplierNormalization
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology BigOperators

namespace EHP

theorem homogenizedPolynomial_eval_one (p : ℂ[X]) (hp : p.Monic) (t : ℂ) :
    bivariateEval (homogenizedPolynomial p) t 1 = p.reverse.eval t := by
  by_cases ht : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp, one_pow, reverse_eval_zero p hp]
  · rw [homogenizedPolynomial_eval_nonzero p t 1 ht, one_div,
      ← reverse_eval_inverse p t ht]
    calc
      t ^ p.natDegree * (p.reverse.eval t * t⁻¹ ^ p.natDegree) =
          p.reverse.eval t * (t ^ p.natDegree * t⁻¹ ^ p.natDegree) := by ring
      _ = p.reverse.eval t := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

theorem homogenizedPolynomial_partial_t_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 0 (homogenizedPolynomial p)) 0 1 = p.nextCoeff := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun t : ℂ => t) (fun _ : ℂ => (1 : ℂ)) 1 0 0 (hasDerivAt_id 0) (hasDerivAt_const 0 1)
  simp only [mul_one, mul_zero, add_zero] at H
  have heq : (fun t : ℂ => bivariateEval (homogenizedPolynomial p) t 1) = p.reverse.eval :=
    funext (homogenizedPolynomial_eval_one p hp)
  rw [heq] at H
  have hd := H.unique (p.reverse.hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hd
  simpa [coeff_one_reverse] using hd

theorem exterior_multiplier_derivative_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    HasDerivAt g (-(p.nextCoeff / p.natDegree)) 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have H := implicit_root_hasDerivAt (homogenizedPolynomial p) g 1 0 (hga 0 h0)
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hg)
    (by rw [hg0, homogenizedPolynomial_partial_y_origin p hp]
        exact Nat.cast_ne_zero.mpr hn.ne')
  simpa only [hg0, homogenizedPolynomial_partial_t_origin p hp,
    homogenizedPolynomial_partial_y_origin p hp, div_eq_mul_inv, neg_mul] using H

/-- The chosen branch has no linear term when p is centered. Thus the
normalization at infinity is f(w)=w+O(1/w), rather than merely f(w)/w→1. -/
theorem exterior_multiplier_centered_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g t = 1 + t ^ 2 * A t := by
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hd : deriv g 0 = 0 := by
    rw [(exterior_multiplier_derivative_zero p hp hn g hg0 hga hg).deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := (hga 0 (mem_ball_self zero_lt_one)).exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hA] with t ht
  simpa [Finset.sum_range_succ, iteratedDeriv_one, hg0, hd] using ht

end EHP
end

-- ==== EHP.ExteriorUnitCover
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology

namespace EHP

/-- Every point of a regular exterior level is accounted for by the
single normalized exterior parameterization. -/
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]

theorem exterior_multiplier_asymptotics (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    (fun w => inverseFromMultiplier g w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromMultiplier g) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hAa, hA⟩ := exterior_multiplier_centered_remainder p hp hn hcenter g hg0 hga hg
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  have heq : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,
      inverseFromMultiplier g =ᶠ[𝓝 w] inverseFromRemainder A := by
    filter_upwards [hi.eventually (eventually_eventually_nhds.mpr hA), hne] with w hw hw0
    have hlocal := (continuousAt_inv₀ hw0).tendsto.eventually hw
    filter_upwards [hlocal, eventually_ne_nhds hw0] with u hu hu0
    simp only [inverseFromMultiplier, inverseFromRemainder, hu]
    field_simp
  have hO := inverseFromRemainder_asymptotics A hAa
  constructor
  · apply hO.1.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [heq] with w hw
    rw [hw.self_of_nhds]
  · apply hO.2.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [heq] with w hw
    rw [hw.deriv_eq]

end EHP
end

-- ==== EHP.Deformation.MixedDerivatives
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

namespace EHP

/-- Cauchy's formula permits differentiation of a spatial derivative
with respect to a complex parameter. The locally uniform bound is an
explicit hypothesis here, and is proved for the source flow separately. -/
theorem parameter_derivative_of_spatial_derivative
    (f g : ℂ → ℂ → ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
    (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
  obtain ⟨s, hs, B, hB⟩ := hbound β hβ
  let k : ℂ → ℂ := fun w => 1 / (w - z) ^ 2
  have hks : ContinuousOn k (sphere z |ρ|) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro w hw
    apply pow_ne_zero _
    apply sub_ne_zero.mpr
    intro he
    change w = z at he
    subst w
    have hh : (0 : ℝ) = ρ := by
      simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
    linarith
  have hsV : sphere z |ρ| ⊆ V := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans hρV
  have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
    hks.mul ((hf t ht).continuousOn.mono hsV)
  have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
    hks.mul ((hg t ht).continuousOn.mono hsV)
  have hI := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
    (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
    (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
        (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
    (hcf β hβ).circleIntegrable'
    (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
      (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
      intro w hw t ht
      have hdist : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
      simp only [norm_mul, k, norm_div, norm_one, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
    (circleIntegrable_const _ z ρ) (by
      intro w hw t ht
      exact (hder t ht.2 w (hsV hw)).const_mul (k w))
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) :
      (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have H := hI.2.const_mul C⁻¹
  rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end EHP
end

-- ==== EHP.Deformation.Algebra
section
/-!
# Polynomial division underlying the deformation

This module proves only the algebraic assertions. Existence and continuation
of the parameter-dependent polynomial and source flows are separate obligations.
-/

open Polynomial

namespace EHP

def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative

def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative

theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm

theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd

theorem deformationRemainder_eval_critical (p : ℂ[X]) (ζ : ℂ)
    (hζ : IsCriticalPoint p ζ) :
    (deformationRemainder p).eval ζ = (p.eval ζ) ^ 2 := by
  change p.derivative.eval ζ = 0 at hζ
  have h := congrArg (fun q : ℂ[X] => q.eval ζ) (deformation_division p)
  simpa [hζ] using h.symm

/-- Adding any multiple of the remainder preserves the two highest
coefficients. This is the infinitesimal algebra used by the polynomial flow. -/
theorem deformation_step_spec (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree) (t : ℂ) :
    (p + C t * deformationRemainder p).Monic ∧
      (p + C t * deformationRemainder p).natDegree = p.natDegree ∧
      (p + C t * deformationRemainder p).coeff (p.natDegree - 1) =
        p.coeff (p.natDegree - 1) := by
  have hd : (C t * deformationRemainder p).natDegree < p.natDegree - 1 :=
    (natDegree_C_mul_le t _).trans_lt (deformationRemainder_natDegree_lt p hn)
  have hd' : (C t * deformationRemainder p).natDegree < p.natDegree := by omega
  refine ⟨hp.add_of_left (degree_lt_degree hd'),
    natDegree_add_eq_left_of_natDegree_lt hd', ?_⟩
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hd, add_zero]

theorem deformation_step_centered (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (t : ℂ) : IsCentered (p + C t * deformationRemainder p) := by
  obtain ⟨_, hd, hcoeff⟩ := deformation_step_spec p hp hn t
  unfold IsCentered
  rw [hd, hcoeff]
  exact hc

end EHP
end

-- ==== EHP.Deformation.Coefficients
section
open Polynomial

namespace EHP

/-- A single polynomial over the coefficient ring represents the whole
space of monic degree-n polynomials. -/
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)

theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))

theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))

theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]

def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative

theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]

theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]

theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

/-- Division by the derivative is represented over a polynomial
coefficient ring; no division by a moving coefficient is needed. -/
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n

theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm

end EHP
end

-- ==== EHP.Deformation.PolynomialFlow
section
open Polynomial Metric

namespace EHP

def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative

def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j

theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)

theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd

theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])

/-- Local existence of the polynomial half of the target deformation.
The source flow and global continuation are distinct obligations. -/
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _

end EHP
end

-- ==== EHP.Deformation.CoefficientTrajectory
section
open Polynomial

namespace EHP

theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j

theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _

end EHP
end

-- ==== EHP.Deformation.Quotient
section
open Polynomial

namespace EHP

def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)

theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]

theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)

theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)

end EHP
end

-- ==== EHP.Deformation.SourceFlow
section
open Polynomial Metric

namespace EHP

def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)

theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)

theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp

/-- Each initial source point has a holomorphic local trajectory for the
same polynomial family. A common spatial neighborhood and continuation
are not asserted here. -/
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H

end EHP
end

-- ==== EHP.Deformation.Evaluation
section
open Polynomial Filter
open scoped Topology

namespace EHP

theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)

theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm

end EHP
end

-- ==== EHP.Deformation.Mobius
section
namespace EHP

/-- The target-plane deformation. Statements involving its pole always
include the necessary nonvanishing hypothesis. -/
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)

theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt

theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]

theorem mobius_injOn (β : ℂ) :
    Set.InjOn (mobius β) {w | 1 - β * w ≠ 0} := by
  intro w hw v hv h
  have := congrArg (mobius (-β)) h
  simpa [mobius_inverse hw, mobius_inverse hv] using this

theorem mobius_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (mobius β) (1 / (1 - β * w) ^ 2) w := by
  have h := (hasDerivAt_id w).div
    ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul β)) hw
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)
  simp only [Pi.sub_apply, Pi.div_apply, id_eq]
  field_simp
  ring

theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)
  simp only [Pi.sub_apply, Pi.div_apply, id_eq, mobius]
  field_simp
  ring

/-- Applying the same Möbius map to the value and to the target circle
does not move the original source points. -/
theorem mem_mobius_unitCircle_iff {β w : ℂ} (hβ : ‖β‖ < 1)
    (hw : 1 - β * w ≠ 0) :
    mobius β w ∈ mobius β '' {v : ℂ | ‖v‖ = 1} ↔ ‖w‖ = 1 := by
  constructor
  · rintro ⟨v, hv, h⟩
    have he := mobius_injOn β (mobius_denominator_ne_zero hβ hv.le) hw h
    simpa [← he] using hv
  · intro h
    exact ⟨w, h, rfl⟩

theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith

theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)

theorem limiting_circle_eq_line {β : ℂ} (hβ : ‖β‖ = 1) :
    {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} =
      {u : ℂ | (β * u).re = -(1 / 2 : ℝ)} := by
  ext u
  simp only [Set.mem_ofPred_eq, hβ, one_pow, sub_self, zero_mul, zero_sub]
  constructor <;> intro h <;> linarith

end EHP
end

-- ==== EHP.Deformation.LocalLift
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]

theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm

/-- A genuine local lift of the Mobius flow, separately at every initial
source point. The statement deliberately distinguishes this from a flow
on a uniform neighborhood of the entire lemniscate. -/
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)

end EHP
end

-- ==== EHP.Deformation.CriticalTrajectory
section
open Polynomial Filter
open scoped Topology

namespace EHP

theorem target_division_derivative (G p : ℂ[X]) :
    (targetRemainder G p).derivative + p.derivative.derivative * (G.comp p / p.derivative) =
      (G.derivative.comp p - (G.comp p / p.derivative).derivative) * p.derivative := by
  have H := congrArg Polynomial.derivative (EuclideanDomain.div_add_mod (G.comp p) p.derivative)
  simp only [derivative_add, derivative_mul, derivative_comp] at H
  dsimp only [targetRemainder]
  linear_combination H

theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H

theorem polynomial_derivative_source_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (β : ℂ)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).derivative.eval (φ t))
      ((G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) *
        (F β).derivative.eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).derivative.natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    have H' := natDegree_derivative_le (targetRemainder G (F β))
    omega
  have hFd (j : ℕ) : HasDerivAt (fun t => (F t).derivative.coeff j)
      ((targetRemainder G (F β)).derivative.coeff j) β := by
    simpa only [coeff_derivative, Nat.cast_add, Nat.cast_one] using!
      (hF (j + 1)).mul_const ((j + 1 : ℕ) : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => (F t).derivative)
    (targetRemainder G (F β)).derivative φ _ β (n + 1)
    (hdegree.mono (fun t ht => by rw [natDegree_derivative, ht]; omega))
    hR (fun j _ => hFd j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β)) (target_division_derivative G (F β))
  simpa only [eval_add, eval_mul, eval_sub, eval_comp] using he.symm

theorem critical_point_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β)
    (hcrit : IsCriticalPoint (F 0) (φ 0)) :
    ∀ β ∈ U, IsCriticalPoint (F β) (φ β) := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) G).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (G.comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    rw [haeq β hβ]
  have hA : AnalyticAt ℂ
      (fun β => G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) 0 :=
    (((AnalyticOnNhd.eval_polynomial G.derivative).comp heval
      (Set.mapsTo_univ _ _)).sub hQ) 0 h0
  change ∀ β ∈ U, (F β).derivative.eval (φ β) = 0
  apply holomorphic_linear_ode_zero _ (fun β => (F β).derivative.eval (φ β))
    U hU hUc h0 hA _ hcrit
  intro β hβ
  exact polynomial_derivative_source_flow n hn F φ G β
    (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
    (fun j => hder j β hβ) (hφ β hβ)

end EHP
end

-- ==== EHP.Deformation.JetAlgebra
section
open Polynomial

namespace EHP

theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp

theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp

theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)

end EHP
end

-- ==== EHP.Deformation.JetTrajectory
section
open Polynomial Filter
open scoped Topology

namespace EHP

theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H

theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H

theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)

end EHP
end

-- ==== EHP.Deformation.CriticalMultiplicity
section
open Polynomial

namespace EHP

theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega

end EHP
end

-- ==== EHP.Deformation.CriticalValuesFlow
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]

theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H

/-- The local flow transports the complete multiset of critical values.
The proof retains repeated critical points, using jet preservation and
the fixed degree of the derivative. -/
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (by simpa only [S, Multiset.coe_toFinset] using hinjβ) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))

end EHP
end

-- ==== EHP.Deformation.CriticalResultant
section
open Polynomial

namespace EHP

def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n

def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n

theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)

theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)

theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]

theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩

end EHP
end

-- ==== EHP.Deformation.FlowUniqueness
section
open Polynomial

namespace EHP

theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]

end EHP
end

-- ==== EHP.Deformation.CriticalPropagation
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs

theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ

/-- Resultants extend the critical-value identity from the initial germ
to every point in a connected domain on which no original critical value
is sent to infinity. -/
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H

theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm

end EHP
end

-- ==== EHP.CriticalCompactness
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- Scaling the source by `s` while preserving the monic leading term. -/
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j

@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]

@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]

theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const

theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]

theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp

theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)

theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he

theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]

theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))

/-- The critical-value compactness lemma, in the standard lower-coefficient
coordinates for centered monic polynomials of fixed degree. -/
theorem critical_value_compactness (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    IsCompact (criticalBoundedCoefficients n M) := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn M
  exact (isCompact_closedBall (0 : Fin n → ℂ) B).of_isClosed_subset
    (isClosed_criticalBoundedCoefficients n (by omega) M)
    (fun a ha => by simpa [Metric.mem_closedBall, dist_zero_right] using hB a ha)

end EHP
end

-- ==== EHP.Deformation.FlowBounds
section
open Polynomial Metric

namespace EHP

theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith

theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd

theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)

/-- The coefficient bound is uniform over every solution on a subdomain
of a fixed smaller parameter disk. -/
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩

end EHP
end

-- ==== EHP.Deformation.GlobalPolynomialFlow
section
open Polynomial Metric Set

namespace EHP

/-- The polynomial part of the Möbius deformation exists throughout the
open parameter disk, including repeated critical points. -/
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p :=
    monicFromCoefficients_toFn_of_degree p n hp hd
  have hex := exists_holomorphic_ode_on_unitDisk_of_bound (targetVectorField n (X ^ 2))
    (analytic_targetVectorField n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
      ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β := by
      simpa only [F, targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, toFn_monicFromCoefficients] using H)
  obtain ⟨hcenter, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => monicFromCoefficients n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcenter β hβ⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder

end EHP
end

-- ==== EHP.Deformation.SourceBound
section
open Polynomial

namespace EHP

/-- A source point stays bounded when the monic coefficients and its
polynomial value stay bounded. -/
theorem norm_source_le_coefficients_eval (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) (z : ℂ) :
    ‖z‖ ≤ ‖a‖ + ‖(monicFromCoefficients n a).eval z‖ + 1 := by
  let p := monicFromCoefficients n a
  let w := p.eval z
  let q := p - C w
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
  have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
  have hroot : q.IsRoot z := by simp [q, w]
  have hc (j : ℕ) (hj : j ∈ Finset.range q.natDegree) :
      ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
    have hjn : j < n := by simpa only [Finset.mem_range, hqd] using hj
    have hlow : p.coeff j = a ⟨j, hjn⟩ := monicFromCoefficients_coeff_low n a ⟨j, hjn⟩
    have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
      calc
        ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, hlow]
        _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
          by_cases hj0 : j = 0
          · simp only [hj0, coeff_C_zero, le_refl]
          · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
    exact_mod_cast H
  have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
    simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le hc) le_rfl
  have H' := hroot.norm_lt_cauchyBound hq.ne_zero
  exact_mod_cast H'.le.trans H

end EHP
end

-- ==== EHP.Deformation.GlobalSourceFlow
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem coupled_mobius_flow_properties (n : ℕ) (hn : 2 ≤ n)
    (γ : ℂ → (Fin n → ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
    (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β)
    (hc : IsCentered (monicFromCoefficients n (γ 0).1)) :
    (∀ β ∈ ball (0 : ℂ) r, IsCentered (monicFromCoefficients n (γ β).1)) ∧
    (∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).coeff j)
        ((deformationRemainder (monicFromCoefficients n (γ β).1)).coeff j) β) ∧
    (∀ β ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).eval (γ t).2)
        (((monicFromCoefficients n (γ β).1).eval (γ β).2) ^ 2) β) := by
  obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) (fun t => (γ t).1)
    (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
    (fun β hβ => (hγ β hβ).fst)
  refine ⟨hcen, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro β hβ
    simpa only [eval_pow, eval_X] using
      polynomial_source_flow_eval (fun t => monicFromCoefficients n (γ t).1)
        (fun t => (γ t).2) (X ^ 2) β n hn
        (Eventually.of_forall (fun _ => monicFromCoefficients_natDegree n _))
        (fun j => hder j β hβ) (hγ β hβ).snd

theorem exists_global_coupled_mobius_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ∃ γ : ℂ → (Fin n → ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) ∧
      ∀ β ∈ ball (0 : ℂ) 1, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β := by
  have hpcoeff := monicFromCoefficients_toFn_of_degree p n hp hd
  apply exists_holomorphic_ode_on_unitDisk_of_bound (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) (Polynomial.toFn n p, z)
  intro R hR hR1
  obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
  refine ⟨max B (B + 1 / (1 - R) + 1), ?_⟩
  intro r hr hrR γ hγ0 hγ
  let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hF0 : F 0 = p := by simp only [F, hγ0, hpcoeff]
  have hφ0 : (γ 0).2 = z := by simp only [hγ0]
  obtain ⟨hcen, hder, heval⟩ := coupled_mobius_flow_properties n hn γ r hr hγ
    (by simpa only [hγ0, hpcoeff])
  have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
    ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
  have hcoef := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr) hF hder (by simpa only [hF0])
    ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hid := riccati_solution_eq_mobius (fun t => (F t).eval (γ t).2) (p.eval z) r hr
    heval (by simp only [hF0, hφ0]) (by
      intro β hβ
      have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R)
        (mobius_denominator_norm_lower β (p.eval z) R hb hz)))
  intro β hβ
  have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, toFn_monicFromCoefficients] using hcoef β hβ
  have hvB : ‖(F β).eval (γ β).2‖ ≤ 1 / (1 - R) := by
    have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
    rw [he]
    exact mobius_norm_bound β (p.eval z) R hR1
      ((show ‖β‖ < r by simpa using hβ).le.trans hrR) hz
  apply norm_prod_le_iff.mpr
  refine ⟨haB.trans (le_max_left _ _), ?_⟩
  exact (norm_source_le_coefficients_eval n (by omega) (γ β).1 (γ β).2).trans
    ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))

/-- Every initial point over the closed unit disk has a source trajectory
for the same global polynomial family. -/
theorem global_mobius_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (z : ℂ) (hz : ‖(F 0).eval z‖ ≤ 1) :
    ∃ φ : ℂ → ℂ, φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) 1, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨γ, hγ0, hγ⟩ := exists_global_coupled_mobius_flow n hn (F 0)
    (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv z hz
  let H : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hH0 : H 0 = F 0 := by
    simp only [H, hγ0]
    exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
  obtain ⟨_, hdH, hval⟩ := coupled_mobius_flow_properties n hn γ 1 zero_lt_one hγ
    (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩)
    (fun _ _ => ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _⟩)
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder)
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder, H] using hdH) hH0.symm
  have hid := riccati_solution_eq_mobius (fun t => (H t).eval (γ t).2) ((F 0).eval z) 1
    zero_lt_one hval (by simp only [hH0, hγ0]) (by
      intro β hβ
      have hb : ‖β‖ < 1 := by simpa using hβ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - ‖β‖)
        (mobius_denominator_norm_lower β ((F 0).eval z) ‖β‖ le_rfl hz)))
  refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
  · intro β hβ
    have Hder : HasDerivAt (fun t => (γ t).2)
        ((deformationQuotient (H β)).eval (γ β).2) β := by
      simpa only [coupledTargetVectorField, pow_comp, X_comp, deformationQuotient, H]
        using (show HasDerivAt (fun t => (γ t).2)
          (coupledTargetVectorField n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
    rwa [← heq hβ] at Hder
  · intro β hβ
    rw [heq hβ]
    exact hid hβ

end EHP
end

-- ==== EHP.Deformation.SourceInjectivity
section
open Polynomial Metric Set

namespace EHP

theorem source_trajectories_eq_of_eq_at (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ ψ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
    (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq β hβ, deformationRemainder] using! hder j β hβ
  have hφpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, φ t))
        (coupledTargetVectorField n (X ^ 2) (a β, φ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hφ β hβ)
  have hψpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, ψ t))
        (coupledTargetVectorField n (X ^ 2) (a β, ψ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hψ β hβ)
  have H := holomorphic_ode_unique_at (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2))
    (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
    (by rw [heq])
  intro β hβ
  exact congrArg Prod.snd (H hβ)

/-- Global trajectories over the closed target disk cannot intersect.
This is set-theoretic injectivity; spatial holomorphy is a further claim. -/
theorem exists_injective_closedDisk_source_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) :
    ∃ Φ : ℂ → {z : ℂ // ‖(F 0).eval z‖ ≤ 1} → ℂ,
      (∀ z, Φ 0 z = z.val) ∧
      (∀ z β, β ∈ ball (0 : ℂ) 1 →
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z β, β ∈ ball (0 : ℂ) 1 → (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) 1, Function.Injective (Φ β)) := by
  classical
  choose φ hφ0 hφ hcomp using fun z : {z : ℂ // ‖(F 0).eval z‖ ≤ 1} =>
    global_mobius_source_trajectory n hn F hF hder hcv z z.property
  refine ⟨fun β z => φ z β, hφ0, hφ, hcomp, ?_⟩
  intro β hβ z w heq
  have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) hder (hφ z) (hφ w) β hβ heq
  apply Subtype.ext
  simpa only [hφ0] using H (mem_ball_self zero_lt_one)

end EHP
end

-- ==== EHP.Deformation.SourceNeighborhood
section
open Polynomial Metric Set

namespace EHP

theorem mobius_denominator_norm_lower_general (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
    1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith

theorem mobius_norm_bound_general (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
    (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
  have hd := mobius_denominator_norm_lower_general β v r hβ
  simp only [mobius, norm_div]
  exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd

theorem exists_coupled_mobius_flow_on_ball (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
    ∃ γ : ℂ → (Fin n → ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) ∧
      ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β := by
  have hpcoeff := monicFromCoefficients_toFn_of_degree p n hp hd
  obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
  let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
  apply exists_holomorphic_ode_on_ball_of_bound (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) (Polynomial.toFn n p, z)
    R (max B (B + C + 1)) hR
  intro r hr hrR γ hγ0 hγ
  let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hF0 : F 0 = p := by simp only [F, hγ0, hpcoeff]
  have hφ0 : (γ 0).2 = z := by simp only [hγ0]
  obtain ⟨hcen, hder, heval⟩ := coupled_mobius_flow_properties n hn γ r hr hγ
    (by simpa only [hγ0, hpcoeff])
  have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
    ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
  have hcoef := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr) hF hder (by simpa only [hF0])
    ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hid := riccati_solution_eq_mobius (fun t => (F t).eval (γ t).2) (p.eval z) r hr
    heval (by simp only [hF0, hφ0]) (by
      intro β hβ
      have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
        (mobius_denominator_norm_lower_general β (p.eval z) R hb)))
  intro β hβ
  have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, toFn_monicFromCoefficients] using hcoef β hβ
  have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
    have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
    rw [he]
    exact mobius_norm_bound_general β (p.eval z) R hz
      ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
  apply norm_prod_le_iff.mpr
  refine ⟨haB.trans (le_max_left _ _), ?_⟩
  exact (norm_source_le_coefficients_eval n (by omega) (γ β).1 (γ β).2).trans
    ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))

theorem mobius_source_trajectory_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ φ : ℂ → ℂ, φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  obtain ⟨γ, hγ0, hγ⟩ := exists_coupled_mobius_flow_on_ball n hn (F 0)
    (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
  let H : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hH0 : H 0 = F 0 := by
    simp only [H, hγ0]
    exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
  obtain ⟨_, hdH, hval⟩ := coupled_mobius_flow_properties n hn γ R hR hγ
    (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun _ _ => ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder j β (hsub hβ))
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder, H] using hdH) hH0.symm
  have hid := riccati_solution_eq_mobius (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
    hR hval (by simp only [hH0, hγ0]) (by
      intro β hβ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
        (mobius_denominator_norm_lower_general β ((F 0).eval z) R
          (show ‖β‖ < R by simpa using hβ).le)))
  refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
  · intro β hβ
    have Hder : HasDerivAt (fun t => (γ t).2)
        ((deformationQuotient (H β)).eval (γ β).2) β := by
      simpa only [coupledTargetVectorField, pow_comp, X_comp, deformationQuotient, H]
        using (show HasDerivAt (fun t => (γ t).2)
          (coupledTargetVectorField n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
    rwa [← heq hβ] at Hder
  · intro β hβ
    rw [heq hβ]
    exact hid hβ

end EHP
end

-- ==== EHP.Deformation.Dependence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Complex trajectories satisfy the usual stability estimate along radial
segments. Only a Lipschitz bound along the two trajectories is required. -/
theorem holomorphic_ode_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
  let u : ℝ → E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
        using Complex.ofRealCLM.hasDerivAt.mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H

/-- The same stability estimate in reverse time controls the inverse
source map without assuming differentiability in its initial value. -/
theorem holomorphic_ode_reverse_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
  let u : ℝ → E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u ((-β) •
        (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
      simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
        zero_sub, neg_mul, one_mul]
        using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul, norm_neg]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
    gronwallBound_ε0] using H

variable [CompleteSpace E] [ProperSpace E]

theorem exists_lipschitz_bound_on_bounded_states (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (subset_univ _))
  refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
  intro x y hx hy
  exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hV z (mem_univ _)).differentiableAt)
    (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)

end EHP
end

-- ==== EHP.Deformation.SourceContinuity
section
open Polynomial Metric Set
open scoped NNReal

namespace EHP

theorem coupled_of_polynomial_source_flows (n : ℕ) (F : ℂ → ℂ[X])
    (φ : ℂ → ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
    (hder : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
      (coupledTargetVectorField n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
  have haeq := monicFromCoefficients_toFn_of_degree (F β) n hF hd
  have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
      (targetVectorField n (X ^ 2) (Polynomial.toFn n (F β))) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq, deformationRemainder] using! hder j
  simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq, deformationQuotient]
    using! ha.prodMk hφ

/-- On each smaller parameter disk the source map is Lipschitz on the
whole open neighborhood `R * |p(z)| < 1`. No regular-level assumption is used. -/
theorem source_family_bilipschitz (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} ∧
      ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 → R * ‖(F 0).eval w‖ < 1 →
        ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
  have hr : 0 < r := (norm_nonneg β).trans_lt hβr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ContinuousAt a t := by
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun t ht => (ha t (hsub ht)).continuousWithinAt)
  let C : ℝ := 1 / (R - r)
  let D : ℝ := max B (B + C + 1)
  let γ : ℂ → ℂ → (Fin n → ℂ) × ℂ := fun z t => (a t, Φ t z)
  have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) :
      HasDerivAt (γ z) (coupledTargetVectorField n (X ^ 2) (γ z t)) t := by
    have htR := (ball_subset_ball hrR.le) ht
    exact coupled_of_polynomial_source_flows n F (fun t => Φ t z) t
      (hF t htR).1 (hF t htR).2 (fun j => hder j t htR) (hΦ z hz t htR)
  have hbound (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
    have htR := (ball_subset_ball hrR.le) ht
    have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
    have hv : r * ‖(F 0).eval z‖ < 1 :=
      (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
    have hval : ‖(F t).eval (Φ t z)‖ ≤ C := by
      rw [hcomp z hz t htR]
      refine (mobius_norm_bound_general t ((F 0).eval z) r hv
        (show ‖t‖ < r by simpa using ht).le).trans ?_
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have hrecon := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
    have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
      have H := norm_source_le_coefficients_eval n (by omega) (a t) (Φ t z)
      change ‖Φ t z‖ ≤ ‖a t‖ + ‖(monicFromCoefficients n (a t)).eval (Φ t z)‖ + 1 at H
      rw [show monicFromCoefficients n (a t) = F t from hrecon] at H
      exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
    exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states
    (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) D
  have Hnorm (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have H := holomorphic_ode_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    simp only [dist_eq_norm]
    change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
    simpa only [mul_comm] using H
  · intro z w hz hw
    have H := holomorphic_ode_reverse_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
    simpa only [mul_comm] using H

end EHP
end

-- ==== EHP.Deformation.SourceBounds
section
open Polynomial Metric Set

namespace EHP

/-- On a compactly contained parameter disk, both the polynomial
coefficients and every source trajectory in the common source
neighborhood lie in one bounded set. -/
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(Polynomial.toFn n (F β), Φ β z)‖ ≤ D := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hcoeff.mono hsub)
  let C : ℝ := 1 / (R - r)
  refine ⟨max B (B + C + 1), ?_⟩
  intro β hβ z hz
  have hβR := hsub hβ
  have haB := hB β hβ
  have hv : r * ‖(F 0).eval z‖ < 1 :=
    (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
  have hval : ‖(F β).eval (Φ β z)‖ ≤ C := by
    rw [hcomp z hz β hβR]
    refine (mobius_norm_bound_general β ((F 0).eval z) r hv
      (by simpa using hβ)).trans ?_
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
    have H := norm_source_le_coefficients_eval n (by omega) (Polynomial.toFn n (F β)) (Φ β z)
    rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
    exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
  exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩

/-- The source velocity has a bound uniform in the entire common source
neighborhood. This supplies the domination needed for differentiation
under a Cauchy integral. -/
theorem source_velocity_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
  obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF hcoeff hcomp
  have ha := analytic_targetQuotient_eval n (by omega) (X ^ 2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) D).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨B, ?_⟩
  intro β hβ z hz
  have hβR := closedBall_subset_ball hrR hβ
  have H := hB (Polynomial.toFn n (F β), Φ β z) (by simpa using hD β hβ z hz)
  simpa only [pow_comp, X_comp, deformationQuotient,
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H

end EHP
end

-- ==== EHP.Deformation.AnalyticLift
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

theorem analyticOnNhd_of_continuous_differentiable_off_countable
    (f : ℂ → ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := ⟨r, hr.le⟩) hS (hc.mono hsub)
    (fun w hw => hd w ⟨hsub (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt

/-- A continuous injective lift through a nonconstant polynomial is
holomorphic when its composition with that polynomial is holomorphic.
The finitely many critical preimages are removed by Cauchy's theorem. -/
theorem analytic_polynomial_lift (P : ℂ[X]) (hn : 0 < P.natDegree)
    (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
    (hcomp : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
  let S : Set ℂ := {z | z ∈ U ∧ P.derivative.eval (f z) = 0}
  have hcrit : {w : ℂ | P.derivative.eval w = 0}.Finite := by
    simpa only [IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
  have hS : S.Finite := hcrit.of_injOn (fun z hz => hz.2)
    (hinj.mono (fun z hz => hz.1))
  apply analyticOnNhd_of_continuous_differentiable_off_countable f U S hU hS.countable hf
  intro z hz
  have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz.1]
    exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
  have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
      (hp.eventually_left_inverse hne)
    filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact (hinv.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce

end EHP
end

-- ==== EHP.Deformation.UnivalentSource
section
open Polynomial Metric Set

namespace EHP

/-- The simultaneous deformation admits holomorphic injective source maps
on a common open neighborhood of the original closed lemniscate domain.
Here `R < 1` is arbitrary; parameter boundary values are not asserted. -/
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
  classical
  have hex (z : ℂ) : ∃ φ : ℂ → ℂ, R * ‖(F 0).eval z‖ < 1 →
      φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
    by_cases hz : R * ‖(F 0).eval z‖ < 1
    · obtain ⟨φ, hφ⟩ := mobius_source_trajectory_on_ball n hn F hF hder hcv R hR hR1 z hz
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => z, fun H => (hz H).elim⟩
  choose φ hφ using hex
  let Φ : ℂ → ℂ → ℂ := fun β z => φ z β
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  have hinj (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
      InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
    intro z hz w hw heq
    have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) R)
      isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' hder'
      (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
    simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
  refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
    fun z hz => (hφ z hz).2.2, ?_, hinj⟩
  intro β hβ
  obtain ⟨K, hK, _⟩ := source_family_bilipschitz n hn F R hR Φ hF' hder'
    (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
    (fun z hz => (hφ z hz).2.2) β hβ
  have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  apply analytic_polynomial_lift (F β) (by rw [(hF' β hβ).2]; omega)
    (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (hinj β hβ)
    ?_ (fun z hz => (hφ z hz).2.2 β hβ)
  intro z hz
  change R * ‖(F 0).eval z‖ < 1 at hz
  have hpole : 1 - β * (F 0).eval z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
      (mobius_denominator_norm_lower_general β ((F 0).eval z) R
        (show ‖β‖ < R by simpa using hβ).le))
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
    (analyticAt_const.sub (analyticAt_const.mul
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) hpole

end EHP
end

-- ==== EHP.Deformation.FiberCoverage
section
open Polynomial Metric Set

namespace EHP

theorem fiber_rootMultiplicity_eq (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
    (hz : p.eval z = v) :
    (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
  have hroot : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, eval_C, hz, sub_self]
  have hpos := (rootMultiplicity_pos (fiber_polynomial_ne_zero p hn v)).mpr hroot
  have H := derivative_rootMultiplicity_of_root hroot
  simp only [derivative_sub, derivative_C, sub_zero] at H
  omega

/-- The source deformation transports every point in a fiber, with
multiplicity. Critical fibers are included. -/
theorem mobius_source_fiber_roots (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
    (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
  have hroot (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
    have H := (mem_roots (fiber_polynomial_ne_zero (F 0) hdeg₀ v)).mp hz
    simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using H
  have hdom (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
    rw [hroot z hz]
    exact hv
  apply roots_map_of_multiplicity_bounds
  · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
  · exact (hinj β hβ).mono (fun z hz => hdom z hz)
  · intro z hz
    have heval : (F β).eval (Φ β z) = mobius β v := by
      rw [hcomp z (hdom z hz) β hβ, hroot z hz]
    rw [fiber_rootMultiplicity_eq (F 0) hdeg₀ z v (hroot z hz),
      fiber_rootMultiplicity_eq (F β) hdegβ (Φ β z) (mobius β v) heval]
    have H := critical_multiplicity_along_source_trajectory n hn F (fun t => Φ t z)
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
      hF hder (hΦ z (hdom z hz)) β hβ
    rw [hΦ0 z (hdom z hz)] at H
    omega

theorem image_fiber_of_roots_map (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (φ : ℂ → ℂ) (v w : ℂ)
    (hmap : (p - C v).roots.map φ = (q - C w).roots) :
    φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
  ext y
  have hp' := fiber_polynomial_ne_zero p hp v
  have hq' := fiber_polynomial_ne_zero q hq w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzroot : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
    have hyroot : φ z ∈ (q - C w).roots := hmap ▸ Multiset.mem_map_of_mem φ hzroot
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hq').mp hyroot
  · intro hy
    have hyroot : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
    rw [← hmap] at hyroot
    obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.mp hyroot
    refine ⟨z, ?_, hzy⟩
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hp').mp hz

end EHP
end

-- ==== EHP.Deformation.SourceDerivative
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith

theorem source_family_derivative_ne_zero (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    deriv (Φ β) z ≠ 0 := by
  obtain ⟨K, _, hlow⟩ := source_family_bilipschitz n hn F R hR Φ hF hder hΦ0 hΦ hcomp β hβ
  apply derivative_ne_zero_of_lower_lipschitz (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
    (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
    K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
  exact fun w hw => hlow w z hw hz

end EHP
end

-- ==== EHP.Deformation.Jacobian
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- The spatial derivative satisfies the variational equation, also at
critical points of the initial polynomial. -/
theorem source_jacobian_hasDerivAt (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    HasDerivAt (fun t => deriv (Φ t) z)
      ((deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z) β := by
  let U := ball (0 : ℂ) R
  let V := {z | R * ‖(F 0).eval z‖ < 1}
  let g : ℂ → ℂ → ℂ := fun t w => (deformationQuotient (F t)).eval (Φ t w)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have hg (t : ℂ) (ht : t ∈ U) : AnalyticOnNhd ℂ (g t) V := by
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (deformationQuotient (F t))).comp
      (han t ht) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) U := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  have hb (t : ℂ) (ht : t ∈ U) :
      ∃ s ∈ 𝓝 t, ∃ B : ℝ, ∀ u ∈ s, ∀ w ∈ V, ‖g u w‖ ≤ B := by
    obtain ⟨r, htr, hrR⟩ := exists_between (show ‖t‖ < R by simpa [U] using ht)
    obtain ⟨B, hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ hF hcoeff hcomp
    refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa using htr), B, ?_⟩
    exact fun u hu w hw => hB u (ball_subset_closedBall hu) w hw
  have H := parameter_derivative_of_spatial_derivative Φ g U V hU hV han hg
    (fun t ht w hw => hΦ w hw t ht) hb β z hβ hz
  have hgder := ((deformationQuotient (F β)).hasDerivAt (Φ β z)).comp z
    (han β hβ z hz).differentiableAt.hasDerivAt
  simpa only [show deriv (g β) z =
    (deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z from hgder.deriv] using H

theorem source_jacobian_analyticOnNhd (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    AnalyticOnNhd ℂ (fun t => deriv (Φ t) z) (ball (0 : ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro β hβ
  exact (source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han β z hβ hz
    ).differentiableAt.differentiableWithinAt

end EHP
end

-- ==== EHP.Deformation.SquareRoot
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt

/-- A nonvanishing holomorphic function on a disk with value one at
the center has a holomorphic square root normalized to one there. -/
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]

/-- The normalized square root needed in the parameter Parseval
argument exists at every source point in the common neighborhood,
including all critical points. -/
theorem exists_source_jacobian_square_root (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R,
        H β ^ 2 = deriv (Φ β) z ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖deriv (Φ β) z‖ := by
  apply exists_normalized_analytic_square_root (fun β => deriv (Φ β) z) R hR
    (source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z hz)
    (fun β hβ => source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp han β z hβ hz)
  have hV : IsOpen {w | R * ‖(F 0).eval w‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have he : Φ 0 =ᶠ[𝓝 z] fun w => w := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact hΦ0 w hw
  simpa only [deriv_id''] using he.deriv_eq

end EHP
end

-- ==== EHP.ExteriorJacobian
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)

theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring

theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm

theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp

/-- The square root entering the exterior coefficient formula is an
actual analytic function on the disk. Its constant and linear terms
are fixed by normalization, and no branch is selected pointwise. -/
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩

end EHP
end

-- ==== EHP.WeightedConformalLength
section
open MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- Pushing the pulled-back image length forward recovers exactly the
geometric length measure on the image. -/
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩

/-- Weighted arclength substitution for an injective conformal map on a
compact set. No regularity of the set itself is imposed. -/
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)

end EHP
end

-- ==== EHP.RegularCovering
section
open Polynomial Topology Filter
open scoped Topology

namespace EHP

/-- A polynomial is a local homeomorphism above every regular value. -/
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- The full inverse image, with every sheet included, is a finite covering
away from the critical values. -/
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p

/-- The derivative of any inverse chart is the reciprocal of the
polynomial derivative at its preimage. -/
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)

end EHP
end

-- ==== EHP.InverseLength
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- The sum over distinct preimages in the inverse-image length formula.
At a critical preimage the reciprocal modulus is interpreted in ENNReal. -/
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹

section Branches

variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)

def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)

theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw

theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq

theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv

theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩

theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw

theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm

theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm

end Branches

/-- Borel pieces of a compact set remain Borel under an injective
continuous parameterization. -/
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)

/-- A local inverse-image formula on Borel pieces, so that different
covering neighborhoods may subsequently be joined without overlap. -/
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)

/-- In a single covering neighborhood all sheets contribute to the
geometric inverse-image length. -/
theorem inverse_length_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) :
    μH[1] (p.eval ⁻¹' S) = ∫⁻ w in S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' S) =
      ∫⁻ w in S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw))]
    apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e S hbase,
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e S hbase)
      (fun i => (hS.image_of_continuousOn (hcont i)).measurableSet)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) S :=
      p.derivative.continuous.comp_continuousOn (hcont i)
    exact hc.enorm.inv.aemeasurable hS.measurableSet

end EHP
end

-- ==== EHP.InverseLengthGlobal
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Length of the inverse image, viewed as a measure on the target. -/
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))

theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]

/-- Local equality of restrictions determines a measure on a Lindelof set. -/
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)

theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w

theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv

theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable

/-- Equality of the inverse-image length measure and the inverse-speed
density on the whole set of regular values. -/
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA

/-- The inverse-image arclength formula holds at critical levels as well.
The finitely many critical values and all their finite fibers have zero
one-dimensional Hausdorff measure. -/
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV

theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h

/-- The manuscript's inverse-branch integral for the lemniscate itself,
including all critical-level cases. -/
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)

end EHP
end

-- ==== EHP.CircleIntegral
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Lebesgue measure of a real parameter interval is its geometric length
after the canonical embedding into the complex plane. -/
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩

/-- Arclength substitution on a circular arc shorter than one full turn. -/
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- The common endpoints of the two semicircles are negligible for length. -/
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Integration against geometric arclength on the entire unit circle.
The double occurrence of the endpoints in the real interval has measure zero. -/
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]

/-- Angular integral representation, with distinct inverse points in each fiber. -/
theorem length_eq_inverseSpeed_angle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ t in Set.Icc (-Real.pi) Real.pi,
      inverseSpeed p (Complex.exp (t * Complex.I)) := by
  rw [length_eq_inverseSpeed_circle p hn]
  exact lintegral_unitCircle _ (inverseSpeed_measurable p hn)

end EHP
end

-- ==== EHP.CircleMeanLength
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal

namespace EHP

/-- Angular means use precisely the same normalization as geometric
Hausdorff arclength. Only continuity on the circle is required. -/
theorem lintegral_unitCircle_norm_eq_average (f : ℂ → ℂ)
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun w => ‖f w‖) 0 1) := by
  classical
  let F := (sphere (0 : ℂ) 1).piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn
    isClosed_sphere.measurableSet
  have hF (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : F w = f w := piecewise_eq_of_mem _ _ _ hw
  have hangle (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
  have hc : Continuous (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) :=
    hf.comp_continuous (by fun_prop) hangle
  have hchange := lintegral_unitCircle (fun w => ENNReal.ofReal ‖F w‖)
    hFm.norm.ennreal_ofReal
  have hleft : (∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖F w‖ ∂(μH[1] : Measure ℂ)) =
      ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro w hw
    dsimp only
    rw [hF w hw]
  rw [hleft] at hchange
  have hright : (∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖F (Complex.exp (θ * Complex.I))‖) =
      ∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖f (Complex.exp (θ * Complex.I))‖ := by
    apply lintegral_congr
    intro θ
    rw [hF _ (hangle θ)]
  rw [hright] at hchange
  have havg : Real.circleAverage (fun w => ‖f w‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f (Complex.exp (θ * Complex.I))‖ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => ‖f (circleMap 0 1 θ)‖)]
    simp only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
      smul_eq_mul, circleMap, Complex.ofReal_one, one_mul]
  rw [hchange, havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun θ => norm_nonneg _)).symm

end EHP
end

-- ==== EHP.CircleParseval
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators

namespace EHP

/-- Fourier coefficients on a geometric circle, with normalized angular
measure. The index is initially integral; holomorphy removes the negative
indices in the later coefficient formula. -/
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k

theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp

theorem circleFourierCoeff_zero (f : ℂ → ℂ) (r : ℝ) :
    circleFourierCoeff f r 0 = Real.circleAverage f 0 r := by
  rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, one_div]

theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]

theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp

theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]

theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]

/-- Parseval for an analytic function, with the actual Taylor
coefficients at zero and the correct powers of the circle radius. -/
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring

end EHP
end

-- ==== EHP.Deformation.ParameterParseval
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators

namespace EHP

theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
      Real.circleAverage (fun β => ‖J β‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)

/-- Pointwise parameter Parseval for the actual derivative norm which
appears in the geometric length formula. No coefficient or integral
identity is postulated. -/
theorem source_parameter_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      (∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) ∧
      (∀ r : ℝ, 0 < r → r < R →
        HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
          (Real.circleAverage (fun β => ‖deriv (Φ β) z‖) 0 r)) ∧
      deriv H 0 = (deformationQuotient (F 0)).derivative.eval z / 2 := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_source_jacobian_square_root n hn F R hR Φ
    hF hder hΦ0 hΦ hcomp han z hz
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  refine ⟨H, hH0, hHa, fun β hβ => (hH β hβ).1,
    fun r hr hrR => square_root_circle_parseval (fun β => deriv (Φ β) z) H R r hr hrR hHa
      (fun β hβ => (hH β hβ).1), ?_⟩
  have hJ0 : deriv (Φ 0) z = 1 := by
    rw [← (hH 0 h0).1, hH0, one_pow]
  have hJ := source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han 0 z h0 hz
  rw [hΦ0 z hz, hJ0, mul_one] at hJ
  have hsq := (hHa 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun β => deriv (Φ β) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact (hH β hβ).1
  have hsqJ := hsq.congr_of_eventuallyEq he.symm
  have hEq := hsqJ.unique hJ
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at hEq
  exact (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by simpa only [mul_comm] using hEq)

end EHP
end

-- ==== EHP.ExteriorLevelLength
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real

namespace EHP

theorem mul_unitCircle_image (r : ℝ) (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
  · intro hw
    have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp

theorem exterior_level_length_eq_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (r : ℝ) (hr : 1 < r) :
    μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} =
      ENNReal.ofReal (2 * Real.pi * r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹) := by
  let f : ℂ → ℂ := fun z => inverseFromMultiplier g ((r : ℂ) * z)
  let df : ℂ → ℂ := fun z => exteriorJacobian g (((r : ℂ) * z)⁻¹) * (r : ℂ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * z‖ = r := by
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
  have hinv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((r : ℂ) * z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_inv, hnorm z hz]
    exact (inv_lt_one₀ hr0).mpr hr
  have hder (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : HasStrictDerivAt f (df z) z := by
    have hd := (inverseFromMultiplier_hasDerivAt g hga ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr)).comp z ((hasDerivAt_id z).const_mul (r : ℂ))
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ f z := (inverseFromMultiplier_analyticAt g ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr) hga).comp (f := fun z : ℂ => (r : ℂ) * z) hm
    have hd' : HasDerivAt f (df z) z := by simpa only [f, df, mul_one] using! hd
    rw [← hd'.deriv]
    exact ha.hasStrictDerivAt
  have hdf (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : df z ≠ 0 :=
    mul_ne_zero (exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hinv z hz)) hrc
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hinj : InjOn f (sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrc (hi (by change 1 < ‖(r : ℂ) * z‖; rw [hnorm z hz]; exact hr)
      (by change 1 < ‖(r : ℂ) * w‖; rw [hnorm w hw]; exact hr) he)
  have him : f '' sphere (0 : ℂ) 1 = {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
    rw [exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg) r hr]
    dsimp only [f]
    rw [← image_image, mul_unitCircle_image r hr0]
  have hmeasure := hausdorffMeasure_image_eq_lintegral_deriv f df (sphere (0 : ℂ) 1)
    (isCompact_sphere 0 1) (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hder hdf
  rw [him] at hmeasure
  have hdfc : ContinuousOn df (sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have hm0 : (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; exact hr0)
    have hdi : AnalyticAt ℂ (fun z : ℂ => ((r : ℂ) * z)⁻¹) z := hm.inv hm0
    exact (((exteriorJacobian_analytic g hga _ (hinv z hz)).comp
      (f := fun z : ℂ => ((r : ℂ) * z)⁻¹) hdi).mul analyticAt_const).continuousAt.continuousWithinAt
  have hmean : Real.circleAverage (fun z => ‖df z‖) 0 1 =
      r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹ := by
    calc
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z⁻¹)‖) 0 1 := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        intro z _
        simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          mul_inv_rev, smul_eq_mul, mul_comm]
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖) 0 1 := by
        rw [Real.circleAverage_zero_one_congr_inv
          (f := fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖)]
      _ = _ := by
        conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
        simp only [Complex.ofReal_inv, add_zero]
  rw [hmeasure]
  have hm : (∫⁻ z in sphere (0 : ℂ) 1, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖) 0 1) := by
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using
      lintegral_unitCircle_norm_eq_average df hdfc
  rw [hm, hmean]
  congr 1
  ring

end EHP
end

end

namespace EHP
open Polynomial

theorem bivariateEval_homogenized_sum9 (p : ℂ[X]) (hd : p.natDegree = 9) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y =
      ∑ k ∈ Finset.range (9+1), p.coeff k * t^(9-k) * y^k := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hd]
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
  · intro k hk hnk
    rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]

end EHP
open Polynomial
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro q hq hd hcv g hg0 hga hg r hr
  have h := EHP.exterior_level_length_eq_mean q hq (by omega) hcv g hg0 hga
    (fun t ht => by rw [EHP.bivariateEval_homogenized_sum9 q hd]; exact hg t ht) r hr
  rw [hd] at h
  exact h
