import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cubicSubspace (d : ℕ) :
    Submodule ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) where
  carrier := {B | (∀ u v, B u v = B v u) ∧
    ∀ u v w, ⟪B u v, w⟫_ℝ = ⟪v, B u w⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    rintro B D ⟨hB, hB'⟩ ⟨hD, hD'⟩
    exact ⟨fun u v ↦ by simp [hB u v, hD u v],
      fun u v w ↦ by simp [inner_add_left, inner_add_right, hB', hD']⟩
  smul_mem' := by
    rintro a B ⟨hB, hB'⟩
    exact ⟨fun u v ↦ by simp [hB u v],
      fun u v w ↦ by simp [real_inner_smul_left, real_inner_smul_right, hB']⟩

abbrev Cubic (d : ℕ) : Type := cubicSubspace d

section

instance cubicNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Cubic d) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicNormedSpace (d : ℕ) : NormedSpace ℝ (Cubic d) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicMulAction (d : ℕ) : MulAction ℝ (Cubic d) :=
  (cubicNormedSpace d).toModule.toDistribMulAction.toMulAction

end

variable {d : ℕ}

def K (c : (Cubic d)) (u v : (Space d)) : (Space d) := c.val u v

noncomputable abbrev midpointTime : ℝ := 1 / 2

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

@[simp] theorem K_smul_left (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c (r • u) v = r • K c u v := by simp [K]

@[simp] theorem K_smul_right (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c u (r • v) = r • K c u v := by simp [K]

@[simp] theorem K_neg_left (c : (Cubic d)) (u v : (Space d)) : K c (-u) v = -K c u v := by simp [K]

@[simp] theorem K_neg_right (c : (Cubic d)) (u v : (Space d)) : K c u (-v) = -K c u v := by simp [K]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem hasStrictFDerivAt_acceleration_zero {C : (Space d) → Cubic d} {p : (Space d)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    HasStrictFDerivAt (𝕜 := ℝ) (fun z : (Space d) × (Space d) ↦ -σ • K (C z.1) z.2 z.2) 0 (p, 0) := by
  let z₀ : (Space d) × (Space d) := (p, 0)
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) («E» := Cubic d)
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C p) inc
  have hc₀ := HasStrictFDerivAt.comp (𝕜 := ℝ) (f := C)
    (g := fun c : Cubic d => inc c) (f' := fderiv ℝ C p) (g' := inc)
    p hinc (hC.hasStrictFDerivAt one_ne_zero)
  have hc := hc₀.comp (f := fun z : (Space d) × (Space d) => z.1) z₀ (hasStrictFDerivAt_fst (𝕜 := ℝ))
  have hv := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z₀)
  apply (((hc.clm_apply hv).clm_apply hv).const_smul (-σ)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [z₀, inc]

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem velocity_secant_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖v t - (x 1 - x 0)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hvi : IntervalIntegrable v volume 0 1 :=
    hvc.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : (∫ s in (0 : ℝ)..1, v s) = x 1 - x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hvi
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
  have hid : (∫ s in (0 : ℝ)..1, (v t - v s)) = v t - (x 1 - x 0) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hvi,
      intervalIntegral.integral_const, hFTC]
    simp
  rw [← hid]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1, ‖v t - v s‖ ≤ M := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      have hs'' : s ∈ Ioc (0 : ℝ) 1 := by simpa using hs
      exact ⟨le_of_lt hs''.1, hs''.2⟩
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hv u hu).hasDerivWithinAt) ha (convex_Icc (0 : ℝ) 1) hs' ht
    have hdist : ‖t - s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1, hs'.2], by linarith [ht.2, hs'.1]⟩
    exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem position_chord_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - ((1 - t) • x 0 + t • x 1)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  let y : ℝ → V := fun s ↦ x s - (x 0 + s • (x 1 - x 0))
  have hy : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt y (v s - (x 1 - x 0)) (Icc (0 : ℝ) 1) s := by
    intro s hs
    simpa [y] using ((hx s hs).fun_sub ((hasDerivAt_id s).smul_const (x 1 - x 0) |>.const_add (x 0))).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s - (x 1 - x 0)‖ ≤ M :=
    fun s hs ↦ velocity_secant_bound x v a M hx hv ha s hs
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy hb
    (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  have hform : y t - y 0 = x t - ((1 - t) • x 0 + t • x 1) := by
    dsimp [y]
    module
  rw [hform] at hmean
  have hdist : ‖t - 0‖ ≤ (1 : ℝ) := by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))

theorem dirichlet_velocity_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ M := by
  simpa only [hx0, hx1, sub_self, sub_zero] using
    velocity_secant_bound x v a M hx hv ha t ht

theorem dirichlet_position_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x t‖ ≤ M := by
  simpa only [hx0, hx1, smul_zero, add_zero, sub_zero] using
    position_chord_bound x v a M hx hv ha t ht

theorem dirichlet_unique (x v : ℝ → V)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v 0 t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm
    (dirichlet_position_bound x v (fun _ ↦ 0) 0 hx hv (by simp) hx0 hx1 t ht)
    (norm_nonneg _)

end EuclideanMidpointRigidity
end

section

open Set MeasureTheory

noncomputable section

namespace EuclideanMidpointRigidity

abbrev UnitInterval := Icc (0 : ℝ) 1
abbrev AccelerationCurve (dim : ℕ) := C(UnitInterval, Space dim)
abbrev PhaseCurve (dim : ℕ) := C(UnitInterval, Space dim × Space dim)

variable {dim : ℕ}

def pathExtend (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  f (projIcc 0 1 (by norm_num) t)

theorem continuous_pathExtend (f : (AccelerationCurve dim)) : Continuous (pathExtend f) :=
  f.continuous.comp continuous_projIcc

theorem pathExtend_mem (f : (AccelerationCurve dim)) (t : ℝ) (ht : t ∈ UnitInterval) :
    pathExtend f t = f ⟨t, ht⟩ := by simp [pathExtend, projIcc_of_mem, ht]

def pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) := ∫ s in (0 : ℝ)..t, pathExtend f s

theorem hasDerivAt_pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathPrimitive f) (pathExtend f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathExtend f).intervalIntegrable _ _)
    (continuous_pathExtend f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathExtend f).continuousAt

theorem continuous_pathPrimitive (f : (AccelerationCurve dim)) : Continuous (pathPrimitive f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pathPrimitive f t).continuousAt

def pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  ∫ s in (0 : ℝ)..t, pathPrimitive f s

theorem hasDerivAt_pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathSecondPrimitive f) (pathPrimitive f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathPrimitive f).intervalIntegrable _ _)
    (continuous_pathPrimitive f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathPrimitive f).continuousAt

def greenPosition (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathSecondPrimitive f t - t • pathSecondPrimitive f 1

def greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathPrimitive f t - pathSecondPrimitive f 1

theorem hasDerivAt_greenPosition (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenPosition f) (greenVelocity f t) t := by
  convert! (hasDerivAt_pathSecondPrimitive f t).fun_sub
    ((hasDerivAt_id t).smul_const (pathSecondPrimitive f 1)) using 1
  simp [greenVelocity]

theorem hasDerivAt_greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenVelocity f) (pathExtend f t) t :=
  (hasDerivAt_pathPrimitive f t).sub_const _

@[simp] theorem greenPosition_zero (f : (AccelerationCurve dim)) : greenPosition f 0 = 0 := by
  simp [greenPosition, pathSecondPrimitive]

@[simp] theorem greenPosition_one (f : (AccelerationCurve dim)) : greenPosition f 1 = 0 := by
  simp [greenPosition]

def greenPath (f : (AccelerationCurve dim)) : (PhaseCurve dim) :=
  ⟨fun t => (greenPosition f t, greenVelocity f t),
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenPosition f t).continuousAt).prodMk
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenVelocity f t).continuousAt)).comp
      continuous_subtype_val⟩

theorem norm_greenPath_le (f : (AccelerationCurve dim)) : ‖greenPath f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change max ‖greenPosition f t‖ ‖greenVelocity f t‖ ≤ ‖f‖
  apply max_le
  · exact dirichlet_position_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property
  · exact dirichlet_velocity_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property

theorem pathPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (f+g) t = pathPrimitive f t + pathPrimitive g t := by
  exact intervalIntegral.integral_add
    ((continuous_pathExtend f).intervalIntegrable _ _) ((continuous_pathExtend g).intervalIntegrable _ _)

theorem pathPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (r • f) t = r • pathPrimitive f t := by
  exact intervalIntegral.integral_smul r _

theorem pathSecondPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (f+g) t = pathSecondPrimitive f t + pathSecondPrimitive g t := by
  simp only [pathSecondPrimitive, pathPrimitive_add]
  exact intervalIntegral.integral_add
    ((continuous_pathPrimitive f).intervalIntegrable _ _) ((continuous_pathPrimitive g).intervalIntegrable _ _)

theorem pathSecondPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (r • f) t = r • pathSecondPrimitive f t := by
  simp only [pathSecondPrimitive, pathPrimitive_smul, intervalIntegral.integral_smul]

def greenLinear : (AccelerationCurve dim) →ₗ[ℝ] (PhaseCurve dim) where
  toFun := greenPath
  map_add' f g := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_add, pathSecondPrimitive_add] <;> module
  map_smul' r f := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_smul, pathSecondPrimitive_smul] <;> module

def greenOperator : (AccelerationCurve dim) →L[ℝ] (PhaseCurve dim) :=
  greenLinear.mkContinuous 1 (fun f => by
    change ‖greenPath f‖ ≤ 1 * ‖f‖
    simpa using norm_greenPath_le f)

@[simp] theorem greenOperator_apply (f : (AccelerationCurve dim)) (t : UnitInterval) :
    greenOperator f t = (greenPosition f t, greenVelocity f t) := rfl

theorem norm_greenOperator_le : ‖greenOperator (dim := dim)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖greenPath f‖ ≤ 1 * ‖f‖
  simpa using norm_greenPath_le f

end EuclideanMidpointRigidity
end
end

section

open Set Metric

namespace EuclideanMidpointRigidity
variable {d : ℕ}

def IsGeodesicSegment (C : (Space d) → (Cubic d)) (σ : ℝ) (γ v : ℝ → (Space d)) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (v t) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-σ • K (C (γ t)) (v t) (v t)) t)

def IsShortGeodesic (C : (Space d) → (Cubic d)) (σ : ℝ) (p : (Space d)) (r : ℝ)
    (P Q : (Space d)) (γ v : ℝ → (Space d)) : Prop :=
  IsGeodesicSegment C σ γ v ∧ γ 0 = P ∧ γ 1 = Q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - p‖ < r ∧ ‖v t‖ < r

def IsCanonicalLocalMidpoint (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) (σ : ℝ)
    (p : (Space d)) (r : ℝ) (W : Set ((Space d) × (Space d))) (A : (Space d) → (Space d) → (Space d)) : Prop :=
  0 < r ∧ ball p r ⊆ Ω ∧ IsOpen W ∧ (p, p) ∈ W ∧
  ∀ P Q, (P, Q) ∈ W → ∃ γ v,
    IsShortGeodesic C σ p r P Q γ v ∧ A P Q = γ midpointTime ∧
    ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
      ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t ∧ v' t = v t

def LocalMidpointInvariance (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) : Prop :=
  ∀ p ∈ Ω, ∃ rPlus rMinus W APlus AMinus,
    IsCanonicalLocalMidpoint Ω C 1 p rPlus W APlus ∧
    IsCanonicalLocalMidpoint Ω C (-1) p rMinus W AMinus ∧
    ∀ P Q, (P, Q) ∈ W → APlus P Q + AMinus P Q = P + Q

def ArbitrarilyShortComplementaryPairs (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ P Q,
    P ∈ ball p δ → Q ∈ ball p δ → ∃ γPlus vPlus γMinus vMinus,
      IsShortGeodesic C 1 p r P Q γPlus vPlus ∧
      IsShortGeodesic C (-1) p r P Q γMinus vMinus ∧
      γPlus (1/2) + γMinus (1/2) = P + Q

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped NNReal

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

noncomputable section

section PathContraction

variable {T V W : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def BallPath (p : V) (r : ℝ) := closedBall (ContinuousMap.const T p) r

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem path_mem_ball {p : V} {r : ℝ} (y : BallPath (T := T) p r) (t : T) :
    y.1 t ∈ closedBall p r := by
  exact (ContinuousMap.dist_apply_le_dist t).trans y.2

def composeBallPath {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y : BallPath (T := T) p r) : C(T, W) :=
  ⟨F ∘ y.1, hF.continuousOn.comp_continuous y.1.continuous (path_mem_ball y)⟩

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_dist {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y z : BallPath (T := T) p r) :
    dist (composeBallPath hF y) (composeBallPath hF z) ≤ L * dist y z := by
  apply (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg (dist_nonneg))).mpr
  intro t
  exact (hF.dist_le_mul (y.1 t) (path_mem_ball y t) (z.1 t) (path_mem_ball z t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) L.coe_nonneg)

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_norm {p : V} {r : ℝ} (hr : 0 ≤ r)
    {F : V → W} {L : ℝ≥0} (hF : LipschitzOnWith L F (closedBall p r)) (hFp : F p = 0)
    (y : BallPath (T := T) p r) : ‖composeBallPath hF y‖ ≤ L * r := by
  apply (ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hr)).mpr
  intro t
  have h := hF.dist_le_mul (y.1 t) (path_mem_ball y t) p (mem_closedBall_self hr)
  have h' : ‖F (y.1 t)‖ ≤ L * dist (y.1 t) p := by simpa [hFp] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (path_mem_ball y t) L.coe_nonneg)

theorem exists_unique_green_path
    (G : C(T, W) →L[ℝ] C(T, V)) (p : V) (r : ℝ) (hr : 0 ≤ r)
    (F : V → W) (L : ℝ≥0) (hF : LipschitzOnWith L F (closedBall p r))
    (hFp : F p = 0) (hsmall : ‖G‖ * (L : ℝ) ≤ 1 / 2)
    (a : C(T, V)) (ha : dist a (ContinuousMap.const T p) ≤ r / 2) :
    ∃! y : BallPath (T := T) p r, y.1 = a + G (composeBallPath hF y) := by
  have hmaps (y : BallPath (T := T) p r) :
      a + G (composeBallPath hF y) ∈ closedBall (ContinuousMap.const T p) r := by
    have hb := G.le_opNorm (composeBallPath hF y)
    have hc := composeBallPath_norm hr hF hFp y
    have hbound : ‖G (composeBallPath hF y)‖ ≤ r / 2 := by
      calc
        ‖G (composeBallPath hF y)‖ ≤ ‖G‖ * ‖composeBallPath hF y‖ := hb
        _ ≤ ‖G‖ * (L * r) := mul_le_mul_of_nonneg_left hc (norm_nonneg G)
        _ ≤ r / 2 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hr]
    calc
      dist (a + G (composeBallPath hF y)) (ContinuousMap.const T p)
          ≤ dist (a + G (composeBallPath hF y)) a + dist a (ContinuousMap.const T p) :=
        dist_triangle _ _ _
      _ = ‖G (composeBallPath hF y)‖ + dist a (ContinuousMap.const T p) := by simp
      _ ≤ r := by linarith
  let f : BallPath (T := T) p r → BallPath (T := T) p r := fun y =>
    ⟨a + G (composeBallPath hF y), hmaps y⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist (a + G (composeBallPath hF y)) (a + G (composeBallPath hF z)) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist y z
    rw [dist_add_left]
    calc
      dist (G (composeBallPath hF y)) (G (composeBallPath hF z))
          ≤ ‖G‖ * dist (composeBallPath hF y) (composeBallPath hF z) := by
            simpa only [dist_eq_norm, map_sub] using
              G.le_opNorm (composeBallPath hF y - composeBallPath hF z)
      _ ≤ ‖G‖ * (L * dist y z) :=
        mul_le_mul_of_nonneg_left (composeBallPath_dist hF y z) (norm_nonneg G)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y z := by
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x := y) (y := z))]
  let : Nonempty (BallPath (T := T) p r) := ⟨⟨ContinuousMap.const T p, mem_closedBall_self hr⟩⟩
  let : CompleteSpace (BallPath (T := T) p r) := isClosed_closedBall.completeSpace_coe
  refine ⟨hf.fixedPoint f, ?_, ?_⟩
  · exact (congrArg Subtype.val hf.fixedPoint_isFixedPt).symm
  · intro y hy
    apply hf.fixedPoint_unique
    apply Subtype.ext
    exact hy.symm

end PathContraction

def affinePhase (P Q : (Space dim)) : (PhaseCurve dim) :=
  ⟨fun t => (P + (t : ℝ) • (Q - P), Q - P), by fun_prop⟩

theorem affinePhase_near (p P Q : (Space dim)) {r : ℝ} (hr : 0 ≤ r)
    (hP : dist P p ≤ r / 8) (hQ : dist Q p ≤ r / 8) :
    dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
  have hd : ‖Q - P‖ ≤ r / 4 := by
    calc
      ‖Q - P‖ = dist Q P := (dist_eq_norm Q P).symm
      _ ≤ dist Q p + dist p P := dist_triangle _ _ _
      _ ≤ r / 4 := by rw [dist_comm p P]; linarith
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ r / 2)).mpr
  intro t
  change max (dist (P + (t : ℝ) • (Q - P)) p) (dist (Q-P) 0) ≤ r / 2
  apply max_le
  · calc
      dist (P + (t : ℝ) • (Q - P)) p
          ≤ dist (P + (t : ℝ) • (Q - P)) P + dist P p := dist_triangle _ _ _
      _ = (t : ℝ) * ‖Q - P‖ + dist P p := by
        simp [norm_smul, abs_of_nonneg t.property.1]
      _ ≤ r / 2 := by
        have ht := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (Q-P))
        nlinarith
  · simpa using hd.trans (by linarith : r / 4 ≤ r / 2)

def bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  P + t • (Q-P) + greenPosition a t

def bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  Q-P + greenVelocity a t

@[simp] theorem bvpPosition_zero (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 0 = P := by simp [bvpPosition]

@[simp] theorem bvpPosition_one (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 1 = Q := by simp [bvpPosition]

theorem hasDerivAt_bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpPosition P Q a) (bvpVelocity P Q a t) t := by
  unfold bvpPosition bvpVelocity
  simpa only [id_eq, zero_add, one_smul] using
    ((hasDerivAt_const t P).fun_add ((hasDerivAt_id t).smul_const (Q-P))).fun_add
      (hasDerivAt_greenPosition a t)

theorem hasDerivAt_bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpVelocity P Q a) (pathExtend a t) t := by
  unfold bvpVelocity
  simpa only [zero_add] using
    (hasDerivAt_const t (Q-P)).fun_add (hasDerivAt_greenVelocity a t)

theorem fixed_green_isGeodesic (C : (Space dim) → (Cubic dim)) (σ : ℝ) (p P Q : (Space dim)) (r : ℝ)
    {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    (y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r)
    (hy : y.1 = affinePhase P Q + greenOperator (composeBallPath hF y)) :
    IsGeodesicSegment C σ (bvpPosition P Q (composeBallPath hF y))
      (bvpVelocity P Q (composeBallPath hF y)) ∧
    ∀ t (ht : t ∈ UnitInterval),
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
  have hpath (t : ℝ) (ht : t ∈ UnitInterval) :
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
    simpa [affinePhase, bvpPosition, bvpVelocity, greenOperator_apply] using
      (congrArg (fun z : (PhaseCurve dim) => z ⟨t, ht⟩) hy).symm
  refine ⟨⟨fun t _ => hasDerivAt_bvpPosition P Q _ t, ?_⟩, hpath⟩
  intro t ht
  have hacc : pathExtend (composeBallPath hF y) t =
      -σ • K (C (bvpPosition P Q (composeBallPath hF y) t))
        (bvpVelocity P Q (composeBallPath hF y) t)
        (bvpVelocity P Q (composeBallPath hF y) t) := by
    rw [pathExtend_mem _ t ht]
    change -σ • K (C (y.1 ⟨t, ht⟩).1) (y.1 ⟨t, ht⟩).2 (y.1 ⟨t, ht⟩).2 = _
    rw [← hpath t ht]
  simpa only [hacc] using hasDerivAt_bvpVelocity P Q (composeBallPath hF y) t

def segmentPhasePath {C : (Space dim) → (Cubic dim)} {σ : ℝ} {γ v : ℝ → (Space dim)}
    (hg : IsGeodesicSegment C σ γ v) : (PhaseCurve dim) :=
  ⟨fun t => (γ t, v t),
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn γ UnitInterval from fun t ht => (hg.1 t ht).continuousAt.continuousWithinAt)).prodMk
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn v UnitInterval from fun t ht => (hg.2 t ht).continuousAt.continuousWithinAt))⟩

theorem short_path_mem {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    segmentPhasePath h.1 ∈ closedBall (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) r := by
  apply (ContinuousMap.dist_le hr).mpr
  intro t
  change max (dist (γ t) p) (dist (v t) 0) ≤ r
  apply max_le
  · simpa only [dist_eq_norm] using (h.2.2.2 t t.property).1.le
  · simpa using (h.2.2.2 t t.property).2.le

theorem actual_geodesic_is_fixed {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
      ⟨segmentPhasePath h.1, short_path_mem hr h⟩
    y.1 = affinePhase P Q + greenOperator (composeBallPath hF y) := by
  let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath h.1, short_path_mem hr h⟩
  let a := composeBallPath hF y
  let xdiff := fun t => γ t - bvpPosition P Q a t
  let vdiff := fun t => v t - bvpVelocity P Q a t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xdiff (vdiff t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vdiff 0 t := by
    have he : pathExtend a t = -σ • K (C (γ t)) (v t) (v t) := by
      rw [pathExtend_mem a t ht]
      rfl
    simpa only [he, sub_self, vdiff, Pi.sub_apply] using (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
  have h0 : xdiff 0 = 0 := by simp [xdiff, h.2.1]
  have h1 : xdiff 1 = 0 := by simp [xdiff, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : γ t = bvpPosition P Q a t := by
    exact sub_eq_zero.mp (dirichlet_unique xdiff vdiff hx hv h0 h1 t ht)
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : v t = bvpVelocity P Q a t := by
    have hb := dirichlet_velocity_bound xdiff vdiff (fun _ => (0 : (Space dim))) 0
      hx hv (by simp) h0 h1 t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  change y.1 = _
  ext t : 1
  apply Prod.ext
  · change γ t = bvpPosition P Q a t
    exact hpos t t.property
  · change v t = bvpVelocity P Q a t
    exact hvel t t.property

theorem exists_unique_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ r > (0 : ℝ), r ≤ η ∧ ∃ δ > (0 : ℝ), ∀ P Q,
      P ∈ ball p δ → Q ∈ ball p δ → ∃ γ v,
        IsShortGeodesic C σ p r P Q γ v ∧
        ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
          ∀ t ∈ UnitInterval, γ' t = γ t ∧ v' t = v t := by
  let F : (Space dim × Space dim) → (Space dim) := fun z => -σ • K (C z.1) z.2 z.2
  have hFp : F (p, 0) = 0 := by simp [F, K]
  obtain ⟨S, hS, hLip⟩ := (hasStrictFDerivAt_acceleration_zero hC σ).exists_lipschitzOnWith_of_nnnorm_lt (1 / 4 : ℝ≥0) (by norm_num)
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let r := min (ε / 2) η
  have hr : 0 < r := lt_min (by positivity) hη
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrη : r ≤ η := min_le_right _ _
  have hFr : LipschitzOnWith (1 / 4 : ℝ≥0) F (closedBall (p, (0 : (Space dim))) r) :=
    hLip.mono (fun z hz => hεS (lt_of_le_of_lt hz hrε))
  refine ⟨r, hr, hrη, r / 16, by positivity, ?_⟩
  intro P Q hP hQ
  have ha : dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 4 := by
    have h := affinePhase_near p P Q (r := r / 2) (by positivity)
      (by change dist P p < r / 16 at hP; linarith)
      (by change dist Q p < r / 16 at hQ; linarith)
    linarith
  have hsmall : ‖greenOperator (dim := dim)‖ * ((1 / 4 : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    norm_num
    nlinarith [norm_greenOperator_le (dim := dim)]
  obtain ⟨y, hy, huniq⟩ := exists_unique_green_path greenOperator (p, (0 : (Space dim))) r hr.le
    F (1 / 4) hFr hFp hsmall (affinePhase P Q) (ha.trans (by linarith))
  let a := composeBallPath hFr y
  let γ := bvpPosition P Q a
  let v := bvpVelocity P Q a
  obtain ⟨hgeom, hpath⟩ := fixed_green_isGeodesic C σ p P Q r hFr y hy
  have hGbound : ‖greenOperator a‖ ≤ r / 4 := by
    have hn := composeBallPath_norm hr.le hFr hFp y
    have hg := norm_greenPath_le a
    change ‖greenPath a‖ ≤ r / 4
    norm_num at hn
    exact hg.trans (by simpa [a, div_eq_mul_inv, mul_comm] using hn)
  have hnear : dist y.1 (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
    rw [hy]
    calc
      dist (affinePhase P Q + greenOperator a) (ContinuousMap.const UnitInterval (p, (0 : (Space dim))))
          ≤ dist (affinePhase P Q + greenOperator a) (affinePhase P Q) +
            dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := dist_triangle _ _ _
      _ = ‖greenOperator a‖ + dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := by simp
      _ ≤ r / 2 := by linarith
  have hshort : IsShortGeodesic C σ p r P Q γ v := by
    refine ⟨hgeom, bvpPosition_zero P Q a, bvpPosition_one P Q a, ?_⟩
    intro t ht
    have hb := (ContinuousMap.dist_apply_le_dist (f := y.1)
      (g := ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ⟨t, ht⟩).trans hnear
    rw [← hpath t ht] at hb
    change max (dist (γ t) p) (dist (v t) 0) ≤ r / 2 at hb
    have hb1 := (max_le_iff.mp hb).1
    have hb2 := (max_le_iff.mp hb).2
    constructor
    · rw [dist_eq_norm] at hb1
      linarith
    · rw [dist_zero_right] at hb2
      linarith
  refine ⟨γ, v, hshort, ?_⟩
  intro γ' v' hg' t ht
  let y' : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath hg'.1, short_path_mem hr.le hg'⟩
  have hfix : y'.1 = affinePhase P Q + greenOperator (composeBallPath hFr y') :=
    actual_geodesic_is_fixed hr.le hFr hg'
  have he : y' = y := huniq y' hfix
  have heval := congrArg (fun z : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r => z.1 ⟨t, ht⟩) he
  change (γ' t, v' t) = y.1 ⟨t, ht⟩ at heval
  rw [← hpath t ht] at heval
  exact ⟨congrArg Prod.fst heval, congrArg Prod.snd heval⟩

end
end EuclideanMidpointRigidity
end

section

open Set Metric

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem IsShortGeodesic.mono_radius {C : (Space dim) → (Cubic dim)} {σ r s : ℝ}
    {p P Q : (Space dim)} {γ v : ℝ → (Space dim)}
    (h : IsShortGeodesic C σ p r P Q γ v) (hrs : r ≤ s) :
    IsShortGeodesic C σ p s P Q γ v := by
  obtain ⟨hg,h0,h1,hb⟩ := h
  refine ⟨hg,h0,h1,fun t ht => ?_⟩
  exact ⟨(hb t ht).1.trans_le hrs, (hb t ht).2.trans_le hrs⟩

theorem arbitrarilyShortPairs_of_canonical
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hlocal : LocalMidpointInvariance Ω C) (hp : p ∈ Ω)
    (hexists : ∀ σ ∈ ({1,-1} : Set ℝ), ∀ r > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
        ∃ γ v, IsShortGeodesic C σ p r P Q γ v) :
    ArbitrarilyShortComplementaryPairs C p := by
  obtain ⟨rp,rm,W,Ap,Am,hAp,hAm,hcomp⟩ := hlocal p hp
  obtain ⟨hrp,_,hW,hpp,hplus⟩ := hAp
  obtain ⟨hrm,_,_,_,hminus⟩ := hAm
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hW (p,p) hpp
  intro r hr
  let s := min r (min rp rm)
  have hs : 0 < s := lt_min hr (lt_min hrp hrm)
  obtain ⟨dp,hdp,hpSol⟩ := hexists 1 (by simp) s hs
  obtain ⟨dm,hdm,hmSol⟩ := hexists (-1) (by simp) s hs
  refine ⟨min e (min dp dm),lt_min he (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  have hPe : P ∈ ball p e := mem_ball.mpr ((mem_ball.mp hP).trans_le (min_le_left _ _))
  have hQe : Q ∈ ball p e := mem_ball.mpr ((mem_ball.mp hQ).trans_le (min_le_left _ _))
  have hPQ : (P,Q) ∈ W := hball (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hPe) (mem_ball.mp hQe))
  have hPp : P ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hQp : Q ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hPm : P ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hQm : Q ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨γp,vp,hgp⟩ := hpSol P Q hPp hQp
  obtain ⟨γm,vm,hgm⟩ := hmSol P Q hPm hQm
  obtain ⟨γp',vp',_,hmp,hup⟩ := hplus P Q hPQ
  obtain ⟨γm',vm',_,hmm,hum⟩ := hminus P Q hPQ
  have heqp := (hup γp vp (hgp.mono_radius ((min_le_right _ _).trans (min_le_left _ _)))
    (1/2) (by norm_num)).1
  have heqm := (hum γm vm (hgm.mono_radius ((min_le_right _ _).trans (min_le_right _ _)))
    (1/2) (by norm_num)).1
  refine ⟨γp,vp,γm,vm,hgp.mono_radius (min_le_left _ _),
    hgm.mono_radius (min_le_left _ _),?_⟩
  rw [heqp,heqm,←hmp,←hmm]
  exact hcomp P Q hPQ

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem exists_arbitrarily_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
      ∃ γ v, IsShortGeodesic C σ p r P Q γ v := by
  obtain ⟨s,hs,hsr,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ r hr
  refine ⟨δ,hδ,fun P Q hP hQ => ?_⟩
  obtain ⟨γ,v,hg,_⟩ := hsol P Q hP hQ
  exact ⟨γ,v,hg.mono_radius hsr⟩

theorem localMidpointInvariance_arbitrarilyShort
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hlocal : LocalMidpointInvariance Ω C) : ArbitrarilyShortComplementaryPairs C p := by
  apply arbitrarilyShortPairs_of_canonical hlocal hp
  intro σ _ r hr
  apply exists_arbitrarily_short_geodesic _ σ r hr
  exact ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)

theorem exists_canonical_local_midpoint {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    ∃ r W A, IsCanonicalLocalMidpoint Ω C σ p r W A := by
  classical
  obtain ⟨η,hη,hηΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  obtain ⟨r,hr,hrη,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ η hη
  let W : Set ((Space dim) × (Space dim)) := ball p δ ×ˢ ball p δ
  let A : (Space dim) → (Space dim) → (Space dim) := fun P Q =>
    if h : (P,Q) ∈ W then (Classical.choose (hsol P Q h.1 h.2)) (1/2) else 0
  refine ⟨r,W,A,hr,fun x hx => hηΩ (ball_subset_ball hrη hx),
    isOpen_ball.prod isOpen_ball,⟨mem_ball_self hδ,mem_ball_self hδ⟩,?_⟩
  intro P Q hPQ
  let sol := hsol P Q hPQ.1 hPQ.2
  refine ⟨Classical.choose sol,Classical.choose (Classical.choose_spec sol),
    (Classical.choose_spec (Classical.choose_spec sol)).1,?_,
    (Classical.choose_spec (Classical.choose_spec sol)).2⟩
  simp only [A, dif_pos hPQ]

end EuclideanMidpointRigidity
end
end

section

open Set Metric Filter
open scoped ContDiff Topology

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem IsCanonicalLocalMidpoint.restrict {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    {σ r : ℝ} {p : (Space d)} {W U : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)}
    (h : IsCanonicalLocalMidpoint Ω C σ p r W A)
    (hU : IsOpen U) (hpp : (p,p) ∈ U) (hsub : U ⊆ W) :
    IsCanonicalLocalMidpoint Ω C σ p r U A :=
  ⟨h.1, h.2.1, hU, hpp, fun P Q hPQ ↦ h.2.2.2.2 P Q (hsub hPQ)⟩

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem localMidpointInvariance_of_pairs {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (h : ∀ p ∈ Ω, ArbitrarilyShortComplementaryPairs C p) :
    LocalMidpointInvariance Ω C := by
  intro p hp
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
  obtain ⟨r,U,A,hA⟩ := exists_canonical_local_midpoint hΩ hp hd 1
  obtain ⟨s,V,B,hB⟩ := exists_canonical_local_midpoint hΩ hp hd (-1)
  obtain ⟨δ,hδ,hs⟩ := h p hp (min r s) (lt_min hA.1 hB.1)
  let W := (U ∩ V) ∩ ball p δ ×ˢ ball p δ
  have hW : IsOpen W := (hA.2.2.1.inter hB.2.2.1).inter (isOpen_ball.prod isOpen_ball)
  have hpp : (p,p) ∈ W := ⟨⟨hA.2.2.2.1,hB.2.2.2.1⟩,mem_ball_self hδ,mem_ball_self hδ⟩
  refine ⟨r,s,W,A,B,hA.restrict hW hpp (fun _ h ↦ h.1.1),hB.restrict hW hpp (fun _ h ↦ h.1.2),?_⟩
  intro P Q hPQ
  obtain ⟨γ,v,η,w,h₁,h₂,hm⟩ := hs P Q hPQ.2.1 hPQ.2.2
  obtain ⟨_,_,_,ha,hu⟩ := hA.2.2.2.2 P Q hPQ.1.1
  obtain ⟨_,_,_,hb,hv⟩ := hB.2.2.2.2 P Q hPQ.1.2
  have ht : midpointTime ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [midpointTime]
  rw [ha,hb,← (hu γ v (h₁.mono_radius (min_le_left _ _)) _ ht).1,← (hv η w (h₂.mono_radius (min_le_right _ _)) _ ht).1]
  exact hm

end EuclideanMidpointRigidity

end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contract_obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) :
    ⟪obstruction c J h, h⟫_ℝ =
      5 * ⟪K (J (K c h h)) h h, h⟫_ℝ - 2 * ⟪K c h h, K (J h) h h⟫_ℝ := by
  simp only [obstruction, inner_sub_left, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
  rw [K_selfAdjoint c h (K (J h) h h) h,
      K_selfAdjoint (J h) h (K c h h) h, real_inner_comm (K (J h) h h) (K c h h)]
  push_cast
  ring

theorem critical_axis_eigenrelation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : obstruction c J e = 0) :
    (2 : ℝ) • K c e (K (J e) e e) + a • K (J e) e e = 0 := by
  simp only [obstruction, he, map_smul, K_smul_coeff, K_smul_right] at hE
  linear_combination (norm := module) hE

theorem hasDerivAt_K {C : ℝ → (Cubic d)} {u v : ℝ → (Space d)} {t : ℝ} {C' : (Cubic d)} {u' v' : (Space d)}
    (hc : HasDerivAt C C' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ K (C s) (u s) (v s))
      (K C' (u t) (v t) + K (C t) u' (v t) + K (C t) (u t) v') t := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C t) inc
  have hc' : HasDerivAt (inc ∘ C) (inc C') t :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (F := (Cubic d)) t hinc hc
  exact ((hc'.clm_apply hu).clm_apply hv)

private theorem triangular_pair (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v e, e⟫_ℝ = ⟪K c e e, v⟫_ℝ := by
  rw [K_symm c v e, K_selfAdjoint, real_inner_comm]

theorem critical_axis_test_relation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) (v : (Space d)) :
    let U := K (J e) e e
    let g := fun l ↦ ⟪K (J l) e e, e⟫_ℝ
    11*a*⟪U,v⟫_ℝ - 4*⟪K c e v,U⟫_ℝ + 10*g (K c e v) - 2*a*g v = 0 := by
  let y := fun t : ℝ ↦ e + t • v
  have hy : HasDerivAt y v 0 := by
    simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add e
  have hy0 : y 0 = e := by simp [y]
  let q := fun t ↦ K c (y t) (y t)
  let u := fun t ↦ K (J (y t)) (y t) (y t)
  have hq : HasDerivAt q ((2 : ℝ) • K c e v) 0 := by
    convert! hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy using 1
    simp only [hy0, K_symm c v e, two_smul]
    simp [K]
  have hq0 : q 0 = a • e := by simp [q, hy0, he]
  have hu : HasDerivAt u
      (K (J v) e e + K (J e) v e + K (J e) e v) 0 := by
    simpa only [u, Function.comp_apply, hy0] using
      (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hy) hy hy)
  let s := fun t ↦ ⟪K (J (q t)) (y t) (y t), y t⟫_ℝ
  have hs := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).inner ℝ hy
  have ht := hq.inner ℝ hu
  have hdiff := (hs.const_mul 5).sub (ht.const_mul 2)
  have hzero : (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) = fun _ ↦ (0:ℝ) := by
    funext t
    change 5*⟪K (J (K c (y t) (y t))) (y t) (y t), y t⟫_ℝ -
      2*⟪K c (y t) (y t), K (J (y t)) (y t) (y t)⟫_ℝ = 0
    rw [← contract_obstruction, hE, inner_zero_left]
  have hz : HasDerivAt (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) 0 0 := by
    rw [hzero]
    exact hasDerivAt_const _ _
  have hval := hdiff.unique hz
  dsimp only
  simp only [Function.comp_apply, hy0, hq0, u, K_smul_coeff, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, K_symm (J e) e v,
    triangular_pair] at hval
  rw [real_inner_comm (K (J v) e e) e, real_inner_comm (K (J e) v e) e,
    triangular_pair (J e) e v] at hval
  linarith only [hval]

theorem critical_axis_source {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (ha : a ≠ 0) (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) :
    let U := K (J e) e e
    7*⟪K (J U) e e,e⟫_ℝ = 13*⟪U,U⟫_ℝ := by
  let U := K (J e) e e
  have hu : (2 : ℝ) • K c e U + a • U = 0 := critical_axis_eigenrelation he (hE e)
  have h₁ := congrArg (fun z : (Space d) ↦ ⟪z,U⟫_ℝ) hu
  have h₂ := congrArg (fun z : (Space d) ↦ ⟪K (J z) e e,e⟫_ℝ) hu
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h₁
  simp [inner_add_left, real_inner_smul_left, K] at h₂
  have ht := critical_axis_test_relation he hE U
  change 11*a*⟪U,U⟫_ℝ - 4*⟪K c e U,U⟫_ℝ +
    10*⟪K (J (K c e U)) e e,e⟫_ℝ - 2*a*⟪K (J U) e e,e⟫_ℝ = 0 at ht
  change 2*⟪K (J (K c e U)) e e,e⟫_ℝ + a*⟪K (J U) e e,e⟫_ℝ = 0 at h₂
  apply mul_left_cancel₀ ha
  change a*(7*⟪K (J U) e e,e⟫_ℝ) = a*(13*⟪U,U⟫_ℝ)
  linarith only [ht, h₁, h₂]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem norm_K_le_opNorm (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ ‖c‖ * ‖u‖ * ‖v‖ :=
  ((c.val u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (c.val.le_opNorm u) (norm_nonneg v))

theorem norm_K_le (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ 8 * ‖c‖ * ‖u‖ * ‖v‖ := by
  apply (norm_K_le_opNorm c u v).trans
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg u)) (norm_nonneg v)]

theorem K_diagonal_sub (c a : Cubic d) (v w : (Space d)) :
    K c v v - K a w w =
      K (c-a) v v + K a (v-w) v + K a w (v-w) := by
  simp [K, map_sub]

theorem norm_K_diagonal_sub_le (c a : Cubic d) (v w : (Space d)) :
    ‖K c v v - K a w w‖ ≤
      8 * ‖c-a‖ * ‖v‖ ^ 2 + 8 * ‖a‖ * (‖v‖ + ‖w‖) * ‖v-w‖ := by
  rw [K_diagonal_sub]
  calc
    _ ≤ ‖K (c-a) v v‖ + ‖K a (v-w) v‖ + ‖K a w (v-w)‖ := norm_add₃_le
    _ ≤ 8 * ‖c-a‖ * ‖v‖ * ‖v‖ + 8 * ‖a‖ * ‖v-w‖ * ‖v‖ +
        8 * ‖a‖ * ‖w‖ * ‖v-w‖ :=
      add_le_add (add_le_add (norm_K_le _ _ _) (norm_K_le _ _ _)) (norm_K_le _ _ _)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def liftStep (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e : (Space d)) : (Space d) := (2*a)⁻¹ • K (J e) e e
end EuclideanMidpointRigidity
end
end

section

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem obstruction_neg (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    obstruction (-c) (-J) h = obstruction c J h := by
  simp [obstruction, K_neg_coeff, K_neg_right]

def fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) : (Space dim) :=
  (((t - 1 / 2) ^ 2 - 1 / 4) / 2) • B₀ +
    (((t - 1 / 2) ^ 4 - 1 / 16) / 12) • B₂

@[simp] theorem fourthDirichlet_zero (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 0 = 0 := by
  norm_num [fourthDirichlet]

@[simp] theorem fourthDirichlet_one (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 1 = 0 := by
  norm_num [fourthDirichlet]

theorem fourthDirichlet_midpoint (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ (1 / 2) = -(1 / 8 : ℝ) • B₀ - (1 / 192 : ℝ) • B₂ := by
  norm_num [fourthDirichlet, sub_eq_add_neg, ← neg_smul]

theorem hasDerivAt_fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fourthDirichlet B₀ B₂)
      ((t - 1 / 2) • B₀ + ((t - 1 / 2) ^ 3 / 3) • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₂ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 2 - 1 / 4) / 2)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).sub_const (1 / 4)).div_const 2).congr_deriv
    norm_num <;> ring
  have h₄ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 4 - 1 / 16) / 12)
      ((t - 1 / 2) ^ 3 / 3) t := by
    apply (((hs.pow 4).sub_const (1 / 16)).div_const 12).congr_deriv
    norm_num <;> ring
  exact (h₂.smul_const B₀).add (h₄.smul_const B₂)

theorem hasDerivAt_fourthDirichlet_velocity (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀ + ((s - 1 / 2) ^ 3 / 3) • B₂)
      (B₀ + (t - 1 / 2) ^ 2 • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₀ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀) B₀ t := by
    simpa only [one_smul] using hs.smul_const B₀
  have h₃ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3)
      ((t - 1 / 2) ^ 2) t := by
    apply ((hs.pow 3).div_const 3).congr_deriv
    norm_num <;> ring
  exact h₀.add (h₃.smul_const B₂)

def fourthMidpointCoefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 384 : ℝ) •
    (-4 • K c h (K c h (K c h h)) + 2 • K c (K c h h) (K c h h) +
      K H h h + obstruction c J h)

def cubicJetVector (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  2 • K c h (K c h h) - K (J h) h h

def fourthAccelerationZero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 12 : ℝ) • K c h (cubicJetVector c J h) -
    (1 / 8 : ℝ) • K (J (K c h h)) h h

def fourthAccelerationTwo (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  -K c h (cubicJetVector c J h) - K c (K c h h) (K c h h) +
    2 • K (J h) h (K c h h) + (1 / 2 : ℝ) • K (J (K c h h)) h h -
      (1 / 2 : ℝ) • K H h h

theorem fourthDirichlet_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) :
    fourthDirichlet (fourthAccelerationZero c J h)
      (fourthAccelerationTwo c J H h) (1 / 2) = fourthMidpointCoefficient c J H h := by
  rw [fourthDirichlet_midpoint]
  simp only [fourthAccelerationZero, fourthAccelerationTwo, fourthMidpointCoefficient,
    cubicJetVector, obstruction, sub_eq_add_neg, K, map_add, map_nsmul, map_neg]
  module

theorem fourthMidpointCoefficient_add_opposite (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) :
    fourthMidpointCoefficient c J H h + fourthMidpointCoefficient (-c) (-J) (-H) h =
      (1 / 192 : ℝ) • obstruction c J h := by
  simp only [fourthMidpointCoefficient, K_neg_coeff, K_neg_left,
    K_neg_right, neg_neg, obstruction_neg]
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

abbrev SpatialHessian (dim : ℕ) := Space dim →L[ℝ] Space dim →L[ℝ] Cubic dim

variable {dim : ℕ}

def forceTail (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) : (Space dim) :=
  let W₃ := v₃ + ε • v₄
  let W₂ := v₂ + ε • W₃
  let U := v₁ + ε • W₂
  2 • K c v₁ v₄ + 2 • K c v₂ W₃ + ε • K c W₃ W₃ +
    2 • K c₁ v₁ W₃ + K c₁ W₂ W₂ +
    2 • K c₂ v₁ W₂ + ε • K c₂ W₂ W₂ + K c₃ U U

theorem force_expansion (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) :
    K (c + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄) =
    ε ^ 2 • K c v₁ v₁ +
      ε ^ 3 • (2 • K c v₁ v₂ + K c₁ v₁ v₁) +
      ε ^ 4 • (2 • K c v₁ v₃ + K c v₂ v₂ + 2 • K c₁ v₁ v₂ + K c₂ v₁ v₁) +
      ε ^ 5 • forceTail c c₁ c₂ c₃ v₁ v₂ v₃ v₄ ε := by
  simp only [forceTail, K_add_coeff, K_smul_coeff, K_add_left, K_add_right,
    K_smul_left, K_smul_right, K_symm]
  module

def coefficientTail (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) : (Cubic dim) :=
  let D := d₂ + ε • d₃ + ε ^ 2 • d₄
  J (d₃ + ε • d₄) + (1 / 2 : ℝ) • (H d₁ D + H D d₁) +
    (ε / 2) • H D D

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem coefficient_expansion (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) :
    let δ := ε • d₁ + ε ^ 2 • d₂ + ε ^ 3 • d₃ + ε ^ 4 • d₄
    c + J δ + (1 / 2 : ℝ) • H δ δ =
      c + ε • J d₁ + ε ^ 2 • (J d₂ + (1 / 2 : ℝ) • H d₁ d₁) +
        ε ^ 3 • coefficientTail J H d₁ d₂ d₃ d₄ ε := by
  simp only [coefficientTail, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply]
  module

def secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (1 / 8 - (1 / 2) * (t - 1 / 2) ^ 2 : ℝ) • K c h h

def thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 3 / 6 - (t - 1 / 2) / 24) • cubicJetVector c J h

def secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (-(t - 1 / 2)) • K c h h

def thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 2 / 2 - 1 / 24) • cubicJetVector c J h

def fourthJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) : ℝ → (Space dim) :=
  fourthDirichlet (fourthAccelerationZero c J h) (fourthAccelerationTwo c J (H h h) h)

def fourthJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (t - 1 / 2) • fourthAccelerationZero c J h +
    ((t - 1 / 2) ^ 3 / 3) • fourthAccelerationTwo c J (H h h) h

def approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • ((t - 1 / 2) • h) + ε ^ 2 • secondJet c h t +
    ε ^ 3 • thirdJet c J h t + ε ^ 4 • fourthJet c J H h t

def approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • h + ε ^ 2 • secondJetVelocity c h t +
    ε ^ 3 • thirdJetVelocity c J h t + ε ^ 4 • fourthJetVelocity c J H h t

def approxAcceleration (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε ^ 2 • (-K c h h) + ε ^ 3 • ((t - 1 / 2) • cubicJetVector c J h) +
    ε ^ 4 • (fourthAccelerationZero c J h +
      (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h)

@[simp] theorem secondJet_zero (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 0 = 0 := by
  norm_num [secondJet]
@[simp] theorem secondJet_one (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 1 = 0 := by
  norm_num [secondJet]
@[simp] theorem thirdJet_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 0 = 0 := by norm_num [thirdJet]
@[simp] theorem thirdJet_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 1 = 0 := by norm_num [thirdJet]

@[simp] theorem approxDisplacement_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 0 = (-ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

@[simp] theorem approxDisplacement_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 1 = (ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

theorem hasDerivAt_secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJet c h) (secondJetVelocity c h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / 8 - (1 / 2) * (s - 1 / 2) ^ 2)
      (-(t - 1 / 2)) t := by
    apply (((hs.pow 2).const_mul (1 / 2)).const_sub (1 / 8)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (K c h h)

theorem hasDerivAt_secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJetVelocity c h) (-K c h h) t := by
  have hs := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ secondJetVelocity c h s) _ t
  simpa [secondJetVelocity] using hs.neg.smul_const (K c h h)

theorem hasDerivAt_thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJet c J h) (thirdJetVelocity c J h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 6 - (s - 1 / 2) / 24)
      ((t - 1 / 2) ^ 2 / 2 - 1 / 24) t := by
    apply (((hs.pow 3).div_const 6).sub (hs.div_const 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJetVelocity c J h) ((t - 1 / 2) • cubicJetVector c J h) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 - 1 / 24)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).div_const 2).sub_const (1 / 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxDisplacement c J H h ε) (approxVelocity c J H h ε t) t := by
  have h₁ := (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).smul_const h).const_smul ε
  have h₂ := (hasDerivAt_secondJet c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJet c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxDisplacement c J H h ε s) _ t
  simpa [approxDisplacement, approxVelocity, fourthJet, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

theorem hasDerivAt_approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxVelocity c J H h ε) (approxAcceleration c J H h ε t) t := by
  have h₁ := hasDerivAt_const t (ε • h)
  have h₂ := (hasDerivAt_secondJetVelocity c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJetVelocity c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet_velocity (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxVelocity c J H h ε s) _ t
  simpa [approxVelocity, approxAcceleration, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem cubic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (secondJetVelocity c h t) + K (J ((t - 1 / 2) • h)) h h =
      -((t - 1 / 2) • cubicJetVector c J h) := by
  simp [secondJetVelocity, cubicJetVector, sub_eq_add_neg, K]
  module

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem quartic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (thirdJetVelocity c J h t) +
      K c (secondJetVelocity c h t) (secondJetVelocity c h t) +
      2 • K (J ((t - 1 / 2) • h)) h (secondJetVelocity c h t) +
      K (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h)) h h =
      -(fourthAccelerationZero c J h +
        (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h) := by
  letI : AddMonoid (Cubic dim) := (cubicSubspace dim).addCommMonoid.toAddMonoid
  simp only [secondJetVelocity, thirdJetVelocity, secondJet, fourthAccelerationZero,
    fourthAccelerationTwo, cubicJetVector, sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℝ,
    map_smul, ContinuousLinearMap.smul_apply, K_add_coeff, K_neg_coeff, K_smul_coeff,
    K_add_left, K_add_right, K_neg_left, K_neg_right, K_smul_left, K_smul_right]
  module

def approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  forceTail c (J ((t - 1 / 2) • h))
    (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h))
    (coefficientTail J H ((t - 1 / 2) • h) (secondJet c h t)
      (thirdJet c J h t) (fourthJet c J H h t) ε)
    h (secondJetVelocity c h t) (thirdJetVelocity c J h t) (fourthJetVelocity c J H h t) ε

theorem approx_residual_exact (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    let δ := approxDisplacement c J H h ε t
    approxAcceleration c J H h ε t +
      K (c + J δ + (1 / 2 : ℝ) • H δ δ)
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t) =
      ε ^ 5 • approxResidualTail c J H h ε t := by
  dsimp only
  unfold approxDisplacement approxVelocity
  rw [coefficient_expansion, force_expansion, cubic_force_coefficient, quartic_force_coefficient]
  unfold approxAcceleration approxResidualTail
  module

def approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  (t - 1 / 2) • h + ε • secondJet c h t +
    ε ^ 2 • thirdJet c J h t + ε ^ 3 • fourthJet c J H h t

def approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  h + ε • secondJetVelocity c h t +
    ε ^ 2 • thirdJetVelocity c J h t + ε ^ 3 • fourthJetVelocity c J H h t

theorem approxDisplacement_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxDisplacement c J H h ε t = ε • approxDisplacementScaled c J H h ε t := by
  unfold approxDisplacement approxDisplacementScaled
  module

theorem approxVelocity_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxVelocity c J H h ε t = ε • approxVelocityScaled c J H h ε t := by
  unfold approxVelocity approxVelocityScaled
  module

theorem continuous_approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxDisplacementScaled c J H h p.1 p.2) := by
  unfold approxDisplacementScaled secondJet thirdJet fourthJet fourthDirichlet
  fun_prop

theorem continuous_approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxVelocityScaled c J H h p.1 p.2) := by
  unfold approxVelocityScaled secondJetVelocity thirdJetVelocity fourthJetVelocity
  fun_prop

theorem continuous_K_family {X : Type*} [TopologicalSpace X]
    {c : X → (Cubic dim)} {u v : X → (Space dim)} (hc : Continuous c) (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun x ↦ K (c x) (u x) (v x)) := by
  exact ((continuous_subtype_val.comp hc).clm_apply hu).clm_apply hv

theorem continuous_approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxResidualTail c J H h p.1 p.2) := by
  let D₁ (p : ℝ × ℝ) : (Space dim) := (p.2 - 1 / 2) • h
  let D₂ (p : ℝ × ℝ) : (Space dim) := secondJet c h p.2
  let D₃ (p : ℝ × ℝ) : (Space dim) := thirdJet c J h p.2
  let D₄ (p : ℝ × ℝ) : (Space dim) := fourthJet c J H h p.2
  have hD₁ : Continuous D₁ := by unfold D₁; fun_prop
  have hD₂ : Continuous D₂ := by unfold D₂ secondJet; fun_prop
  have hD₃ : Continuous D₃ := by unfold D₃ thirdJet; fun_prop
  have hD₄ : Continuous D₄ := by unfold D₄ fourthJet fourthDirichlet; fun_prop
  let V₂ (p : ℝ × ℝ) : (Space dim) := secondJetVelocity c h p.2
  let V₃ (p : ℝ × ℝ) : (Space dim) := thirdJetVelocity c J h p.2
  let V₄ (p : ℝ × ℝ) : (Space dim) := fourthJetVelocity c J H h p.2
  have hV₂ : Continuous V₂ := by unfold V₂ secondJetVelocity; fun_prop
  have hV₃ : Continuous V₃ := by unfold V₃ thirdJetVelocity; fun_prop
  have hV₄ : Continuous V₄ := by unfold V₄ fourthJetVelocity; fun_prop
  have hε : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hH {f g : ℝ × ℝ → (Space dim)} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ H (f p) (g p)) := (H.continuous.comp hf).clm_apply hg
  let D (p : ℝ × ℝ) : (Space dim) := D₂ p + p.1 • D₃ p + p.1 ^ 2 • D₄ p
  have hD : Continuous D := (hD₂.add (hε.smul hD₃)).add ((hε.pow 2).smul hD₄)
  let C₁ (p : ℝ × ℝ) : (Cubic dim) := J (D₁ p)
  let C₂ (p : ℝ × ℝ) : (Cubic dim) := J (D₂ p) + (1 / 2 : ℝ) • H (D₁ p) (D₁ p)
  let C₃ (p : ℝ × ℝ) : (Cubic dim) := coefficientTail J H (D₁ p) (D₂ p) (D₃ p) (D₄ p) p.1
  have hC₁ : Continuous C₁ := J.continuous.comp hD₁
  have hC₂ : Continuous C₂ :=
    (J.continuous.comp hD₂).add ((hH hD₁ hD₁).const_smul (1 / 2 : ℝ))
  have hhalf : Continuous (fun p : ℝ × ℝ ↦ p.1 / 2) := by fun_prop
  have hC₃ : Continuous C₃ :=
    ((J.continuous.comp (hD₃.add (hε.smul hD₄))).add
      (((hH hD₁ hD).add (hH hD hD₁)).const_smul (1 / 2 : ℝ))).add
      (hhalf.smul (hH hD hD))
  let W₃ (p : ℝ × ℝ) : (Space dim) := V₃ p + p.1 • V₄ p
  let W₂ (p : ℝ × ℝ) : (Space dim) := V₂ p + p.1 • W₃ p
  let U (p : ℝ × ℝ) : (Space dim) := h + p.1 • W₂ p
  have hW₃ : Continuous W₃ := hV₃.add (hε.smul hV₄)
  have hW₂ : Continuous W₂ := hV₂.add (hε.smul hW₃)
  have hh : Continuous (fun _ : ℝ × ℝ ↦ h) := continuous_const
  have hc : Continuous (fun _ : ℝ × ℝ ↦ c) := continuous_const
  have hU : Continuous U := hh.add (hε.smul hW₂)
  have a₁ := (continuous_K_family hc hh hV₄).const_smul (2 : ℕ)
  have a₂ := (continuous_K_family hc hV₂ hW₃).const_smul (2 : ℕ)
  have a₃ := hε.smul (continuous_K_family hc hW₃ hW₃)
  have a₄ := (continuous_K_family hC₁ hh hW₃).const_smul (2 : ℕ)
  have a₅ := continuous_K_family hC₁ hW₂ hW₂
  have a₆ := (continuous_K_family hC₂ hh hW₂).const_smul (2 : ℕ)
  have a₇ := hε.smul (continuous_K_family hC₂ hW₂ hW₂)
  have a₈ := continuous_K_family hC₃ hU hU
  exact ((((((a₁.add a₂).add a₃).add a₄).add a₅).add a₆).add a₇).add a₈

theorem approx_uniform_bounds (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ R : ℝ, 0 ≤ R ∧
      ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        ‖approxDisplacement c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxVelocity c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxResidualTail c J H h ε t‖ ≤ R := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxDisplacementScaled c J H h).continuousOn
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxVelocityScaled c J H h).continuousOn
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxResidualTail c J H h).continuousOn
  let B := max 1 (max D V)
  have hDB : D ≤ B := (le_max_left D V).trans (le_max_right 1 (max D V))
  have hVB : V ≤ B := (le_max_right D V).trans (le_max_right 1 (max D V))
  refine ⟨B, le_max_left _ _, max 0 T, le_max_left _ _, ?_⟩
  intro ε t hε ht
  have hp : (ε,t) ∈ S := ⟨abs_le.mp hε, ht⟩
  refine ⟨?_, ?_, (hT (ε,t) hp).trans (le_max_right _ _)⟩
  · rw [approxDisplacement_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxDisplacementScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hD (ε,t) hp).trans hDB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _
  · rw [approxVelocity_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxVelocityScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hV (ε,t) hp).trans hVB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _

theorem approxDisplacement_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) =
      (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h := by
  simp only [approxDisplacement, secondJet, thirdJet, fourthJet,
    fourthDirichlet_coefficient]
  norm_num
  module

theorem approxDisplacement_add_opposite_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) +
      approxDisplacement (-c) (-J) (-H) h ε (1 / 2) =
      (ε ^ 4 / 192) • obstruction c J h := by
  have hk : K (-c) h h = -K c h h := by
    exact K_neg_coeff c h h
  rw [approxDisplacement_midpoint, approxDisplacement_midpoint]
  simp only [ContinuousLinearMap.neg_apply, hk]
  calc
    (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h +
        ((ε ^ 2 / 8) • -K c h h + ε ^ 4 • fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) =
      ε ^ 4 • (fourthMidpointCoefficient c J (H h h) h +
        fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) := by module
    _ = _ := by
      rw [fourthMidpointCoefficient_add_opposite]
      module

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped Topology

namespace EuclideanMidpointRigidity

set_option maxHeartbeats 800000 in
theorem second_order_line_remainder {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x v a : ℝ → V} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t - a 0‖ ≤ M) :
    ‖x 1 - x 0 - v 0 - (1 / 2 : ℝ) • a 0‖ ≤ M := by
  let vErr : ℝ → V := fun t ↦ v t - t • a 0
  have hvErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt vErr (a t - a 0) t := by
    simpa only [vErr, one_smul] using
      (hv t ht).fun_sub ((hasDerivAt_id' t).smul_const (a 0))
  have hvBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖vErr t - vErr 0‖ ≤ M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hvErr s hs).hasDerivWithinAt)
      (fun s hs ↦ ha s (Ico_subset_Icc_self hs)) t ht
    exact h.trans (by simpa only [sub_zero] using mul_le_of_le_one_right hM ht.2)
  let xErr : ℝ → V := fun t ↦ x t - t • v 0 - (t ^ 2 / 2) • a 0
  have hxErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt xErr (vErr t - vErr 0) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      apply (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      norm_num <;> ring
    apply (((hx t ht).fun_sub ((hasDerivAt_id' t).smul_const (v 0))).fun_sub
      (hp.smul_const (a 0))).congr_deriv
    simp only [vErr, one_smul, zero_smul, sub_zero]
    abel
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs ↦ (hxErr s hs).hasDerivWithinAt)
    (fun s hs ↦ hvBound s (Ico_subset_Icc_self hs))
  simpa [xErr, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

set_option maxHeartbeats 800000 in
theorem second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {J : U → U →L[ℝ] V} {H : U → U →L[ℝ] U →L[ℝ] V}
    {S : Set U} {p d : U} {η : ℝ} (hη : 0 ≤ η)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ S)
    (hf : ∀ y ∈ S, HasFDerivAt f (J y) y)
    (hJ : ∀ y ∈ S, HasFDerivAt J (H y) y)
    (hH : ∀ y ∈ S, ‖H y - H p‖ ≤ η) :
    ‖f (p + d) - f p - J p d - (1 / 2 : ℝ) • H p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • d) d t := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const d)
  have hfline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ f (p + s • d)) (J (p + t • d) d) t :=
    (hf _ (hseg t ht)).comp_hasDerivAt t (hline t)
  have hJline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ J (p + s • d) d) (H (p + t • d) d d) t := by
    apply (((hJ _ (hseg t ht)).comp_hasDerivAt t (hline t)).clm_apply
      (hasDerivAt_const t d)).congr_deriv
    simp only [Function.comp_apply, map_zero, add_zero]
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖H (p + t • d) d d - H (p + (0 : ℝ) • d) d d‖ ≤ η * ‖d‖ ^ 2 := by
    simp only [zero_smul, add_zero]
    calc
      ‖H (p + t • d) d d - H p d d‖ = ‖((H (p + t • d) - H p) d) d‖ := by rfl
      _ ≤ ‖(H (p + t • d) - H p) d‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H (p + t • d) - H p‖ * ‖d‖) * ‖d‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (η * ‖d‖) * ‖d‖ := by
        gcongr
        exact hH _ (hseg t ht)
      _ = η * ‖d‖ ^ 2 := by ring
  have h := second_order_line_remainder (mul_nonneg hη (sq_nonneg ‖d‖))
    hfline hJline hvar
  simpa using h

set_option maxHeartbeats 800000 in
theorem exists_second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {Ω : Set U} {p : U}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), Metric.ball p r ⊆ Ω ∧ ∀ d : U, ‖d‖ < r →
      ‖f (p + d) - f p - fderiv ℝ f p d -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hJ : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hHc : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    (hJ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).continuousAt (hΩ.mem_nhds hp)
  have hsmall : ∀ᶠ y in nhds p,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) p‖ < η := by
    have h : ∀ᶠ y in nhds p, fderiv ℝ (fderiv ℝ f) y ∈
        Metric.ball (fderiv ℝ (fderiv ℝ f) p) η :=
      hHc.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ f) p) hη)
    filter_upwards [h] with y hy
    rw [Metric.mem_ball] at hy
    rw [← dist_eq_norm (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) p)]
    exact hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsmall.and (hΩ.mem_nhds hp))
  refine ⟨r, hr, fun y hy ↦ (hball hy).2, ?_⟩
  intro d hd
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • d ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hd
  exact second_order_spatial_remainder hη.le hseg
    (fun y hy ↦ ((hf.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ ((hJ.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ (hball hy).1.le)

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem dirichlet_stability (x v a : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ R + Lx * ‖x t‖ + Lv * ‖v t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t‖ ≤ R / (1-Lx-Lv) := by
  have hxc : ContinuousOn x (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) (hxc.norm.sup hvc.norm)
  let M := max ‖x s‖ ‖v s‖
  have hxM : ∀ u ∈ Icc (0 : ℝ) 1, ‖x u‖ ≤ M :=
    fun u hu ↦ (le_max_left _ _).trans (hmax hu)
  have hvM : ∀ u ∈ Icc (0 : ℝ) 1, ‖v u‖ ≤ M :=
    fun u hu ↦ (le_max_right _ _).trans (hmax hu)
  have haM : ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ ≤ R + Lx * M + Lv * M := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left (hxM u hu) hLx
    have h2 := mul_le_mul_of_nonneg_left (hvM u hu) hLv
    linarith [hres u hu]
  have hMx : ‖x s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_position_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMv : ‖v s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_velocity_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMM : M ≤ R + Lx * M + Lv * M := max_le hMx hMv
  have hd : 0 < 1-Lx-Lv := by linarith
  have hfinal : M ≤ R / (1-Lx-Lv) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  exact ⟨(hxM t ht).trans hfinal, (hvM t ht).trans hfinal⟩

theorem bvp_stability (x v a y w b : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a t - b t‖ ≤ R + Lx * ‖x t - y t‖ + Lv * ‖v t - w t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - y t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t - w t‖ ≤ R / (1-Lx-Lv) := by
  exact dirichlet_stability (fun s ↦ x s - y s) (fun s ↦ v s - w s)
    (fun s ↦ a s - b s) R Lx Lv
    (fun s hs ↦ (hx s hs).fun_sub (hy s hs))
    (fun s hs ↦ (hv s hs).fun_sub (hw s hs))
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) hLx hLv hsmall hres t ht

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem force_difference_bound (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x - C y‖ ≤ L * ‖x-y‖)
    {x y v w : (Space dim)} (hx : x ∈ S) (hy : y ∈ S) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖K (C x) v v - K (C y) w w‖ ≤
      (8 * L * r ^ 2) * ‖x-y‖ + (16 * M * r) * ‖v-w‖ := by
  calc
    ‖K (C x) v v - K (C y) w w‖ ≤
        8 * ‖C x-C y‖ * ‖v‖ ^ 2 + 8 * ‖C y‖ * (‖v‖+‖w‖) * ‖v-w‖ :=
      norm_K_diagonal_sub_le _ _ _ _
    _ ≤ 8 * (L * ‖x-y‖) * r ^ 2 + 8 * M * (r+r) * ‖v-w‖ := by
      gcongr
      · exact hLip x hx y hy
      · exact hbound y hy
    _ = _ := by ring

theorem geodesic_polynomial_comparison
    (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r R : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x-C y‖ ≤ L * ‖x-y‖)
    (hsmall : 8 * L * r ^ 2 + 16 * M * r < 1)
    (x v y w b : ℝ → (Space dim))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt v (-K (C (x t)) (v t) (v t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hxS : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ S)
    (hyS : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ S)
    (hvsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ r)
    (hwsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ r)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t + K (C (y t)) (w t) (w t)‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t-y t‖ ≤ R / (1-8*L*r^2-16*M*r) ∧
      ‖v t-w t‖ ≤ R / (1-8*L*r^2-16*M*r) := by
  apply bvp_stability x v (fun s ↦ -K (C (x s)) (v s) (v s)) y w b
    R (8*L*r^2) (16*M*r) hx hv hy hw h0 h1
    (by positivity) (by positivity) hsmall _ t ht
  intro s hs
  have hforce := force_difference_bound C S M L r hM hL hr hbound hLip
    (hxS s hs) (hyS s hs) (hvsmall s hs) (hwsmall s hs)
  calc
    ‖-K (C (x s)) (v s) (v s) - b s‖ =
        ‖-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)) -
          (b s + K (C (y s)) (w s) (w s))‖ := by congr 1; module
    _ ≤ ‖K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)‖ +
        ‖b s + K (C (y s)) (w s) (w s)‖ := by
      simpa only [norm_neg] using norm_sub_le
        (-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)))
        (b s + K (C (y s)) (w s) (w s))
    _ ≤ R + (8*L*r^2)*‖x s-y s‖ + (16*M*r)*‖v s-w s‖ := by
      linarith [hres s hs]

theorem force_taylor_error_bound (c d : (Cubic dim)) (x v : (Space dim)) (η B ε : ℝ)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcoeff : ‖c-d‖ ≤ η * ‖x‖ ^ 2)
    (hx : ‖x‖ ≤ B * ε) (hv : ‖v‖ ≤ B * ε) :
    ‖K c v v - K d v v‖ ≤ 8 * η * B ^ 4 * ε ^ 4 := by
  have he : K c v v - K d v v = K (c-d) v v := by
    exact (K_sub_coeff c d v v).symm
  rw [he]
  calc
    ‖K (c-d) v v‖ ≤ 8 * ‖c-d‖ * ‖v‖ * ‖v‖ := norm_K_le _ _ _
    _ ≤ 8 * (η * (B*ε) ^ 2) * (B*ε) * (B*ε) := by
      gcongr
      exact hcoeff.trans (by gcongr)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem approx_actual_residual_bound (C : (Space dim) → (Cubic dim)) (p : (Space dim))
    (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (η B T ε t : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hd : ‖approxDisplacement c J H h ε t‖ ≤ B*ε)
    (hv : ‖approxVelocity c J H h ε t‖ ≤ B*ε)
    (htail : ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hcoeff : let d := approxDisplacement c J H h ε t
      ‖C (p+d) - c - J d - (1/2 : ℝ) • H d d‖ ≤ η * ‖d‖ ^ 2) :
    ‖approxAcceleration c J H h ε t +
      K (C (p + approxDisplacement c J H h ε t))
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t)‖ ≤
      (8*η*B^4+T*ε)*ε^4 := by
  let d := approxDisplacement c J H h ε t
  let v := approxVelocity c J H h ε t
  let a := approxAcceleration c J H h ε t
  let cTaylor := c + J d + (1/2 : ℝ) • H d d
  have hcoeff' : ‖C (p+d)-cTaylor‖ ≤ η * ‖d‖^2 := by
    convert! hcoeff using 1 <;> congr 1 <;> dsimp [cTaylor] <;> module
  have hforce := force_taylor_error_bound (C (p+d)) cTaylor d v η B ε
    hη hB hε hcoeff' hd hv
  have hpoly : a + K cTaylor v v = ε^5 • approxResidualTail c J H h ε t :=
    approx_residual_exact c J H h ε t
  change ‖a + K (C (p+d)) v v‖ ≤ _
  calc
    ‖a + K (C (p+d)) v v‖ = ‖(a+K cTaylor v v) +
        (K (C (p+d)) v v-K cTaylor v v)‖ := by congr 1; module
    _ ≤ ‖a+K cTaylor v v‖ + ‖K (C (p+d)) v v-K cTaylor v v‖ := norm_add_le _ _
    _ ≤ T*ε^5 + 8*η*B^4*ε^4 := by
      apply add_le_add _ hforce
      rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε 5)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left htail (pow_nonneg hε 5)
    _ = _ := by ring

theorem short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L η B T ε ρ : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 < r) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hcoeff : ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (hsize : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hεr : B*ε < r) (hερ : B*ε < ρ)
    (γ v : ℝ → (Space dim))
    (hγ : IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v) :
    ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤
      2*(8*η*B^4+T*ε)*ε^4 := by
  let y : ℝ → (Space dim) := fun t ↦ p+approxDisplacement c J H h ε t
  let w := approxVelocity c J H h ε
  let b := approxAcceleration c J H h ε
  have hy (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt y (w t) t := by
    simpa only [y,w,zero_add] using
      (hasDerivAt_const t p).fun_add (hasDerivAt_approxDisplacement c J H h ε t)
  have hw (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt w (b t) t :=
    hasDerivAt_approxVelocity c J H h ε t
  have hyS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y t ∈ Metric.ball p r := by
    change ‖p+approxDisplacement c J H h ε t-p‖ < r
    simpa only [add_sub_cancel_left] using ((hsize t ht).1.trans_lt hεr)
  have hres (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖b t+K (C (y t)) (w t) (w t)‖ ≤ (8*η*B^4+T*ε)*ε^4 :=
    approx_actual_residual_bound C p c J H h η B T ε t hη hB hε
      (hsize t ht).1 (hsize t ht).2.1 (hsize t ht).2.2
      (hcoeff _ ((hsize t ht).1.trans_lt hερ))
  have hcmp := geodesic_polynomial_comparison C (Metric.ball p r) M L r
    ((8*η*B^4+T*ε)*ε^4) hM hL hr.le hbound hLip (by linarith)
    γ v y w b hγ.1.1 (by simpa using hγ.1.2) hy hw
    (by simpa [y, approxDisplacement_zero, sub_eq_add_neg, neg_div, neg_smul] using hγ.2.1)
    (by simpa [y, approxDisplacement_one] using hγ.2.2.1)
    (fun t ht ↦ hγ.2.2.2 t ht |>.1) hyS
    (fun t ht ↦ (hγ.2.2.2 t ht).2.le)
    (fun t ht ↦ (hsize t ht).2.1.trans hεr.le) hres (1/2) (by norm_num)
  have hden : 0 < 1-8*L*r^2-16*M*r := by linarith
  have hR : 0 ≤ (8*η*B^4+T*ε)*ε^4 := by positivity
  refine hcmp.1.trans ?_
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem exists_short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < δ → ∀ γ v : ℝ → (Space dim),
      IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v →
      ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤ κ*ε^4 := by
  obtain ⟨B,hB,T,hT,hsize⟩ := approx_uniform_bounds c J H h
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let η := κ / (32*B^4)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ρ,hρ,hcoeff⟩ := hTaylor η hη
  let δ := min 1 (min (r/B) (min (ρ/B) (κ/(4*(T+1)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ γ v hγ
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεr : ε < r/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' (min_le_right _ _))
  have hερ : ε < ρ/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hεT : ε < κ/(4*(T+1)) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hBr : B*ε < r := by nlinarith [(lt_div_iff₀ hBpos).mp hεr]
  have hBρ : B*ε < ρ := by nlinarith [(lt_div_iff₀ hBpos).mp hερ]
  have hεabs : |ε| ≤ 1 := by simpa only [abs_of_nonneg hε] using hε1.le
  have hsizeε : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T := by
    intro t ht
    simpa only [abs_of_nonneg hε] using (hsize ε t hεabs ht)
  have happrox := short_geodesic_approximation C p c J H h r M L η B T ε ρ
    hM hL hr hη.le hBpos.le hT hε hbound hLip hsmall hcoeff
    hsizeε
    hBr hBρ γ v hγ
  have hηeq : 16*η*B^4 = κ/2 := by
    dsimp [η]
    field_simp [ne_of_gt hBpos]
    ring
  have hTε : 4*T*ε ≤ κ := by
    have := (lt_div_iff₀ (show 0 < 4*(T+1) by positivity)).mp hεT
    nlinarith
  refine happrox.trans ?_
  have hc : 2*(8*η*B^4+T*ε) ≤ κ := by nlinarith
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hε 4)

end EuclideanMidpointRigidity
end
end

section

open Set Metric
open scoped ContDiff

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem local_coefficient_bounds {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ball p r ⊆ Ω ∧
      (∀ x ∈ ball p r, ‖C x‖ ≤ M) ∧
      (∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x - C y‖ ≤ L * ‖x-y‖) ∧
      8 * L * r^2 + 16 * M * r < 1/2 := by
  have hc : ContDiffAt ℝ 1 C p :=
    ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)
  obtain ⟨L,U,hU,hLip⟩ := hc.exists_lipschitzOnWith
  obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hΩ.mem_nhds hp))
  let M : ℝ := ‖C p‖ + L
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) L.coe_nonneg
  have hs : 0 < (L : ℝ) + M + 1 := by positivity
  let r := min e (min 1 ((64*((L : ℝ)+M+1))⁻¹))
  have hr : 0 < r := lt_min he (lt_min (by norm_num) (inv_pos.mpr (by positivity)))
  have hre : r ≤ e := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hri : r ≤ (64*((L : ℝ)+M+1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball p r ⊆ U ∩ Ω := fun x hx => heU (ball_subset_ball hre hx)
  refine ⟨r,hr,M,hM,L,L.coe_nonneg,fun x hx => (hsub hx).2,?_,?_,?_⟩
  · intro x hx
    have hpU : p ∈ U := (heU (mem_ball_self he)).1
    have hb := hLip.norm_sub_le (hsub hx).1 hpU
    have hd : ‖x-p‖ ≤ 1 := (mem_ball.mp hx).le.trans hr1
    calc
      ‖C x‖ ≤ ‖C x-C p‖+‖C p‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ)*‖x-p‖+‖C p‖ := add_le_add hb le_rfl
      _ ≤ M := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg]
  · intro x hx y hy
    exact hLip.norm_sub_le (hsub hx).1 (hsub hy).1
  · have hi : r * (64*((L : ℝ)+M+1)) ≤ 1 := by
      rw [inv_eq_one_div] at hri
      exact (le_div_iff₀ (by positivity)).mp hri
    have hrs : r^2 ≤ r := by nlinarith
    have hLr := mul_le_mul_of_nonneg_left hrs L.coe_nonneg
    have hL0 := mul_nonneg L.coe_nonneg hr.le
    nlinarith

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem neg_coeff_taylor_remainder (C : (Space dim) → (Cubic dim)) (p d : (Space dim)) (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) :
    ‖(-C) (p+d) - (-c) - (-J) d - (1 / 2 : ℝ) • (-H) d d‖ =
      ‖C (p+d) - c - J d - (1 / 2 : ℝ) • H d d‖ := by
  simp only [Pi.neg_apply, neg_apply]
  rw [show -C (p+d) - (-c) - (-J d) - (1 / 2 : ℝ) • (-H d d) =
    -(C (p+d) - c - J d - (1 / 2 : ℝ) • H d d) by module]
  exact norm_neg _

theorem norm_neg_coeff_sub (C : (Space dim) → (Cubic dim)) (p q : (Space dim)) :
    ‖(-C) p - (-C) q‖ = ‖C p - C q‖ := by
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem isGeodesicSegment_neg (C : (Space dim) → (Cubic dim)) (γ v : ℝ → (Space dim)) :
    IsGeodesicSegment C (-1) γ v ↔ IsGeodesicSegment (-C) 1 γ v := by
  have hk (c : (Cubic dim)) (u : (Space dim)) : K (-c) u u = -K c u u := by
    exact K_neg_coeff c u u
  simp only [IsGeodesicSegment, Pi.neg_apply, hk, neg_neg, one_smul,
    neg_smul, neg_one_smul]

theorem isShortGeodesic_neg (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (r : ℝ) (P Q : (Space dim)) (γ v : ℝ → (Space dim)) :
    IsShortGeodesic C (-1) p r P Q γ v ↔ IsShortGeodesic (-C) 1 p r P Q γ v := by
  simp only [IsShortGeodesic, isGeodesicSegment_neg]

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set Metric

theorem obstruction_of_short_complementary_pairs {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hpairs : ArbitrarilyShortComplementaryPairs C p) (h : (Space dim)) :
    obstruction (C p) (fderiv ℝ C p) h = 0 := by
  let c := C p
  let J := fderiv ℝ C p
  let H : (SpatialHessian dim) := fderiv ℝ (fderiv ℝ C) p
  let e := obstruction c J h
  change e = 0
  by_contra he
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
  let κ := ‖e‖ / 1000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨r,hr,M,hM,L,hL,_hsub,hbound,hLip,hsmall⟩ := local_coefficient_bounds hΩ hp hC
  have hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,_hsub,herr⟩ := exists_second_order_spatial_remainder hΩ hp hC hη
    exact ⟨ρ,hρ,herr⟩
  have hTaylorMinus : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖(-C) (p+d)-(-c)-(-J) d-(1/2 : ℝ)•(-H) d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,herr⟩ := hTaylor η hη
    refine ⟨ρ,hρ,?_⟩
    intro d hd
    rw [neg_coeff_taylor_remainder]
    exact herr d hd
  obtain ⟨δPlus,hδPlus,hPlus⟩ := exists_short_geodesic_approximation
    C p c J H h r M L hr hM hL hbound hLip hsmall hTaylor κ hκ
  obtain ⟨δMinus,hδMinus,hMinus⟩ := exists_short_geodesic_approximation
    (-C) p (-c) (-J) (-H) h r M L hr hM hL
    (fun x hx ↦ by simpa only [Pi.neg_apply, norm_neg] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [norm_neg_coeff_sub] using hLip x hx y hy)
    hsmall hTaylorMinus κ hκ
  obtain ⟨δPair,hδPair,hPair⟩ := hpairs r hr
  obtain ⟨ε,hε,hεδ⟩ := exists_between
    (show 0 < min δPlus (min δMinus (δPair/(‖h‖+1))) by positivity)
  have hεPlus : ε < δPlus := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεMinus : ε < δMinus := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεEnd : ε < δPair/(‖h‖+1) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_right _ _))
  have hscalar : (ε/2)*‖h‖ < δPair := by
    have hh := (lt_div_iff₀ (show 0 < ‖h‖+1 by positivity)).mp hεEnd
    nlinarith [norm_nonneg h]
  have hP : p-(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm]
    have hh : p-(ε/2)•h-p = -((ε/2)•h) := by module
    rw [hh, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  have hQ : p+(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  obtain ⟨γPlus,vPlus,γMinus,vMinus,hγPlus,hγMinus,hcomp⟩ := hPair _ _ hP hQ
  have herrPlus := hPlus ε hε.le hεPlus γPlus vPlus hγPlus
  have herrMinus := hMinus ε hε.le hεMinus γMinus vMinus
    ((isShortGeodesic_neg C p r _ _ γMinus vMinus).mp hγMinus)
  let dPlus := approxDisplacement c J H h ε (1/2)
  let dMinus := approxDisplacement (-c) (-J) (-H) h ε (1/2)
  have hdefect : ‖dPlus+dMinus‖ ≤ 2*κ*ε^4 := by
    calc
      ‖dPlus+dMinus‖ = ‖(p+dPlus-γPlus (1/2))+(p+dMinus-γMinus (1/2))‖ := by
        congr 1
        have hsum : p+p = γPlus (1/2)+γMinus (1/2) := by
          calc
            p+p = (p-(ε/2)•h)+(p+(ε/2)•h) := by module
            _ = _ := hcomp.symm
        calc
          dPlus+dMinus = (p+dPlus)+(p+dMinus)-(p+p) := by module
          _ = _ := by rw [hsum]; module
      _ ≤ ‖p+dPlus-γPlus (1/2)‖+‖p+dMinus-γMinus (1/2)‖ := norm_add_le _ _
      _ ≤ κ*ε^4+κ*ε^4 := add_le_add
        (by simpa only [norm_sub_rev] using herrPlus)
        (by simpa only [norm_sub_rev] using herrMinus)
      _ = _ := by ring
  have hpoly : dPlus+dMinus = (ε^4/192)•e :=
    approxDisplacement_add_opposite_midpoint c J H h ε
  rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hdefect
  have hε4 : 0 < ε^4 := pow_pos hε 4
  have hnorm : ‖e‖/192 ≤ 2*κ := by
    apply le_of_mul_le_mul_right (a := ε^4) _ hε4
    nlinarith
  dsimp [κ] at hnorm
  linarith

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

theorem obstruction_of_localMidpointInvariance (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) {p : Space d} (hp : p ∈ Ω) (h : Space d) :
    obstruction (C p) (fderiv ℝ C p) h = 0 :=
  obstruction_of_short_complementary_pairs hΩ hp hc
    (localMidpointInvariance_arbitrarilyShort hΩ hp hc hm) h

theorem QuarticOn.of_midpoint (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) : QuarticOn Ω C :=
  fun _ hp h ↦ obstruction_of_localMidpointInvariance hΩ hc hm hp h

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def sectionValue (C : (Space d) → (Cubic d)) (e : (Space d) → (Space d)) (p : (Space d)) : ℝ :=
  ⟪K (C p) (e p) (e p),e p⟫_ℝ

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem unitize {v : (Space d)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem norm_le_of_unit_tests {v : (Space d)} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ w : (Space d), ‖w‖ = 1 → ⟪v,w⟫_ℝ ≤ b) : ‖v‖ ≤ b := by
  by_cases hz : v = 0
  · simpa [hz] using hb
  have h := hs _ (unitize hz)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖v‖⁻¹ * ‖v‖^2 = ‖v‖ := by field_simp
  rwa [hnorm] at h

private theorem attaining_vector {x w : (Space d)} {m : ℝ} (hm : 0 ≤ m)
    (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ m) (hpair : ⟪x,w⟫_ℝ = m) : x = m • w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real x (m • w)
  rw [real_inner_smul_right, hpair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, hw, mul_one] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, norm_nonneg (x-m • w)]

private theorem unit_pair_to_quadratic {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {w : (Space d)} (hw : ‖w‖ = 1) (v : (Space d)) : ⟪K c v v,w⟫_ℝ ≤ m*‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz, K]
  have hu := h _ w (unitize hz) hw
  simp only [K_smul_left, K_smul_right, real_inner_smul_left] at hu
  have hn := norm_pos_iff.mpr hz
  field_simp [hn.ne'] at hu
  linarith only [hu]

private theorem unit_pair_to_triple {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {u v w : (Space d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪K c u v,w⟫_ℝ ≤ m := by
  have h₁ := unit_pair_to_quadratic h hw (u+v)
  have h₂ := unit_pair_to_quadratic h (show ‖-w‖=1 by simpa using hw) (u-v)
  rw [norm_add_sq_real, hu, hv] at h₁
  rw [norm_sub_sq_real, hu, hv] at h₂
  simp only [sub_eq_add_neg, K_add_left, K_add_right, K_neg_left, K_neg_right,
    K_symm c v u, inner_add_left, inner_neg_right, inner_neg_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem cubic_diagonal_norm_bound (c : (Cubic d)) (a : ℝ) (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a) (z : (Space d)) :
    ‖K c z z‖ ≤ a*‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz,K]
  let S : Set (Space d) := sphere (0:(Space d)) 1
  let f := fun p : (Space d) × (Space d) ↦ ⟪K c p.1 p.1,p.2⟫_ℝ
  let g := fun p : (Space d) × (Space d) ↦ ⟪p.1,p.2⟫_ℝ
  have hf : Continuous f := by
    exact (((c.val.continuous.comp continuous_fst).clm_apply continuous_fst).inner continuous_snd)
  have hg : Continuous g := continuous_fst.inner continuous_snd
  have memS (v : (Space d)) : v ∈ S ↔ ‖v‖ = 1 := by simp [S]
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := ⟨_, (memS _).mpr (unitize hz)⟩
  obtain ⟨p,hp,hm⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne) hf.continuousOn
  let m := f p
  let T := (S ×ˢ S) ∩ {q | f q = m}
  have hT : IsCompact T := (hS.prod hS).inter_right (isClosed_eq hf continuous_const)
  obtain ⟨⟨v,w⟩,hwit,halign⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hg.continuousOn
  have hv := (memS _).mp hwit.1.1
  have hw := (memS _).mp hwit.1.2
  have hpair : ⟪K c v v,w⟫_ℝ = m := hwit.2
  have hub (i j : (Space d)) (hi : ‖i‖=1) (hj : ‖j‖=1) : ⟪K c i i,j⟫_ℝ ≤ m :=
    hm (show (i,j) ∈ S ×ˢ S from ⟨(memS _).mpr hi, (memS _).mpr hj⟩)
  have hm₀ : 0 ≤ m := by
    have hn := hub v (-w) hv (by simpa using hw)
    rw [inner_neg_right, hpair] at hn
    linarith
  have hvv : K c v v = m • w := attaining_vector hm₀ hw
    (norm_le_of_unit_tests hm₀ (fun j hj ↦ hub v j hv hj)) hpair
  have hvw : K c v w = m • v := by
    apply attaining_vector hm₀ hv (norm_le_of_unit_tests hm₀ (fun j hj ↦ unit_pair_to_triple hub hv hw hj))
    rw [K_selfAdjoint, real_inner_comm (K c v v) w, hpair]
  have han : 0 ≤ ⟪v,w⟫_ℝ := by
    have hn : (-v,w) ∈ T := ⟨⟨(memS _).mpr (by simpa using hv),hwit.1.2⟩, by simpa [f] using hpair⟩
    have h := halign hn
    change ⟪-v,w⟫_ℝ ≤ ⟪v,w⟫_ℝ at h
    rw [inner_neg_left] at h
    linarith
  let R := ‖v+w‖
  have hR : R^2 = 2 + 2*⟪v,w⟫_ℝ := by rw [norm_add_sq_real, hv, hw]; ring
  have hR₀ : 0 < R := by nlinarith [show 0 ≤ R from norm_nonneg _]
  let u := R⁻¹ • (v+w)
  have hunit : ‖u‖ = 1 := unitize (norm_pos_iff.mp hR₀)
  have hprod : K c v u = m • u := by
    simp only [u, K_smul_right, K_add_right, hvv, hvw]
    module
  have hnew : (u,v) ∈ T := by
    refine ⟨⟨(memS u).mpr hunit,(memS v).mpr hv⟩, ?_⟩
    change ⟪K c u u,v⟫_ℝ = m
    rw [K_selfAdjoint, K_symm c u v, hprod, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  have hmono := halign hnew
  change ⟪R⁻¹ • (v+w),v⟫_ℝ ≤ ⟪v,w⟫_ℝ at hmono
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm v w, ← div_eq_inv_mul] at hmono
  have hlt := (div_le_iff₀ hR₀).mp hmono
  have hRle : R ≤ 2*⟪v,w⟫_ℝ := by
    apply le_of_mul_le_mul_right (a := R) _ hR₀
    nlinarith only [hR,hlt]
  have hupper := real_inner_le_norm v w
  rw [hv,hw,one_mul] at hupper
  have heq : ⟪v,w⟫_ℝ = 1 := by
    have hp := pow_le_pow_left₀ hR₀.le hRle 2
    by_contra hne'
    have hlt' := lt_of_le_of_ne hupper hne'
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2*⟪v,w⟫_ℝ +1 by linarith) (sub_neg.mpr hlt')]
  have hvw' : v = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real v w, show 0 ≤ ‖v-w‖ from norm_nonneg _]
  have hma : m ≤ a := by simpa [← hvw', ← hpair] using diag v hv
  apply norm_le_of_unit_tests (mul_nonneg ha (sq_nonneg _))
  intro i hi
  exact (unit_pair_to_quadratic hub hi z).trans (mul_le_mul_of_nonneg_right hma (sq_nonneg _))

theorem maximizing_axis_product {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a)
    {e : (Space d)} (he : ‖e‖=1) (hmax : ⟪K c e e,e⟫_ℝ = a) : K c e e = a • e := by
  apply attaining_vector ha he _ hmax
  simpa [he] using cubic_diagonal_norm_bound c a ha diag e

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def directionProfile (z : (Space d)) : (Cubic d) →L[ℝ] ℝ :=
  (innerSL ℝ z).comp (((ContinuousLinearMap.apply ℝ (Space d) z).comp
    (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) z)).comp (cubicSubspace d).subtypeL)

theorem directionProfile_apply (z : (Space d)) (c : (Cubic d)) :
    directionProfile z c = ⟪K c z z,z⟫_ℝ := by
  change ⟪z,K c z z⟫_ℝ = _
  exact real_inner_comm _ _

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

theorem exists_maximizing_direction (c : (Cubic d)) :
    ∃ z ∈ closedBall (0:(Space d)) 1, amplitude c=directionProfile z c ∧
      ∀ w ∈ closedBall (0:(Space d)) 1, directionProfile w c ≤ directionProfile z c := by
  apply (isCompact_closedBall (0:(Space d)) 1).exists_sSup_image_eq_and_ge
    ⟨0,mem_closedBall_self zero_le_one⟩
  exact (continuous_directionProfile.comp (Continuous.prodMk_right c)).continuousOn

theorem directionProfile_le_amplitude {z : (Space d)} (hz : z ∈ closedBall (0:(Space d)) 1) (c : (Cubic d)) :
    directionProfile z c ≤ amplitude c := by
  obtain ⟨w,_,hw,hm⟩ := exists_maximizing_direction c
  rw [hw]
  exact hm z hz

theorem amplitude_nonneg (c : (Cubic d)) : 0 ≤ amplitude c := by
  simpa [directionProfile_apply,K] using directionProfile_le_amplitude
    (z := (0:(Space d))) (mem_closedBall_self zero_le_one) c

theorem exists_unit_max_of_pos {c : (Cubic d)} (ha : 0 < amplitude c) :
    ∃ e : (Space d), ‖e‖=1 ∧ directionProfile e c=amplitude c := by
  obtain ⟨w,hw,he,_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hw₀ : w≠0 := by
    rintro rfl
    simp [directionProfile_apply,K] at he
    linarith
  let e := ‖w‖⁻¹ • w
  have hpos := norm_pos_iff.mpr hw₀
  have hen : ‖e‖=1 := by simp [e,norm_smul,hpos.ne']
  have hre : ‖w‖ • e=w := by simp [e,smul_smul,hpos.ne']
  have hsc : directionProfile w c=‖w‖^3 * directionProfile e c := by
    conv_lhs => rw [← hre,directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right]
    rw [directionProfile_apply]
    ring
  have hle := directionProfile_le_amplitude (z := e) (by simp [mem_closedBall,dist_zero_right,hen]) c
  have hge : 1 ≤ ‖w‖^3 := by
    apply le_of_mul_le_mul_right (a := amplitude c) _ ha
    calc
      1*amplitude c = ‖w‖^3*directionProfile e c := by rw [one_mul,← hsc,← he]
      _ ≤ ‖w‖^3*amplitude c := mul_le_mul_of_nonneg_left hle (by positivity)
  have hone : ‖w‖=1 := by
    by_contra hn
    exact (not_lt_of_ge hge) (pow_lt_one₀ hpos.le (lt_of_le_of_ne hw₁ hn) (by decide))
  exact ⟨w,hone,he.symm⟩

theorem amplitude_eq_of_unit_max {c : (Cubic d)} {z : (Space d)} (hz : ‖z‖=1) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ w : (Space d), ‖w‖=1 → ⟪K c w w,w⟫_ℝ ≤ a) (he : ⟪K c z z,z⟫_ℝ =a) :
    amplitude c=a := by
  obtain ⟨w,hw,hw',_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hnorm := cubic_diagonal_norm_bound c a ha hm w
  apply le_antisymm
  · rw [hw',directionProfile_apply]
    calc
      _ ≤ ‖K c w w‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖w‖^2) * ‖w‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ a := by
        have hpow : ‖w‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw₁
        nlinarith only [mul_le_mul_of_nonneg_left hpow ha]
  · rw [← he,← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c

end EuclideanMidpointRigidity

end
end

section

open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem smooth_implicit_patch {f : E × F → G} {O : Set (E × F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hinv : ∀ v ∈ O, (fderiv ℝ f v ∘L .inr ℝ E F).IsInvertible)
    {u : E × F} (hu : u ∈ O) :
    ∃ (V : Set E) (D : Set (E × F)) (s : E → F), IsOpen V ∧ IsOpen D ∧ u ∈ D ∧
      ContDiffOn ℝ ∞ s V ∧ (∀ x ∈ V, f (x,s x)=f u) ∧
      ∀ y ∈ D, y.1 ∈ V ∧ (f y=f u → s y.1=y.2) := by
  have hc := hf.contDiffAt (hO.mem_nhds hu)
  have h₁ : (∞ : ℕ∞ω)≠0 := by decide
  let s := hc.implicitFunction h₁ (hinv u hu)
  have hs : s u.1=u.2 := hc.implicitFunction_apply_self h₁ _
  have hsc : ContDiffAt ℝ ∞ s u.1 := hc.contDiffAt_implicitFunction h₁ _
  have hgraph : Tendsto (fun x ↦ (x,s x)) (𝓝 u.1) (𝓝 u) := by
    simpa only [id_eq,hs,Prod.mk.eta] using (tendsto_id (x := 𝓝 u.1)).prodMk_nhds hsc.continuousAt
  obtain ⟨D,hD,hDo,huD⟩ := mem_nhds_iff.mp (hc.eventually_apply_eq_iff_implicitFunction h₁ (hinv u hu))
  have hnear : ∀ᶠ x in 𝓝 u.1, (x,s x) ∈ O ∩ D ∧ f (x,s x)=f u :=
    (hgraph.eventually ((hO.inter hDo).mem_nhds ⟨hu,huD⟩)).and
      (hc.eventually_apply_implicitFunction h₁ (hinv u hu))
  obtain ⟨V,hV,hVo,huV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V,D ∩ Prod.fst ⁻¹' V,s,hVo,hDo.inter (hVo.preimage continuous_fst),⟨huD,huV⟩,?_,
    fun x hx ↦ (hV hx).2,?_⟩
  · intro x hx
    let v := (x,s x)
    have hvO : v ∈ O := (hV hx).1.1
    have hvD : v ∈ D := (hV hx).1.2
    have hcv := hf.contDiffAt (hO.mem_nhds hvO)
    let g := hcv.implicitFunction h₁ (hinv v hvO)
    have hgs : g x=s x := hcv.implicitFunction_apply_self h₁ _
    have hgc : ContDiffAt ℝ ∞ g x := hcv.contDiffAt_implicitFunction h₁ _
    have ht : Tendsto (fun y ↦ (y,g y)) (𝓝 x) (𝓝 v) := by
      simpa only [id_eq,hgs,v] using (tendsto_id (x := 𝓝 x)).prodMk_nhds hgc.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply hgc.congr_of_eventuallyEq
    filter_upwards [ht.eventually (hDo.mem_nhds hvD),
      hcv.eventually_apply_implicitFunction h₁ (hinv v hvO)] with y hy he
    exact (hD hy).mp (he.trans (hV hx).2)
  · intro y hy
    exact ⟨hy.2,(hD hy.1).mp⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_spatial_inverse {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) (hinv : (fderiv ℝ f p).IsInvertible) :
    ∃ (V : Set F) (r : F → E), IsOpen V ∧ f p ∈ V ∧ r (f p)=p ∧ ContDiffOn ℝ ∞ r V ∧
      ∀ q ∈ V, r q ∈ W ∧ f (r q)=q ∧ (fderiv ℝ f (r q)).IsInvertible := by
  let W' := W ∩ fderiv ℝ f ⁻¹' {T : E →L[ℝ] F | T.IsInvertible}
  have hW' : IsOpen W' := (hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearEquiv.isOpen
  let O := (univ : Set F) ×ˢ W'
  have hO : IsOpen O := isOpen_univ.prod hW'
  let G := fun v : F × E ↦ f v.2-v.1
  have hmaps : MapsTo (Prod.snd : F × E → E) O W := fun v hv ↦ hv.2.1
  have hg : ContDiffOn ℝ ∞ G O :=
    (hf.comp contDiffOn_snd hmaps).sub contDiffOn_fst
  have hreg (v : F × E) (hv : v ∈ O) : (fderiv ℝ G v ∘L .inr ℝ F E).IsInvertible := by
    have hcomp := ((hg.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.comp
      v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((hf.contDiffAt (hW.mem_nhds hv.2.1)).differentiableAt (by simp)).hasFDerivAt.sub_const v.1
    have he : fderiv ℝ G v ∘L .inr ℝ F E=fderiv ℝ f v.2 := hcomp.unique hd
    exact he ▸ hv.2.2
  have hbase : (f p,p) ∈ O := ⟨trivial,hp,hinv⟩
  obtain ⟨V,D,r,hV,_,hD,hr,hsol,hgraph⟩ := smooth_implicit_patch hO hg hreg hbase
  obtain ⟨hpV,hrp⟩ := hgraph (f p,p) hD
  have he : r (f p)=p := hrp rfl
  let U := V ∩ r ⁻¹' W'
  have hU : IsOpen U := hr.continuousOn.isOpen_inter_preimage hV hW'
  refine ⟨U,r,hU,⟨hpV,by change r (f p) ∈ W'; rw [he]; exact hbase.2⟩,he,hr.mono inter_subset_left,?_⟩
  intro q hq
  refine ⟨hq.2.1,?_,hq.2.2⟩
  have h := hsol q hq.1
  change f (r q)-q=f p-f p at h
  exact sub_eq_zero.mp (h.trans (sub_self _))

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedDeriv_spatial_line {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (p v : U) (t : ℝ) (ht : p+t • v ∈ Ω) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ f (p+s • v)) t =
      iteratedFDeriv ℝ k f (p+t • v) (fun _ ↦ v) := by
  let A := (fun y : U ↦ p+y) ⁻¹' Ω
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hA : IsOpen A := hΩ.preimage (continuous_const.add continuous_id)
  have hB : IsOpen (L ⁻¹' A) := hA.preimage L.continuous
  have hshift : ContDiffOn ℝ ∞ (fun y : U ↦ f (p+y)) A :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx ↦ hx)
  have hcomp := L.iteratedFDerivWithin_comp_right hshift hA.uniqueDiffOn hB.uniqueDiffOn
    (show L t ∈ A from ht) (i := k) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)
  rw [iteratedFDerivWithin_of_isOpen k hB (show t ∈ L ⁻¹' A from ht),
    iteratedFDerivWithin_of_isOpen k hA (show L t ∈ A from ht),
    iteratedFDeriv_comp_add_left] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k ((fun y : U ↦ f (p+y)) ∘ L) t) (fun _ ↦ (1:ℝ)) = _
  rw [hcomp]
  simp [L]

def spatialTaylor (f : U → V) (n : ℕ) (p v : U) : V :=
  ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹) •
    iteratedFDeriv ℝ k f p (fun _ ↦ v)

theorem exists_spatialTaylor_bound {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {p : U} (hp : p ∈ Ω) (n : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ v : U, ‖v‖ < ρ →
      ‖f (p+v) - spatialTaylor f n p v‖ ≤ M*‖v‖^(n+1) := by
  let M := ‖iteratedFDeriv ℝ (n+1) f p‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have horder : (n : WithTop ℕ∞) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (n+1))
  have hcont := (hf.contDiffAt (hΩ.mem_nhds hp)).continuousAt_iteratedFDeriv
    (k := n+1) (by simpa only [Nat.cast_add, Nat.cast_one] using horder)
  have hb : ∀ᶠ x in 𝓝 p, ‖iteratedFDeriv ℝ (n+1) f x‖ < M :=
    hcont.norm (Iio_mem_nhds (show ‖iteratedFDeriv ℝ (n+1) f p‖ < M by dsimp [M]; linarith))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hp) hb)
  refine ⟨ρ,M/(n.factorial:ℝ),hρ,by positivity,?_⟩
  intro v hv
  let line := fun t : ℝ ↦ p+t • v
  let F := f ∘ line
  have hseg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line t ∈ ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [line, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hF {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ F t :=
    (hf.contDiffAt (hΩ.mem_nhds (hball (hseg ht)).1)).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have heval (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k F (Icc (0:ℝ) 1) t =
        iteratedFDeriv ℝ k f (line t) (fun _ ↦ v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hF ht).of_le (m := (k : ℕ)) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)) ht]
    exact iteratedDeriv_spatial_line hΩ hf p v t (hball (hseg ht)).1 k
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) F (Icc (0:ℝ) 1) t‖ ≤ M*‖v‖^(n+1) := by
    rw [heval _ ht]
    have h := (iteratedFDeriv ℝ (n+1) f (line t)).le_opNorm (fun _ ↦ v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hball (hseg ht)).2.le (by positivity))
  have hT := taylor_mean_remainder_bound (n := n) (show (0:ℝ) ≤ 1 from zero_le_one)
    (fun t (ht : t ∈ Icc (0:ℝ) 1) ↦ ((hF ht).of_le horder).contDiffWithinAt)
    (show (1:ℝ) ∈ Icc 0 1 by simp) hder
  rw [taylor_within_apply] at hT
  simp only [sub_zero, one_pow, mul_one, heval _ (show (0:ℝ) ∈ Icc 0 1 by simp),
    F, Function.comp_apply, line, zero_smul, one_smul, add_zero] at hT
  unfold spatialTaylor
  convert hT using 1
  ring

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev SpatialForm (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ U) V

def symmetricPart {n : ℕ} (B : SpatialForm U V n) : SpatialForm U V n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), B.domDomCongr σ

theorem symmetricPart_apply {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U) :
    symmetricPart B v = (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), B (v ∘ σ) := by
  classical
  simp [symmetricPart, ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def]

theorem symmetricPart_perm {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U)
    (τ : Equiv.Perm (Fin n)) : symmetricPart B (v ∘ τ) = symmetricPart B v := by
  classical
  rw [symmetricPart_apply, symmetricPart_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) ↦ B (v ∘ σ))

theorem symmetricPart_diagonal {n : ℕ} (B : SpatialForm U V n) (v : U) :
    symmetricPart B (fun _ ↦ v) = B (fun _ ↦ v) := by
  rw [symmetricPart_apply]
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Function.comp_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]

def listForm (B : ∀ k, SpatialForm U V k) (vs : List U) : V :=
  symmetricPart (B vs.length) vs.get

private theorem perm_get_equiv {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ σ : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (σ i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l l' _ ih =>
    obtain ⟨σ,hσ⟩ := ih
    let e := (finSuccEquiv l.length).trans (σ.optionCongr.trans (finSuccEquiv l'.length).symm)
    refine ⟨e,?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e]
    · simpa [e] using hσ j
  | swap a b l =>
    let σ : Equiv.Perm (Fin (l.length+2)) := Equiv.swap 0 1
    refine ⟨σ,?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · simp [σ]
    · simp [σ]
    · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ 1 := by
        change k.succ.succ ≠ (0 : Fin (l.length+1)).succ
        exact fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h)
      simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ,hσ⟩ := ih₁
    obtain ⟨τ,hτ⟩ := ih₂
    exact ⟨σ.trans τ, fun i ↦ (hσ i).trans (hτ (σ i))⟩

private theorem form_congr (B : ∀ k, SpatialForm U V k) {n m : ℕ} (hlen : n=m)
    (u : Fin n → U) (v : Fin m → U) (σ : Fin n ≃ Fin m) (hσ : ∀ i, u i = v (σ i)) :
    symmetricPart (B n) u = symmetricPart (B m) v := by
  subst m
  exact (congrArg (symmetricPart (B n)) (funext hσ)).trans
    (symmetricPart_perm _ _ σ)

theorem listForm_perm (B : ∀ k, SpatialForm U V k) {xs ys : List U} (h : xs.Perm ys) :
    listForm B xs = listForm B ys := by
  obtain ⟨σ,hσ⟩ := perm_get_equiv h
  exact form_congr B h.length_eq xs.get ys.get σ hσ

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

def same (p q : TimePolynomial) : Bool := (collect (p ++ scale (-1) q)).isEmpty

def differentiate (p : TimePolynomial) : TimePolynomial :=
  p.filterMap fun m ↦ if m.power = 0 then none else
    some {m with power := m.power-1, coeff := m.coeff*m.power}

def atTime (p : TimePolynomial) (t : ℚ) : TimePolynomial :=
  collect (p.map (fun m ↦ {m with power := 0, coeff := m.coeff*t^m.power}))

def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Term.value (m : Term) (f : Tree → V) (t : ℝ) : V :=
  ((m.coeff:ℝ)*t^m.power) • f m.tree

def value (p : TimePolynomial) (f : Tree → V) (t : ℝ) : V :=
  (p.map (fun m ↦ m.value f t)).sum

private theorem value_combine (m : Term) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (combine m p) f t = m.value f t + value p f t := by
  induction p with
  | nil =>
    by_cases hm : m.coeff = 0 <;> simp [combine, value, Term.value, hm]
  | cons n ns ih =>
    by_cases ht : m.tree = n.tree ∧ m.power = n.power
    · by_cases hc : m.coeff + n.coeff = 0
      · have h' : m.coeff = -n.coeff := eq_neg_of_add_eq_zero_left hc
        simp [combine, ht, value, Term.value, h']
      · simp [combine, ht, hc, value, Term.value, add_mul, add_smul, add_assoc]
    · simp only [combine, if_neg ht, value, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      abel

theorem value_collect (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (collect p) f t = value p f t := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change value (combine m (collect ms)) f t = m.value f t + value ms f t
    rw [value_combine, ih]

theorem value_scale (s : ℚ) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (scale s p) f t = (s:ℝ) • value p f t := by
  induction p with
  | nil => simp [scale,value]
  | cons m ms ih =>
    change ({m with coeff := s*m.coeff}:Term).value f t + value (scale s ms) f t =
      (s:ℝ) • (m.value f t + value ms f t)
    simp [Term.value, ih, smul_add, smul_smul, mul_assoc]

theorem same_sound {p q : TimePolynomial} (h : same p q = true) (f : Tree → V) (t : ℝ) :
    value p f t = value q f t := by
  have hc : collect (p ++ scale (-1) q) = [] := List.isEmpty_iff.mp h
  have hv := congrArg (fun s ↦ value s f t) hc
  change value (collect (p ++ scale (-1) q)) f t = 0 at hv
  rw [value_collect] at hv
  have happ (a b : TimePolynomial) : value (a++b) f t = value a f t+value b f t := by
    simp [value]
  rw [happ, value_scale] at hv
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using hv

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

def compositions : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, k+1 => (List.range n).flatMap fun i ↦
      (compositions (n-(i+1)) k).map ((i+1) :: ·)

def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def productTerm (ps : List Term) (u v : Term) : Option Term := do
  let tree ← product (ps.map Term.tree) u.tree v.tree
  return ⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩

def applyProduct (positions : List TimePolynomial) (left right : TimePolynomial) : TimePolynomial :=
  (choices positions).flatMap fun ps ↦
    left.flatMap fun u ↦ right.filterMap (productTerm ps u)

def forcing (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) : TimePolynomial :=
  collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap fun ds ↦
      let positions := (ds.take s).map (fun j ↦ paths[j]?.getD [])
      match ds.drop s with
      | [i,j] => scale (-σ/(s.factorial:ℚ))
          (applyProduct positions (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
      | _ => [])

def signedPaths (σ : ℚ) : List TimePolynomial :=
  [2,3,4,5,6].foldl (fun paths n ↦ paths ++ [dirichlet (forcing σ paths n)])
    [[],[⟨.direction,1,1⟩]]

def midpointCoefficient (n : ℕ) : TimePolynomial :=
  collect (atTime ((signedPaths 1)[n]?.getD []) 0 ++ atTime ((signedPaths (-1))[n]?.getD []) 0)

def boundaryEquations (σ : ℚ) : Bool :=
  let paths := signedPaths σ
  [2,3,4,5,6].all fun n ↦
    let p := paths[n]?.getD []
    same (differentiate (differentiate p)) (forcing σ paths n) &&
      same (atTime p (-1)) [] && same (atTime p 1) []

def canonical : Tree → Tree
  | .direction => .direction
  | t@(.k u v) => (product [] (canonical u) (canonical v)).getD t
  | t@(.j p u v) => (product [canonical p] (canonical u) (canonical v)).getD t
  | t@(.hess p q u v) => (product [canonical p,canonical q] (canonical u) (canonical v)).getD t
  | t@(.third p q r u v) =>
    (product [canonical p,canonical q,canonical r] (canonical u) (canonical v)).getD t
  | t@(.fourth p q r s u v) =>
    (product [canonical p,canonical q,canonical r,canonical s] (canonical u) (canonical v)).getD t

def literal (rows : List (ℚ × Tree)) : TimePolynomial :=
  rows.map fun (q,t) ↦ ⟨canonical t,0,q⟩

def affineSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let l := Tree.k h k
  let m := Tree.k h l
  let n := Tree.k k k
  let L := Tree.k h
  let U := Tree.j h k h
  let V := Tree.j k h h
  let T := Tree.j h h h
  scale (1/180) (literal [
    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
    (2,L (.k k T)), (4,L (.j h l h)), (12,L (.j h k k)),
    (-18,L (.j k k h)), (-6,L (.j l h h)),
    (12,.k k (L T)), (-16,.k k U), (26,.k k V), (-12,.k l T),
    (24,.j h m h), (-8,.j h n h), (-4,.j h l k),
    (-32,.j k l h), (9,.j k k k), (12,.j l k h),
    (-22,.j m h h), (14,.j n h h)])

def higherSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let U := Tree.j h h h
  let V := Tree.hess h h h h
  let W := Tree.third h h h h h
  literal [
    (1/90,.k h W), (-1/45,.j h h V), (7/180,.j V h h),
    (-1/180,.hess h h h U), (1/60,.hess h U h h),
    (-1/45,.third h h h h k), (1/40,.third h h k h h)]

end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem value_append (p q : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (p++q) f t = value p f t+value q f t := by simp [value]

theorem value_atTime (p : TimePolynomial) (f : Tree → V) (s : ℚ) (t : ℝ) :
    value (atTime p s) f t = value p f (s:ℝ) := by
  rw [atTime,value_collect]
  induction p with
  | nil => rfl
  | cons m ms ih =>
    exact congrArg₂ (·+·) (show ({m with power := 0, coeff := m.coeff*s^m.power}:Term).value f t =
      m.value f (s:ℝ) by simp [Term.value]) ih

private theorem hasDerivAt_term (m : Term) (f : Tree → V) (t : ℝ) :
    HasDerivAt (m.value f) (((m.coeff:ℝ)*m.power*t^(m.power-1)) • f m.tree) t := by
  have h := ((hasDerivAt_pow m.power t).const_mul (m.coeff:ℝ)).smul_const (f m.tree)
  change HasDerivAt (fun x : ℝ ↦ ((m.coeff:ℝ)*x^m.power) • f m.tree) _ t
  simpa only [mul_assoc] using h

theorem hasDerivAt_value (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    HasDerivAt (value p f) (value (differentiate p) f t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons m ms ih =>
    have h := (hasDerivAt_term m f t).fun_add ih
    change HasDerivAt (fun x ↦ m.value f x + value ms f x) _ t
    by_cases hz : m.power = 0
    · simpa [differentiate, hz] using h
    · simp only [differentiate, List.filterMap_cons, hz, reduceIte]
      change HasDerivAt _ (({m with power := m.power-1, coeff := m.coeff*m.power}:Term).value f t +
        value (differentiate ms) f t) t
      simpa [Term.value] using h

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}
abbrev Derivatives (d : ℕ) := ∀ k, SpatialForm (Space d) (Cubic d) k

def Tree.realize (D : Derivatives d) (z : (Space d)) : Tree → (Space d)
  | .direction => z
  | .k u v => K (listForm D []) (u.realize D z) (v.realize D z)
  | .j p u v => K (listForm D [p.realize D z]) (u.realize D z) (v.realize D z)
  | .hess p q u v => K (listForm D [p.realize D z,q.realize D z]) (u.realize D z) (v.realize D z)
  | .third p q r u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z])
      (u.realize D z) (v.realize D z)
  | .fourth p q r s u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z,s.realize D z])
      (u.realize D z) (v.realize D z)

private theorem insertTree_perm (x : Tree) (xs : List Tree) :
    (insertTree x xs).Perm (x::xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertTree]
    split
    · rfl
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

private theorem sorted_perm (xs : List Tree) : (xs.foldr insertTree []).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (insertTree_perm x _).trans (ih.cons x)

private theorem branch_realize {ps : List Tree} {u v w : Tree} (hw : branch ps u v = some w)
    (D : Derivatives d) (z : (Space d)) :
    w.realize D z = K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  unfold branch at hw
  split at hw <;> simp_all <;> subst w <;> rfl

theorem product_realize {ps : List Tree} {u v w : Tree} (hw : product ps u v = some w)
    (D : Derivatives d) (z : (Space d)) :
    w.realize D z = K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  have hs := listForm_perm D ((sorted_perm ps).map (Tree.realize D z))
  unfold product at hw
  split at hw
  · simpa only [hs] using branch_realize hw D z
  · rw [K_symm]
    simpa only [hs] using branch_realize hw D z

private theorem branch_exists (ps : List Tree) (u v : Tree) (hs : ps.length ≤ 4) :
    ∃ w, branch ps u v = some w := by
  rcases ps with _ | ⟨a,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨b,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨c,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨d,ps⟩
  · exact ⟨_,rfl⟩
  rcases ps with _ | ⟨e,ps⟩
  · exact ⟨_,rfl⟩
  simp at hs
  omega

theorem product_exists (ps : List Tree) (u v : Tree) (hs : ps.length ≤ 4) :
    ∃ w, product ps u v = some w := by
  have hl := (sorted_perm ps).length_eq.trans_le hs
  unfold product
  split <;> exact branch_exists _ _ _ hl

def fieldDerivatives (C : (Space d) → (Cubic d)) (p : (Space d)) : Derivatives d :=
  fun k ↦ iteratedFDeriv ℝ k C p

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def taylorModel (D : Derivatives d) (n : ℕ) (v : (Space d)) : (Cubic d) :=
  ((List.range (n+1)).map fun s ↦ (s.factorial:ℝ)⁻¹ • listForm D (List.replicate s v)).sum

theorem listForm_replicate (D : Derivatives d) (n : ℕ) (v : (Space d)) :
    listForm D (List.replicate n v) = D n (fun _ ↦ v) := by
  have hv : (List.replicate n v).get = fun _ ↦ v := by
    funext i
    simp
  rw [listForm, hv, symmetricPart_diagonal]
  exact congrArg (fun k ↦ D k (fun _ ↦ v)) (List.length_replicate (n := n) (a := v))

theorem sum_map_range {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem taylorModel_field (C : (Space d) → (Cubic d)) (p : (Space d)) (n : ℕ) (v : (Space d)) :
    taylorModel (fieldDerivatives C p) n v = spatialTaylor C n p v := by
  simp only [taylorModel, listForm_replicate, sum_map_range, fieldDerivatives, spatialTaylor]

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V α : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (D : ∀ k, SpatialForm U V k)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private theorem get_cons_eq (a : U) (xs : List U) :
    (a::xs).get = Fin.cons a xs.get := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem listForm_head_add (a b : U) (xs : List U) :
    listForm D ((a+b)::xs) = listForm D (a::xs) + listForm D (b::xs) := by
  simpa only [listForm, List.length_cons, get_cons_eq] using
    (symmetricPart (D (xs.length+1))).cons_add xs.get a b

private theorem listForm_head_smul (a : U) (s : ℝ) (xs : List U) :
    listForm D ((s • a)::xs) = s • listForm D (a::xs) := by
  simpa only [listForm, List.length_cons, get_cons_eq] using
    (symmetricPart (D (xs.length+1))).cons_smul xs.get s a

private theorem listForm_middle (pre post : List U) (a : U) :
    listForm D (pre ++ a::post) = listForm D (a::(pre++post)) :=
  listForm_perm D List.perm_middle

theorem listForm_middle_add (pre post : List U) (a b : U) :
    listForm D (pre ++ (a+b)::post) =
      listForm D (pre ++ a::post) + listForm D (pre ++ b::post) := by
  simp only [listForm_middle D pre post, listForm_head_add]

theorem listForm_middle_smul (pre post : List U) (s : ℝ) (a : U) :
    listForm D (pre ++ (s • a)::post) = s • listForm D (pre ++ a::post) := by
  simp only [listForm_middle D pre post, listForm_head_smul]

private theorem listForm_middle_sum (pre post : List U) (vs : List α) (f : α → U) :
    listForm D (pre ++ (vs.map f).sum::post) =
      (vs.map (fun a ↦ listForm D (pre ++ (f a)::post))).sum := by
  induction vs with
  | nil => simpa using listForm_middle_smul D pre post 0 (0:U)
  | cons m ms ih => simp only [List.map_cons, List.sum_cons, listForm_middle_add, ih]

theorem listForm_product_scalars (xs : List α) (s : α → ℝ) (f : α → U) :
    listForm D (xs.map fun a ↦ s a • f a) = (xs.map s).prod • listForm D (xs.map f) := by
  suffices ∀ pre : List U, listForm D (pre ++ xs.map fun a ↦ s a • f a) =
        (xs.map s).prod • listForm D (pre ++ xs.map f) by simpa using this []
  induction xs with
  | nil => intro pre; simp
  | cons a xs ih =>
    intro pre
    simp only [List.map_cons, List.prod_cons, listForm_middle_smul, mul_smul]
    simpa using congrArg (fun v : V ↦ s a • v) (ih (pre ++ [f a]))

theorem sum_flatMap_eq {γ δ : Type*} [AddMonoid δ] (l : List γ) (F : γ → List δ) :
    (l.flatMap F).sum = (l.map fun a ↦ (F a).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

theorem listForm_choices (xss : List (List α)) (f : α → U) :
    listForm D (xss.map fun vs ↦ (vs.map f).sum) =
      ((Jet.choices xss).map fun args ↦ listForm D (args.map f)).sum := by
  suffices ∀ pre : List U, listForm D (pre ++ xss.map fun vs ↦ (vs.map f).sum) =
      ((Jet.choices xss).map fun args ↦ listForm D (pre ++ args.map f)).sum by simpa using this []
  induction xss with
  | nil => intro pre; simp [Jet.choices]
  | cons vs ss ih =>
    intro pre
    simp only [List.map_cons, listForm_middle_sum, Jet.choices, List.map_flatMap, sum_flatMap_eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simpa [List.map_map, Function.comp_def] using ih (pre ++ [f a])

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathApply : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let ev := fun (a : C(I,E →L[ℝ] F)) (h : C(I,E)) ↦
    (⟨fun i ↦ a i (h i),a.continuous.clm_apply h.continuous⟩ : C(I,F))
  let B := LinearMap.mk₂ ℝ ev (by intros; ext; rfl) (by intros; ext; rfl)
    (by intro a h k; ext i; exact (a i).map_add _ _) (by intro r a h; ext i; exact (a i).map_smul r _)
  refine LinearMap.mkContinuous₂ (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 ?_
  intro a h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  change ‖a i (h i)‖ ≤ _
  rw [one_mul]
  exact ((a i).le_opNorm (h i)).trans (mul_le_mul (a.norm_coe_le_norm i) (h.norm_coe_le_norm i)
    (norm_nonneg (h i)) (norm_nonneg a))

theorem postcomp_hasFDerivAt {f : E → F} (hf : ContDiff ℝ 1 f) (g : C(I,E)) :
    HasFDerivAt (ContinuousMap.comp (⟨f,hf.continuous⟩ : C(E,F)))
      (pathApply ((⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F)).comp g)) g := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩
  let A : C(I,E) → C(I,E →L[ℝ] F) := ContinuousMap.comp D
  have ha : Continuous A := ContinuousMap.continuous_postcomp D
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := (Metric.continuousAt_iff (f := A) (a := g)).mp ha.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(I,E)) hδ] with h hh
  have hh' : ‖h‖<δ := by simpa [Metric.mem_ball,dist_zero_right] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro i
  let q := fun s : ℝ ↦ g i+s • h i
  let R := fun s : ℝ ↦ f (q s)-s • (fderiv ℝ f (g i) (h i))
  let R' := fun s : ℝ ↦ (fderiv ℝ f (q s)-fderiv ℝ f (g i)) (h i)
  have hd (s : ℝ) : HasDerivAt R (R' s) s := by
    have hq : HasDerivAt q (h i) s := by simpa [q] using ((hasDerivAt_id s).smul_const (h i)).const_add (g i)
    have h₁ := ((hf.differentiable (by decide) (q s)).hasFDerivAt.comp_hasDerivAt s hq)
    have h₂ := (hasDerivAt_id s).smul_const (fderiv ℝ f (g i) (h i))
    simpa [R,R',Function.comp_def] using h₁.fun_sub h₂
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖R' s‖≤ε*‖h‖ := by
    have hgs : dist (g+s • h) g<δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2.le).trans_lt hh'
    have hclose := hnear hgs
    have hpoint := (ContinuousMap.dist_apply_le_dist (f := A (g+s • h)) (g := A g) i).trans hclose.le
    change dist (fderiv ℝ f (q s)) (fderiv ℝ f (g i)) ≤ ε at hpoint
    have hnorm : ‖fderiv ℝ f (q s)-fderiv ℝ f (g i)‖≤ε := by
      rwa [dist_eq_norm (fderiv ℝ f (q s)) (fderiv ℝ f (g i))] at hpoint
    exact ((fderiv ℝ f (q s)-fderiv ℝ f (g i)).le_opNorm _).trans
      (mul_le_mul hnorm (h.norm_coe_le_norm i) (norm_nonneg _) hε.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ ↦ (hd s).hasDerivWithinAt) hb
  change ‖f (g i+h i)-f (g i)-fderiv ℝ f (g i) (h i)‖≤ε*‖h‖
  simpa [R,q,sub_sub_sub_comm,sub_right_comm] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem postcomp_contDiff_nat (n : ℕ) (f : C(E,F)) (hf : ContDiff ℝ n (f : E → F)) :
    ContDiff ℝ n (f.comp : C(I,E) → C(I,F)) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp f)
  | succ n ih =>
    have hs : ContDiff ℝ ((n:ℕ∞ω)+1) (f : E → F) := hf
    obtain ⟨hfd,_,hDs⟩ := contDiff_succ_iff_fderiv.mp hs
    have h₁ : ContDiff ℝ 1 (f : E → F) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hDs.continuous⟩
    let A := fun g : C(I,E) ↦ pathApply (D.comp g)
    have he (g : C(I,E)) : HasFDerivAt f.comp (A g) g := postcomp_hasFDerivAt h₁ g
    have heq : fderiv ℝ (f.comp : C(I,E) → C(I,F))=A := funext (fun g ↦ (he g).fderiv)
    change ContDiff ℝ ((n:ℕ∞ω)+1) (f.comp : C(I,E) → C(I,F))
    apply (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (n:ℕ∞ω)) (f := (f.comp : C(I,E) → C(I,F)))).mpr
    refine ⟨fun g ↦ (he g).differentiableAt,by simp,?_⟩
    rw [heq]
    exact (pathApply (I := I) (E := E) (F := F)).contDiff.comp (ih D hDs)

theorem postcomp_contDiff (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) :
    ContDiff ℝ ∞ (f.comp : C(I,E) → C(I,F)) :=
  contDiff_infty.mpr fun n ↦ postcomp_contDiff_nat n f (contDiff_infty.mp hf n)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dirichletInput (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (y : (C(I,E))) : (C(I,E)) := y-G (f.comp y)

theorem contDiff_dirichletInput (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) :
    ContDiff ℝ ∞ (dirichletInput G f) :=
  contDiff_id.sub (G.contDiff.comp (postcomp_contDiff f hf))

theorem hasFDerivAt_dirichletInput_rest (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F))
    (p : E) (hDf : fderiv ℝ (f : E → F) p=0) :
    HasFDerivAt (dirichletInput G f) (ContinuousLinearMap.id ℝ (C(I,E))) (ContinuousMap.const I p) := by
  let u := ContinuousMap.const I p
  have hd := postcomp_hasFDerivAt (hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp) : ContDiff ℝ 1 (f : E → F)) u
  have hz : HasFDerivAt (𝕜 := ℝ) (fun y : (C(I,E)) ↦ f.comp y) 0 u := by
    apply hd.congr_fderiv
    ext v i
    change fderiv ℝ (f : E → F) p (v i)=0
    rw [hDf,zero_apply]
  have h := (hasFDerivAt_id u).fun_sub (G.hasFDerivAt.comp u hz)
  rw [ContinuousLinearMap.comp_zero,sub_zero] at h
  exact h

variable [CompleteSpace E]

theorem smooth_green_response (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F))
    {p : E} (hfp : f p=0) (hDf : fderiv ℝ (f : E → F) p=0)
    {U : Set (C(I,E))} (hU : IsOpen U) (hpU : ContinuousMap.const I p ∈ U) :
    ∃ (V : Set (C(I,E))) (s : (C(I,E)) → (C(I,E))), IsOpen V ∧ ContinuousMap.const I p ∈ V ∧
      s (ContinuousMap.const I p)=ContinuousMap.const I p ∧ ContDiffOn ℝ ∞ s V ∧
      ∀ a ∈ V, s a ∈ U ∧ s a=a+G (f.comp (s a)) ∧ (fderiv ℝ (dirichletInput G f) (s a)).IsInvertible := by
  let u := ContinuousMap.const I p
  have hf₀ : f.comp u=0 := by ext i; exact hfp
  have hR : dirichletInput G f u=u := by rw [dirichletInput,hf₀,map_zero,sub_zero]
  have hi : (fderiv ℝ (dirichletInput G f) u).IsInvertible := by
    rw [(hasFDerivAt_dirichletInput_rest G f hf p hDf).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ (C(I,E)),rfl⟩
  obtain ⟨V,s,hV,hV₀,hs₀,hs,hq⟩ := smooth_spatial_inverse hU (contDiff_dirichletInput G f hf).contDiffOn hpU hi
  rw [hR] at hV₀ hs₀
  refine ⟨V,s,hV,hV₀,hs₀,hs,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := hq a ha
  change s a-G (f.comp (s a))=a at h₂
  exact ⟨h₁,sub_eq_iff_eq_add.mp h₂,h₃⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_smooth_representative {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨b,hb,_,hs,_,hb₀⟩ := exists_contDiff_tsupport_subset (n := (⊤:ℕ∞)) (hW.mem_nhds hp)
  let k := fun x ↦ Real.smoothTransition (2*b x)
  have hk : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (contDiff_const.mul hs)
  refine ⟨fun x ↦ k x • f x,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hk.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hx))
    · have hnb : x ∉ tsupport b := fun h ↦ hx (hb h)
      apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnb] with y hy
      simp [k,show b y=0 from hy,Real.smoothTransition.zero]
  · have htwo : Continuous (fun x ↦ (2:ℝ)*b x) := continuous_const.mul hs.continuous
    have hnear : ∀ᶠ x in 𝓝 p, 1<2*b x :=
      htwo.continuousAt (Ioi_mem_nhds (show 1<2*b p by rw [hb₀]; norm_num))
    filter_upwards [hnear] with x hx
    simp [k,Real.smoothTransition.one_of_one_le hx.le]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def geodesicForce (C : (Space d) → Cubic d) (σ : ℝ) (z : ((Space d) × (Space d))) := -σ • K (C z.1) z.2 z.2

theorem contDiff_geodesicForce {C : (Space d) → Cubic d} (hC : ContDiff ℝ ∞ C) (σ : ℝ) :
    ContDiff ℝ ∞ (geodesicForce C σ) := by
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := Cubic d) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have h : ContDiff ℝ ∞ (fun z : ((Space d) × (Space d)) ↦ inc (C z.1)) := (hi.comp hC).comp contDiff_fst
  exact (((h.clm_apply contDiff_snd).clm_apply contDiff_snd).const_smul (-σ))

def affinePhaseMap : ((Space d) × (Space d)) →L[ℝ] (PhaseCurve d) := by
  let L : ((Space d) × (Space d)) →ₗ[ℝ] (PhaseCurve d) := {
    toFun := fun q ↦ affinePhase q.1 q.2
    map_add' := by
      intro a b
      ext t : 1
      apply Prod.ext <;> simp [affinePhase] <;> module
    map_smul' := by
      intro r a
      ext t : 1
      apply Prod.ext <;> simp [affinePhase,smul_sub,smul_add,smul_comm r] }
  exact LinearMap.toContinuousLinearMap L

@[simp] theorem affinePhaseMap_apply (q : ((Space d) × (Space d))) : affinePhaseMap q=affinePhase q.1 q.2 := rfl

@[simp] theorem affinePhase_diagonal (p : (Space d)) : affinePhase p p=ContinuousMap.const UnitInterval (p,(0:(Space d))) := by
  ext t : 1; simp [affinePhase]

structure SmoothEndpointFamily (C : (Space d) → Cubic d) (σ : ℝ) (p : (Space d)) (r : ℝ) where
  domain : Set ((Space d) × (Space d))
  isOpen : IsOpen domain
  center : (p,p) ∈ domain
  phase : ((Space d) × (Space d)) → (PhaseCurve d)
  smooth : ContDiffOn ℝ ∞ phase domain
  rest : phase (p,p)=ContinuousMap.const UnitInterval (p,0)
  force : C(((Space d) × (Space d)),(Space d))
  smoothForce : ContDiff ℝ ∞ (force : ((Space d) × (Space d)) → (Space d))
  forceGerm : ∀ q ∈ domain, ∀ t : UnitInterval, (force : ((Space d) × (Space d)) → (Space d)) =ᶠ[𝓝 (phase q t)] geodesicForce C σ
  equation : ∀ q ∈ domain, phase q=affinePhase q.1 q.2+greenOperator (force.comp (phase q))
  regular : ∀ q ∈ domain, (fderiv ℝ (dirichletInput greenOperator force) (phase q)).IsInvertible
  small : ∀ q ∈ domain, dist (phase q) (ContinuousMap.const UnitInterval (p,0))< r

theorem exists_smooth_endpoint_family {Ω : Set (Space d)} (hΩ : IsOpen Ω) {C : (Space d) → Cubic d}
    (hC : ContDiffOn ℝ ∞ C Ω) {p : (Space d)} (hp : p ∈ Ω) (σ : ℝ) {r : ℝ} (hr : 0< r) :
    Nonempty (SmoothEndpointFamily C σ p r) := by
  obtain ⟨g,hg,heq⟩ := local_smooth_representative hΩ hC hp
  obtain ⟨W,hWg,hW,hpW⟩ := _root_.mem_nhds_iff.mp heq
  obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
  let ρ := min r ε
  have hρ : 0<ρ := lt_min hr hε
  let u : (PhaseCurve d) := ContinuousMap.const UnitInterval (p,0)
  let f : C(((Space d) × (Space d)),(Space d)) := ⟨geodesicForce g σ,(contDiff_geodesicForce hg σ).continuous⟩
  have hf : ContDiff ℝ ∞ (f : ((Space d) × (Space d)) → (Space d)) := contDiff_geodesicForce hg σ
  have hfp : f (p,0)=0 := by simp [f,geodesicForce,K]
  have hDf : fderiv ℝ (f : ((Space d) × (Space d)) → (Space d)) (p,0)=0 :=
    (hasStrictFDerivAt_acceleration_zero (hg.contDiffAt.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) σ).hasFDerivAt.fderiv
  obtain ⟨V,s,hV,hV₀,hs₀,hs,hsol⟩ := smooth_green_response greenOperator f hf hfp hDf isOpen_ball (mem_ball_self hρ : u ∈ ball u ρ)
  let D := (affinePhaseMap : ((Space d) × (Space d)) → (PhaseCurve d)) ⁻¹' V
  have hD : IsOpen D := hV.preimage affinePhaseMap.continuous
  have hpp : affinePhaseMap (p,p)=u := by rw [affinePhaseMap_apply,affinePhase_diagonal]
  have hpD : (p,p) ∈ D := by change affinePhaseMap (p,p) ∈ V; rwa [hpp]
  let Y := s ∘ affinePhaseMap
  have hYs : ContDiffOn ℝ ∞ Y D := hs.comp affinePhaseMap.contDiff.contDiffOn (fun _ h ↦ h)
  have hYr : Y (p,p)=u := by change s (affinePhaseMap (p,p))=u; rw [hpp]; exact hs₀
  refine ⟨⟨D,hD,hpD,Y,hYs,hYr,f,hf,?_,fun q hq ↦ (hsol _ hq).2.1,
    fun q hq ↦ (hsol _ hq).2.2,fun q hq ↦ lt_of_lt_of_le (hsol _ hq).1 (min_le_left _ _)⟩⟩
  intro q hq t
  have hd := (ContinuousMap.dist_apply_le_dist (f := Y q) (g := u) t).trans_lt (show dist (Y q) u<ρ from (hsol _ hq).1)
  have hfst : dist (Y q t).1 p≤ dist (Y q t) (p,0) := le_max_left _ _
  have hx : (Y q t).1 ∈ W := hεW (hfst.trans_lt (hd.trans_le (min_le_right _ _)))
  have hn : ∀ᶠ z in 𝓝 (Y q t), z.1 ∈ W := continuous_fst.continuousAt (hW.mem_nhds hx)
  filter_upwards [hn] with z hz
  change -σ • K (g z.1) z.2 z.2= -σ • K (C z.1) z.2 z.2
  rw [show g z.1=C z.1 from hWg hz]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def middleParameter : UnitInterval := ⟨midpointTime,by constructor <;> norm_num [midpointTime]⟩

namespace SmoothEndpointFamily
variable {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def source (q : ((Space d) × (Space d))) : AccelerationCurve d := F.force.comp (F.phase q)
def position (q : ((Space d) × (Space d))) := bvpPosition q.1 q.2 (F.source q)
def velocity (q : ((Space d) × (Space d))) := bvpVelocity q.1 q.2 (F.source q)

theorem phase_eq {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (t : UnitInterval) :
    (F.position q t,F.velocity q t)=F.phase q t := by
  simpa only [position,velocity,source,bvpPosition,bvpVelocity,ContinuousMap.add_apply,affinePhase,
    ContinuousMap.coe_mk,Prod.mk_add_mk,greenOperator_apply] using
    (congrArg (fun y : (PhaseCurve d) ↦ y t) (F.equation q hq)).symm

theorem short {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) :
    IsShortGeodesic C σ p r q.1 q.2 (F.position q) (F.velocity q) := by
  refine ⟨⟨fun t _ ↦ hasDerivAt_bvpPosition _ _ _ t,?_⟩,bvpPosition_zero _ _ _,bvpPosition_one _ _ _,?_⟩
  · intro t ht
    have h := hasDerivAt_bvpVelocity q.1 q.2 (F.source q) t
    rw [pathExtend_mem _ t ht] at h
    have hacc := (F.forceGerm q hq ⟨t,ht⟩).self_of_nhds
    change F.force (F.phase q ⟨t,ht⟩)=geodesicForce C σ (F.phase q ⟨t,ht⟩) at hacc
    rw [← F.phase_eq hq ⟨t,ht⟩] at hacc
    change HasDerivAt (F.velocity q) ((F.force.comp (F.phase q)) ⟨t,ht⟩) t at h
    have hforce : (F.force.comp (F.phase q)) ⟨t,ht⟩= -σ • K (C (F.position q t)) (F.velocity q t) (F.velocity q t) := by
      change F.force (F.phase q ⟨t,ht⟩)=_
      rw [← F.phase_eq hq ⟨t,ht⟩]
      exact hacc
    rwa [hforce] at h
  · intro t ht
    have h := (ContinuousMap.dist_apply_le_dist (f := F.phase q) (g := ContinuousMap.const UnitInterval (p,0)) ⟨t,ht⟩).trans_lt (F.small q hq)
    rw [← F.phase_eq hq ⟨t,ht⟩] at h
    change max (dist (F.position q t) p) (dist (F.velocity q t) 0)< r at h
    simpa only [dist_eq_norm,sub_zero] using max_lt_iff.mp h

theorem midpoint_eq {Ω : Set (Space d)} {W : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)}
    (hA : IsCanonicalLocalMidpoint Ω C σ p r W A) {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (hw : q ∈ W) :
    (F.phase q middleParameter).1=A q.1 q.2 := by
  obtain ⟨γ,v,_,ha,hu⟩ := hA.2.2.2.2 q.1 q.2 hw
  rw [← F.phase_eq hq middleParameter,ha]
  exact (hu _ _ (F.short hq) _ middleParameter.property).1

end SmoothEndpointFamily

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem coeff_product (ps : List Term) (t : ℝ) :
    ((ps.map Term.coeff).prod:ℝ) * t^(ps.map Term.power).sum =
      (ps.map (fun a ↦ (a.coeff:ℝ)*t^a.power)).prod := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Rat.cast_mul, pow_add, ← ih]
    ring

private theorem productTerm_value (ps : List Term) (u v : Term) (hs : ps.length ≤ 4)
    (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    ∃ w, productTerm ps u v = some w ∧
      w.value f t = K (listForm D (ps.map (fun a ↦ a.value f t))) (u.value f t) (v.value f t) := by
  let f := Tree.realize D h
  obtain ⟨tree,ht⟩ := product_exists (ps.map Term.tree) u.tree v.tree (by simpa using hs)
  refine ⟨⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩,
    by simp [productTerm,ht],?_⟩
  simp only [Term.value, Rat.cast_mul, pow_add]
  rw [product_realize ht D h, listForm_product_scalars (D := D)]
  simp only [K_smul_coeff, K_smul_left, K_smul_right, smul_smul, List.map_map, Function.comp_def]
  rw [← coeff_product ps t]
  congr 1
  ring

private theorem value_right (ps : List Term) (u : Term) (right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (right.filterMap (productTerm ps u)) f t =
      K (listForm D (ps.map (fun a ↦ a.value f t))) (u.value f t) (value right f t) := by
  dsimp only
  induction right with
  | nil => simp [value,K]
  | cons v vs ih =>
    obtain ⟨w,hw,hval⟩ := productTerm_value ps u v hs D h t
    simp only [List.filterMap_cons,hw]
    change w.value _ t + value (vs.filterMap _) _ t = K _ _ (v.value _ t+value vs _ t)
    rw [hval,ih,K_add_right]

private theorem value_pair (ps : List Term) (left right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (left.flatMap fun u ↦ right.filterMap (productTerm ps u)) f t =
      K (listForm D (ps.map (fun a ↦ a.value f t))) (value left f t) (value right f t) := by
  dsimp only
  induction left with
  | nil => simp [value,K]
  | cons u us ih =>
    simp only [List.flatMap_cons, value_append, value_right _ _ _ hs D h t, ih]
    exact (K_add_left _ _ _ _).symm

theorem length_of_mem_choices {α : Type*} {ps : List α} {vs : List (List α)}
    (hp : ps ∈ choices vs) : ps.length = vs.length := by
  induction vs generalizing ps with
  | nil => simpa [choices] using hp
  | cons ys vs ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨a,_,p,hp,rfl⟩ := hp
    simp [ih hp]

theorem value_applyProduct (ps : List TimePolynomial) (left right : TimePolynomial)
    (hs : ps.length ≤ 4) (D : Derivatives d) (h : (Space d)) (t : ℝ) :
    let f := Tree.realize D h
    value (applyProduct ps left right) f t =
      K (listForm D (ps.map (fun p ↦ value p f t))) (value left f t) (value right f t) := by
  let f := Tree.realize D h
  have hsum (args : List (List Term)) (hsize : ∀ a ∈ args, a.length ≤ 4) :
      value (args.flatMap fun a ↦ left.flatMap fun u ↦ right.filterMap (productTerm a u)) f t =
      K ((args.map fun a ↦ listForm D (a.map (fun m ↦ m.value f t))).sum)
        (value left f t) (value right f t) := by
    induction args with
    | nil => simp [value,K]
    | cons a args ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, value_append, K_add_coeff]
      rw [value_pair a left right (hsize a (by simp)) D h t, ih (fun b hb ↦ hsize b (by simp [hb]))]
  dsimp only
  unfold applyProduct
  rw [hsum (choices ps) (fun a ha ↦ (length_of_mem_choices ha).trans_le hs)]
  congr 1
  exact (listForm_choices D ps (fun m ↦ m.value f t)).symm

end EuclideanMidpointRigidity.Jet
end
end

section

namespace EuclideanMidpointRigidity.Jet

def positiveOrders (m : ℕ) := (List.range m).map (·+1)

def boundedChoices (m k : ℕ) := choices (List.replicate k (positiveOrders m))

private theorem filter_prepend_sum (ds : List (List ℕ)) (a n : ℕ) :
    ((ds.map (a::·)).filter (fun l ↦ decide (l.sum=n))) =
      if a ≤ n then (ds.filter (fun l ↦ decide (l.sum=n-a))).map (a::·) else [] := by
  rw [List.filter_map]
  by_cases h : a ≤ n
  · rw [if_pos h]
    congr 1
    apply List.filter_congr
    intro x _
    change decide (a+x.sum=n) = decide (x.sum=n-a)
    by_cases hx : x.sum=n-a
    · simp [hx, Nat.add_sub_of_le h]
    · simp [hx, show ¬ a+x.sum=n by omega]
  · simp only [if_neg h, Function.comp_def, List.sum_cons]
    have hx (x : List ℕ) : ¬a+x.sum=n := by omega
    simp [hx]

theorem boundedChoices_filter (m n k : ℕ) (hn : n ≤ m) :
    (boundedChoices m k).filter (fun ds ↦ decide (ds.sum=n)) = compositions n k := by
  induction k generalizing n with
  | zero =>
    by_cases h : n=0 <;> simp [boundedChoices,choices,compositions,h,eq_comm]
  | succ k ih =>
    change (((positiveOrders m).flatMap fun i ↦ (boundedChoices m k).map (i::·)).filter
      (fun ds ↦ decide (ds.sum=n))) = _
    simp only [positiveOrders, List.flatMap_map, List.filter_flatMap,
      filter_prepend_sum]
    have hr : List.range m = List.range n ++ (List.range (m-n)).map (n+·) := by
      rw [← List.range_add, Nat.add_sub_of_le hn]
    rw [hr,List.flatMap_append]
    have hexcess : ((List.range (m-n)).map (n+·)).flatMap (fun a ↦
        if a+1 ≤ n then ((boundedChoices m k).filter (fun l ↦ decide (l.sum=n-(a+1)))).map ((a+1)::·)
        else []) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      rw [if_neg (by omega)]
    rw [hexcess,List.append_nil]
    apply List.flatMap_congr
    intro i hi
    have hlt := List.mem_range.mp hi
    rw [if_pos (by omega), ih _ (by omega)]

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def amplitudeSum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (ε : ℝ) (X : ℕ → V) : V :=
  ((positiveOrders m).map (fun i ↦ ε^i • X i)).sum

def tupleValue (D : Derivatives d) (X V : ℕ → (Space d)) (s : ℕ) (ds : List ℕ) : (Space d) :=
  match ds.drop s with
  | [i,j] => K (listForm D ((ds.take s).map X)) (V i) (V j)
  | _ => 0

theorem choices_append {α : Type*} (xs ys : List (List α)) :
    choices (xs++ys) = (choices xs).flatMap (fun a ↦ (choices ys).map (a++·)) := by
  induction xs with
  | nil => simp [choices]
  | cons ss xs ih =>
    simp [choices,ih,List.flatMap_assoc,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def]

private theorem boundedChoices_two_right (m s : ℕ) :
    boundedChoices m (s+2) = (boundedChoices m s).flatMap (fun pos ↦
      (positiveOrders m).flatMap fun i ↦ (positiveOrders m).map fun j ↦ pos ++ [i,j]) := by
  unfold boundedChoices
  rw [List.replicate_add, choices_append]
  simp [choices,List.replicate_succ,List.map_flatMap,← List.map_eq_flatMap,Function.comp_def]

private theorem tupleValue_append (D : Derivatives d) (X V : ℕ → (Space d))
    (s : ℕ) (p : List ℕ) (hl : p.length=s) (i j : ℕ) :
    tupleValue D X V s (p++[i,j]) = K (listForm D (p.map X)) (V i) (V j) := by
  subst s
  simp [tupleValue]

private theorem K_sum_right {α : Type*} (c : (Cubic d)) (x : (Space d)) (vs : List α) (Y : α → (Space d)) :
    K c x (vs.map Y).sum = (vs.map (fun v ↦ K c x (Y v))).sum := by
  induction vs with
  | nil => simp [K]
  | cons v vs ih => simp [ih]

private theorem K_sum_left {α : Type*} (c : (Cubic d)) (x : (Space d)) (vs : List α) (Y : α → (Space d)) :
    K c (vs.map Y).sum x = (vs.map (fun v ↦ K c (Y v) x)).sum := by
  induction vs with
  | nil => simp [K]
  | cons v vs ih => simp [ih]

theorem K_sum_coeff {α : Type*} (u v : (Space d)) (as : List α) (C : α → (Cubic d)) :
    K (as.map C).sum u v = (as.map (fun a ↦ K (C a) u v)).sum := by
  induction as with
  | nil => simp [K]
  | cons a as ih => simp [ih]

theorem box_product (D : Derivatives d) (X V : ℕ → (Space d)) (m s : ℕ) :
    K (listForm D (List.replicate s ((positiveOrders m).map X).sum))
      ((positiveOrders m).map V).sum ((positiveOrders m).map V).sum =
      ((boundedChoices m (s+2)).map (tupleValue D X V s)).sum := by
  have hs := listForm_choices D (List.replicate s (positiveOrders m)) X
  simp only [List.map_replicate] at hs
  rw [hs,K_sum_coeff,boundedChoices_two_right]
  simp only [List.map_flatMap,sum_flatMap_eq,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [K_sum_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [K_sum_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact (tupleValue_append D X V s p
    (by simpa [boundedChoices] using length_of_mem_choices hp) i j).symm

private theorem prod_powers (p : List ℕ) (ε : ℝ) : (p.map fun i ↦ ε^i).prod = ε^p.sum := by
  induction p with
  | nil => simp
  | cons i p ih => simp [ih,pow_add]

theorem tupleValue_scaled (D : Derivatives d) (X V : ℕ → (Space d)) (s : ℕ) (ds : List ℕ) (ε : ℝ) :
    tupleValue D (fun n ↦ ε^n • X n) (fun n ↦ ε^n • V n) s ds =
      ε^ds.sum • tupleValue D X V s ds := by
  unfold tupleValue
  generalize he : ds.drop s = tail
  rcases tail with _ | ⟨i,tail⟩
  · simp
  rcases tail with _ | ⟨j,tail⟩
  · simp
  rcases tail with _ | ⟨k,tail⟩
  · have hadd : ds.sum = (ds.take s).sum+i+j := by
      have hh := congrArg List.sum (List.take_append_drop s ds)
      simp [he] at hh
      omega
    simp only [listForm_product_scalars,prod_powers,K_smul_coeff,K_smul_left,K_smul_right,
      smul_smul,hadd,pow_add,mul_assoc,mul_left_comm,mul_comm]
  · simp

theorem amplitude_box_product (D : Derivatives d) (X V : ℕ → (Space d)) (m s : ℕ) (ε : ℝ) :
    K (listForm D (List.replicate s (amplitudeSum m ε X)))
      (amplitudeSum m ε V) (amplitudeSum m ε V) =
      ((boundedChoices m (s+2)).map (fun ds ↦ ε^ds.sum • tupleValue D X V s ds)).sum := by
  unfold amplitudeSum
  rw [box_product D (fun i ↦ ε^i • X i) (fun i ↦ ε^i • V i) m s]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ds _
  exact tupleValue_scaled D X V s ds ε

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem compact_power_sum_bound {α : Type*} (terms : List α) (deg : α → ℕ)
    (f : α → ℝ → V) {S : Set ℝ} (hs : IsCompact S) (k : ℕ)
    (hk : ∀ a ∈ terms, k ≤ deg a) (hf : ∀ a ∈ terms, ContinuousOn (f a) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε t : ℝ), |ε| ≤ 1 → t ∈ S →
      ‖(terms.map (fun a ↦ ε^(deg a) • f a t)).sum‖ ≤ M*|ε|^k := by
  induction terms with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a terms ih =>
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hf a (by simp))
    obtain ⟨M,hM,hrest⟩ := ih (fun i hi ↦ hk i (by simp [hi])) (fun i hi ↦ hf i (by simp [hi]))
    refine ⟨max B 0+M,by positivity,?_⟩
    intro ε t hε ht
    have hpow := pow_le_pow_of_le_one (abs_nonneg ε) hε (hk a (by simp))
    have hterm : ‖ε^(deg a) • f a t‖ ≤ |ε|^k * max B 0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul hpow ((hB t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ |ε|^k * max B 0 + M*|ε|^k := add_le_add hterm (hrest ε t hε ht)
      _ = _ := by ring

def horner : List V → ℝ → V
  | [], _ => 0
  | a :: p, t => a+t • horner p t

theorem continuous_horner (p : List V) : Continuous (horner p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.smul ih)

theorem horner_coefficients_zero (p : List V) {δ M : ℝ} (hδ : 0 < δ)
    (hb : ∀ t : ℝ, 0< t → t<δ → ‖horner p t‖ ≤ M*t^p.length) :
    ∀ a ∈ p, a=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0< t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t<δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    have hnorm : Tendsto (fun x : ℝ ↦ ‖horner (a::p) x‖) (𝓝[>] 0) (𝓝 ‖horner (a::p) 0‖) :=
      (continuous_horner (a::p)).norm.continuousAt.continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ M*t^(a::p).length) (𝓝[>] 0) (𝓝 (M*(0:ℝ)^(a::p).length)) :=
      (continuous_const.mul (continuous_id.pow _)).continuousAt.continuousWithinAt
    have hle := le_of_tendsto_of_tendsto hnorm hlim
      ((hpos.and hsmall).mono fun t ht ↦ hb t ht.1 ht.2)
    have ha : a=0 := by simpa [horner] using hle
    have htail (t : ℝ) (ht : 0< t) (htδ : t<δ) : ‖horner p t‖ ≤ M*t^p.length := by
      have h := hb t ht htδ
      simp only [horner, ha, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        List.length_cons, pow_succ] at h
      apply le_of_mul_le_mul_right (a := t) _ ht
      linarith only [h]
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hm
    · exact ha
    · exact ih htail b hm

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set
variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def degreeCoefficient (terms : List α) (degree : α → ℕ) (f : α → V) (k : ℕ) : V :=
  ((terms.filter (fun a ↦ decide (degree a=k))).map f).sum

private theorem degreeCoefficient_cons (a : α) (terms : List α) (degree : α → ℕ)
    (f : α → V) (k : ℕ) :
    degreeCoefficient (a::terms) degree f k =
      (if degree a=k then f a else 0) + degreeCoefficient terms degree f k := by
  by_cases h : degree a=k <;> simp [degreeCoefficient,h]

theorem collect_amplitude_degrees (terms : List α) (degree : α → ℕ) (f : α → V)
    (cut : ℕ) (ε : ℝ) :
    (terms.map (fun a ↦ ε^(degree a) • f a)).sum =
      (∑ k ∈ Finset.range (cut+1), ε^k • degreeCoefficient terms degree f k) +
      (((terms.filter (fun a ↦ decide (cut< degree a))).map fun a ↦ ε^(degree a) • f a).sum) := by
  induction terms with
  | nil => simp [degreeCoefficient]
  | cons a terms ih =>
    have hsingle : (∑ k ∈ Finset.range (cut+1), ε^k • (if degree a=k then f a else 0)) =
        if degree a≤ cut then ε^(degree a) • f a else 0 := by
      simp [smul_ite,Nat.lt_succ_iff]
    simp only [List.map_cons,List.sum_cons,degreeCoefficient_cons,smul_add,Finset.sum_add_distrib,
      hsingle,ih]
    by_cases h : cut< degree a
    · simp [h,(not_le.mpr h)]
      abel
    · simp [h,le_of_not_gt h,add_assoc]

theorem uniform_remainder_after_collection (terms : List α) (degree : α → ℕ)
    (f : α → ℝ → V) {S : Set ℝ} (hS : IsCompact S) (cut : ℕ)
    (hf : ∀ a ∈ terms, ContinuousOn (f a) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε t : ℝ), |ε|≤1 → t ∈ S →
      ‖(terms.map (fun a ↦ ε^(degree a) • f a t)).sum -
        (∑ k ∈ Finset.range (cut+1), ε^k • degreeCoefficient terms degree (fun a ↦ f a t) k)‖
        ≤ M*|ε|^(cut+1) := by
  let high := terms.filter (fun a ↦ decide (cut< degree a))
  have hi {a : α} (ha : a ∈ high) : a ∈ terms ∧ cut< degree a := by
    simpa [high] using ha
  obtain ⟨M,hM,hb⟩ := compact_power_sum_bound high degree f hS (cut+1)
    (fun _ h ↦ (hi h).2) (fun _ h ↦ hf _ (hi h).1)
  refine ⟨M,hM,?_⟩
  intro ε t hε ht
  rw [collect_amplitude_degrees terms degree (fun a ↦ f a t) cut ε,add_sub_cancel_left]
  exact hb ε t hε ht

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def forceIndexEnumeration (m arity : ℕ) :
    {xs : List (ℕ × List ℕ) // xs =
      (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·)} := 
  Classical.choice ⟨⟨_,rfl⟩⟩

def forceIndices (m arity : ℕ) : List (ℕ × List ℕ) := (forceIndexEnumeration m arity).1

theorem forceIndices_eq (m arity : ℕ) : forceIndices m arity =
    (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·) :=
  (forceIndexEnumeration m arity).2

def forceDegree (a : ℕ × List ℕ) := a.2.sum

def forceValue (σ : ℚ) (D : Derivatives d) (X V : ℕ → (Space d)) (a : ℕ × List ℕ) : (Space d) :=
  (-(σ:ℝ)/(a.1.factorial:ℝ)) • tupleValue D X V a.1 a.2

theorem full_force_expansion (σ : ℚ) (D : Derivatives d) (X V : ℕ → (Space d))
    (m arity : ℕ) (ε : ℝ) :
    (-(σ:ℝ)) • K (taylorModel D arity (amplitudeSum m ε X)) (amplitudeSum m ε V)
      (amplitudeSum m ε V) =
      ((forceIndices m arity).map fun a ↦ ε^(forceDegree a) • forceValue σ D X V a).sum := by
  simp only [taylorModel, K_sum_coeff, K_smul_coeff, amplitude_box_product, List.smul_sum,
    List.map_map, Function.comp_def, forceIndices_eq, List.map_flatMap, sum_flatMap_eq,
    forceDegree, forceValue, smul_smul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem compositions_eq_nil_of_lt (n k : ℕ) (hk : n< k) : compositions n k = [] := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [ih (n-(i+1)) (by omega)]

theorem degreeCoefficient_force {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ × List ℕ → V) (n : ℕ) (hn : n≤6) :
    degreeCoefficient (forceIndices 6 4) forceDegree f n =
      ((List.range (n-1)).map (fun s ↦ ((compositions n (s+2)).map (fun ds ↦ f (s,ds))).sum)).sum := by
  simp only [degreeCoefficient, forceIndices_eq, forceDegree, List.filter_flatMap, List.filter_map,
    List.map_flatMap, sum_flatMap_eq, List.map_map, Function.comp_def]
  change ((List.range (4+1)).map fun s ↦
    (((boundedChoices 6 (s+2)).filter (fun ds ↦ decide (ds.sum=n))).map
      (fun ds ↦ f (s,ds))).sum).sum = _
  have hfilter (s : ℕ) := boundedChoices_filter 6 n (s+2) hn
  simp only [hfilter]
  have hr : List.range 5 = List.range (n-1) ++ (List.range (5-(n-1))).map ((n-1)+·) := by
    rw [← List.range_add, Nat.add_sub_of_le (by omega : n-1≤5)]
  rw [show 4+1=5 by decide, hr,List.map_append,List.sum_append]
  suffices (((List.range (5-(n-1))).map ((n-1)+·)).map
      (fun s ↦ ((compositions n (s+2)).map (fun ds ↦ f (s,ds))).sum)).sum=0 by rw [this,add_zero]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  simp [compositions_eq_nil_of_lt n (n-1+i+2) (by omega)]

end EuclideanMidpointRigidity.Jet
end
end

section

namespace EuclideanMidpointRigidity.Jet.DirichletTables
open EuclideanMidpointRigidity.Jet.Tree (direction)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def withSign (negative : Bool) (q : ℚ) : ℚ := if negative then -q else q

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree1 : Tree := .k direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree2 : Tree := .j direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree3 : Tree := .k direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree4 : Tree := .hess direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree5 : Tree := .j tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree6 : Tree := .j direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree7 : Tree := .k direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree8 : Tree := .k direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree9 : Tree := .k tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree10 : Tree := .third direction direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree11 : Tree := .hess direction tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree12 : Tree := .hess direction direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree13 : Tree := .j tree2 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree14 : Tree := .j tree3 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree15 : Tree := .j tree1 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree16 : Tree := .j direction direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree17 : Tree := .j direction direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree18 : Tree := .j direction tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree19 : Tree := .k direction tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree20 : Tree := .k direction tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree21 : Tree := .k direction tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree22 : Tree := .k direction tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree23 : Tree := .k direction tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree24 : Tree := .k direction tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree25 : Tree := .k tree1 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree26 : Tree := .k tree1 tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree27 : Tree := .fourth direction direction direction direction direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree28 : Tree := .third direction direction tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree29 : Tree := .third direction direction direction direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree30 : Tree := .hess direction tree2 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree31 : Tree := .hess direction tree3 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree32 : Tree := .hess tree1 tree1 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree33 : Tree := .hess direction tree1 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree34 : Tree := .hess direction direction direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree35 : Tree := .hess direction direction direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree36 : Tree := .hess direction direction tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree37 : Tree := .j tree4 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree38 : Tree := .j tree5 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree39 : Tree := .j tree6 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree40 : Tree := .j tree7 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree41 : Tree := .j tree8 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree42 : Tree := .j tree9 direction direction
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree43 : Tree := .j tree2 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree44 : Tree := .j tree3 direction tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree45 : Tree := .j tree1 direction tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree46 : Tree := .j tree1 direction tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree47 : Tree := .j tree1 tree1 tree1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree48 : Tree := .j direction direction tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree49 : Tree := .j direction direction tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree50 : Tree := .j direction direction tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree51 : Tree := .j direction direction tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree52 : Tree := .j direction direction tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree53 : Tree := .j direction direction tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree54 : Tree := .j direction tree1 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree55 : Tree := .j direction tree1 tree3
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree56 : Tree := .k direction tree10
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree57 : Tree := .k direction tree11
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree58 : Tree := .k direction tree12
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree59 : Tree := .k direction tree13
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree60 : Tree := .k direction tree14
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree61 : Tree := .k direction tree15
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree62 : Tree := .k direction tree16
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree63 : Tree := .k direction tree17
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree64 : Tree := .k direction tree18
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree65 : Tree := .k direction tree19
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree66 : Tree := .k direction tree20
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree67 : Tree := .k direction tree21
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree68 : Tree := .k direction tree22
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree69 : Tree := .k direction tree23
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree70 : Tree := .k direction tree24
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree71 : Tree := .k direction tree25
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree72 : Tree := .k direction tree26
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree73 : Tree := .k tree1 tree4
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree74 : Tree := .k tree1 tree5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree75 : Tree := .k tree1 tree6
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree76 : Tree := .k tree1 tree7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree77 : Tree := .k tree1 tree8
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree78 : Tree := .k tree1 tree9
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree79 : Tree := .k tree2 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree80 : Tree := .k tree3 tree2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def tree81 : Tree := .k tree3 tree3

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force2 (negative : Bool) : TimePolynomial :=
  [⟨tree1, 0, withSign negative (-1)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path2 (negative : Bool) : TimePolynomial := dirichlet (force2 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force3 (negative : Bool) : TimePolynomial :=
  [⟨tree2, 1, withSign negative (-1)⟩, ⟨tree3, 1, 2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path3 (negative : Bool) : TimePolynomial := dirichlet (force3 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force4 (negative : Bool) : TimePolynomial :=
  [⟨tree4, 2, withSign negative (-1/2)⟩, ⟨tree5, 2, 1/2⟩, ⟨tree5, 0, -1/2⟩,
    ⟨tree6, 2, 2⟩, ⟨tree7, 2, 1⟩, ⟨tree7, 0, -1/3⟩,
    ⟨tree8, 2, withSign negative (-2)⟩, ⟨tree8, 0, withSign negative (2/3)⟩, ⟨tree9, 2, withSign negative (-1)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path4 (negative : Bool) : TimePolynomial := dirichlet (force4 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force5 (negative : Bool) : TimePolynomial :=
  [⟨tree10, 3, withSign negative (-1/6)⟩, ⟨tree11, 3, 1/2⟩, ⟨tree11, 1, -1/2⟩,
    ⟨tree12, 3, 1⟩, ⟨tree13, 3, 1/6⟩, ⟨tree13, 1, -1/6⟩,
    ⟨tree14, 3, withSign negative (-1/3)⟩, ⟨tree14, 1, withSign negative (1/3)⟩, ⟨tree15, 3, withSign negative (-1)⟩,
    ⟨tree15, 1, withSign negative (1)⟩, ⟨tree16, 3, 1⟩, ⟨tree16, 1, -1/3⟩,
    ⟨tree17, 3, withSign negative (-2)⟩, ⟨tree17, 1, withSign negative (2/3)⟩, ⟨tree18, 3, withSign negative (-1)⟩,
    ⟨tree19, 3, 1/3⟩, ⟨tree20, 3, withSign negative (-1/3)⟩, ⟨tree20, 1, withSign negative (1)⟩,
    ⟨tree21, 3, withSign negative (-4/3)⟩, ⟨tree22, 3, withSign negative (-2/3)⟩, ⟨tree22, 1, withSign negative (2/3)⟩,
    ⟨tree23, 3, 4/3⟩, ⟨tree23, 1, -4/3⟩, ⟨tree24, 3, 2/3⟩,
    ⟨tree25, 3, withSign negative (-1)⟩, ⟨tree25, 1, withSign negative (1/3)⟩, ⟨tree26, 3, 2⟩,
    ⟨tree26, 1, -2/3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path5 (negative : Bool) : TimePolynomial := dirichlet (force5 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def force6 (negative : Bool) : TimePolynomial :=
  [⟨tree27, 4, withSign negative (-1/24)⟩, ⟨tree28, 4, 1/4⟩, ⟨tree28, 2, -1/4⟩,
    ⟨tree29, 4, 1/3⟩, ⟨tree30, 4, 1/6⟩, ⟨tree30, 2, -1/6⟩,
    ⟨tree31, 4, withSign negative (-1/3)⟩, ⟨tree31, 2, withSign negative (1/3)⟩, ⟨tree32, 4, withSign negative (-1/8)⟩,
    ⟨tree32, 2, withSign negative (1/4)⟩, ⟨tree32, 0, withSign negative (-1/8)⟩, ⟨tree33, 4, withSign negative (-1)⟩,
    ⟨tree33, 2, withSign negative (1)⟩, ⟨tree34, 4, 1/2⟩, ⟨tree34, 2, -1/6⟩,
    ⟨tree35, 4, withSign negative (-1)⟩, ⟨tree35, 2, withSign negative (1/3)⟩, ⟨tree36, 4, withSign negative (-1/2)⟩,
    ⟨tree37, 4, 1/24⟩, ⟨tree37, 0, -1/24⟩, ⟨tree38, 4, withSign negative (-1/24)⟩,
    ⟨tree38, 2, withSign negative (1/4)⟩, ⟨tree38, 0, withSign negative (-5/24)⟩, ⟨tree39, 4, withSign negative (-1/6)⟩,
    ⟨tree39, 0, withSign negative (1/6)⟩, ⟨tree40, 4, withSign negative (-1/12)⟩, ⟨tree40, 2, withSign negative (1/6)⟩,
    ⟨tree40, 0, withSign negative (-1/12)⟩, ⟨tree41, 4, 1/6⟩, ⟨tree41, 2, -1/3⟩,
    ⟨tree41, 0, 1/6⟩, ⟨tree42, 4, 1/12⟩, ⟨tree42, 0, -1/12⟩,
    ⟨tree43, 4, withSign negative (-1/3)⟩, ⟨tree43, 2, withSign negative (1/3)⟩, ⟨tree44, 4, 2/3⟩,
    ⟨tree44, 2, -2/3⟩, ⟨tree45, 4, withSign negative (-1/2)⟩, ⟨tree45, 2, withSign negative (2/3)⟩,
    ⟨tree46, 4, 1⟩, ⟨tree46, 2, -4/3⟩, ⟨tree45, 0, withSign negative (-1/6)⟩,
    ⟨tree46, 0, 1/3⟩, ⟨tree47, 4, 1/2⟩, ⟨tree47, 2, -1/2⟩,
    ⟨tree48, 4, 1/3⟩, ⟨tree49, 4, withSign negative (-1/3)⟩, ⟨tree49, 2, withSign negative (1)⟩,
    ⟨tree50, 4, withSign negative (-4/3)⟩, ⟨tree51, 4, withSign negative (-2/3)⟩, ⟨tree51, 2, withSign negative (2/3)⟩,
    ⟨tree52, 4, 4/3⟩, ⟨tree52, 2, -4/3⟩, ⟨tree53, 4, 2/3⟩,
    ⟨tree54, 4, withSign negative (-1)⟩, ⟨tree54, 2, withSign negative (1/3)⟩, ⟨tree55, 4, 2⟩,
    ⟨tree55, 2, -2/3⟩, ⟨tree56, 4, 1/12⟩, ⟨tree56, 0, -1/60⟩,
    ⟨tree57, 4, withSign negative (-1/4)⟩, ⟨tree57, 2, withSign negative (1/2)⟩, ⟨tree57, 0, withSign negative (-7/60)⟩,
    ⟨tree58, 4, withSign negative (-1/2)⟩, ⟨tree58, 0, withSign negative (1/10)⟩, ⟨tree59, 4, withSign negative (-1/12)⟩,
    ⟨tree59, 2, withSign negative (1/6)⟩, ⟨tree59, 0, withSign negative (-7/180)⟩, ⟨tree60, 4, 1/6⟩,
    ⟨tree60, 2, -1/3⟩, ⟨tree60, 0, 7/90⟩, ⟨tree61, 4, 1/2⟩,
    ⟨tree61, 2, -1⟩, ⟨tree61, 0, 7/30⟩, ⟨tree62, 4, withSign negative (-1/2)⟩,
    ⟨tree62, 2, withSign negative (1/3)⟩, ⟨tree62, 0, withSign negative (-1/90)⟩, ⟨tree63, 4, 1⟩,
    ⟨tree63, 2, -2/3⟩, ⟨tree63, 0, 1/45⟩, ⟨tree64, 4, 1/2⟩,
    ⟨tree64, 0, -1/10⟩, ⟨tree65, 4, withSign negative (-1/6)⟩, ⟨tree65, 0, withSign negative (1/30)⟩,
    ⟨tree66, 4, 1/6⟩, ⟨tree66, 2, -1⟩, ⟨tree66, 0, 3/10⟩,
    ⟨tree67, 4, 2/3⟩, ⟨tree67, 0, -2/15⟩, ⟨tree68, 4, 1/3⟩,
    ⟨tree68, 2, -2/3⟩, ⟨tree68, 0, 7/45⟩, ⟨tree69, 4, withSign negative (-2/3)⟩,
    ⟨tree69, 2, withSign negative (4/3)⟩, ⟨tree69, 0, withSign negative (-14/45)⟩, ⟨tree70, 4, withSign negative (-1/3)⟩,
    ⟨tree70, 0, withSign negative (1/15)⟩, ⟨tree71, 4, 1/2⟩, ⟨tree71, 2, -1/3⟩,
    ⟨tree71, 0, 1/90⟩, ⟨tree72, 4, withSign negative (-1)⟩, ⟨tree72, 2, withSign negative (2/3)⟩,
    ⟨tree72, 0, withSign negative (-1/45)⟩, ⟨tree73, 4, withSign negative (-1/3)⟩, ⟨tree74, 4, 1/3⟩,
    ⟨tree74, 2, -1⟩, ⟨tree75, 4, 4/3⟩, ⟨tree76, 4, 2/3⟩,
    ⟨tree76, 2, -2/3⟩, ⟨tree77, 4, withSign negative (-4/3)⟩, ⟨tree77, 2, withSign negative (4/3)⟩,
    ⟨tree78, 4, withSign negative (-2/3)⟩, ⟨tree79, 4, withSign negative (-1/4)⟩, ⟨tree79, 2, withSign negative (1/6)⟩,
    ⟨tree80, 4, 1⟩, ⟨tree80, 2, -2/3⟩, ⟨tree79, 0, withSign negative (-1/36)⟩,
    ⟨tree80, 0, 1/9⟩, ⟨tree81, 4, withSign negative (-1)⟩, ⟨tree81, 2, withSign negative (2/3)⟩,
    ⟨tree81, 0, withSign negative (-1/9)⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def path6 (negative : Bool) : TimePolynomial := dirichlet (force6 negative)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def paths (negative : Bool) : List TimePolynomial :=
  [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force2_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2 = force2 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate2 (negative : Bool) : dirichlet (force2 negative) = path2 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step2 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩]] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩]] 2)] =
      [[], [⟨direction, 1, 1⟩], path2 negative] := by
  rw [force2_prefix, integrate2]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force3_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3 = force3 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate3 (negative : Bool) : dirichlet (force3 negative) = path3 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step3 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative] 3)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] := by
  rw [force3_prefix, integrate3]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force4_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4 = force4 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate4 (negative : Bool) : dirichlet (force4 negative) = path4 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step4 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative] 4)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] := by
  rw [force4_prefix, integrate4]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force5_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5 = force5 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate5 (negative : Bool) : dirichlet (force5 negative) = path5 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step5 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative] 5)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] := by
  rw [force5_prefix, integrate5]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force6_prefix (negative : Bool) :
    forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6 = force6 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem integrate6 (negative : Bool) : dirichlet (force6 negative) = path6 negative := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem step6 (negative : Bool) :
    [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] ++ [dirichlet (forcing (withSign negative 1) [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative] 6)] =
      [[], [⟨direction, 1, 1⟩], path2 negative, path3 negative, path4 negative, path5 negative, path6 negative] := by
  rw [force6_prefix, integrate6]
  simp only [List.cons_append, List.nil_append]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem paths_checked (negative : Bool) : signedPaths (withSign negative 1) = paths negative := by
  unfold signedPaths paths
  rw [List.foldl_cons, step2, List.foldl_cons, step3, List.foldl_cons, step4, List.foldl_cons, step5, List.foldl_cons, step6]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem lookup_after_prefix {α : Type} (beforeList suffix : List α) (value fallback : α) :
    ((beforeList ++ value :: suffix)[beforeList.length]?).getD fallback = value := by
  induction beforeList with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.cons_append, List.length_cons, List.getElem?_cons_succ] using ih

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private def boundaryTest (negative : Bool) (n : ℕ) : Bool :=
  let p := (paths negative)[n]?.getD []
  same (differentiate (differentiate p)) (forcing (withSign negative 1) (paths negative) n) &&
    same (atTime p (-1)) [] && same (atTime p 1) []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force2_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 2 = force2 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary2 (negative : Bool) : boundaryTest negative 2 = true := by
  have hindex : ((paths negative)[2]?).getD [] = path2 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩]]
      [path3 negative, path4 negative, path5 negative, path6 negative] (path2 negative) []
  simp only [boundaryTest, hindex]
  rw [force2_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force3_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 3 = force3 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary3 (negative : Bool) : boundaryTest negative 3 = true := by
  have hindex : ((paths negative)[3]?).getD [] = path3 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative]
      [path4 negative, path5 negative, path6 negative] (path3 negative) []
  simp only [boundaryTest, hindex]
  rw [force3_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force4_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 4 = force4 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary4 (negative : Bool) : boundaryTest negative 4 = true := by
  have hindex : ((paths negative)[4]?).getD [] = path4 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative]
      [path5 negative, path6 negative] (path4 negative) []
  simp only [boundaryTest, hindex]
  rw [force4_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force5_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 5 = force5 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary5 (negative : Bool) : boundaryTest negative 5 = true := by
  have hindex : ((paths negative)[5]?).getD [] = path5 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative]
      [path6 negative] (path5 negative) []
  simp only [boundaryTest, hindex]
  rw [force5_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem force6_full (negative : Bool) :
    forcing (withSign negative 1) (paths negative) 6 = force6 negative := by
  cases negative <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundary6 (negative : Bool) : boundaryTest negative 6 = true := by
  have hindex : ((paths negative)[6]?).getD [] = path6 negative := by
    exact lookup_after_prefix [[], [⟨Tree.direction,1,1⟩], path2 negative, path3 negative, path4 negative, path5 negative]
      [] (path6 negative) []
  simp only [boundaryTest, hindex]
  rw [force6_full]
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals cases negative <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem boundaries (negative : Bool) : boundaryEquations (withSign negative 1) = true := by
  unfold boundaryEquations
  rw [paths_checked]
  change [2, 3, 4, 5, 6].all (boundaryTest negative) = true
  simp only [List.all_cons, List.all_nil, boundary2, boundary3, boundary4, boundary5, boundary6, Bool.and_self]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem positiveBoundary : boundaryEquations 1 = true := boundaries false
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem negativeBoundary : boundaryEquations (-1) = true := boundaries true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixthCoefficient : same (midpointCoefficient 6) (affineSixth ++ higherSixth) = true := by
  have hp : signedPaths 1 = paths false := paths_checked false
  have hm : signedPaths (-1) = paths true := paths_checked true
  rw [midpointCoefficient, hp, hm]
  decide +kernel

end EuclideanMidpointRigidity.Jet.DirichletTables
end

section

namespace EuclideanMidpointRigidity.Jet

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem positive_boundary_equations : boundaryEquations 1 = true :=
  DirichletTables.positiveBoundary

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem negative_boundary_equations : boundaryEquations (-1) = true :=
  DirichletTables.negativeBoundary

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixth_recursion : same (midpointCoefficient 6) (affineSixth ++ higherSixth) = true :=
  DirichletTables.sixthCoefficient

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem sixth_value {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Tree → V) :
    value (midpointCoefficient 6) f 0 = value affineSixth f 0 + value higherSixth f 0 := by
  rw [same_sound sixth_recursion]
  simp [value]

end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def pathTerm (σ : ℚ) (n : ℕ) : TimePolynomial := (signedPaths σ)[n]?.getD []

theorem dirichlet_equations {σ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    {n : ℕ} (hn : n ∈ [2,3,4,5,6]) (f : Tree → V) :
    let p := pathTerm σ n
    value p f (-1) = 0 ∧ value p f 1 = 0 ∧
    ∀ t : ℝ, HasDerivAt (value p f) (value (differentiate p) f t) t ∧
      HasDerivAt (value (differentiate p) f) (value (forcing σ (signedPaths σ) n) f t) t := by
  have hb : boundaryEquations σ = true := hσ.elim
    (fun h ↦ h ▸ positive_boundary_equations) (fun h ↦ h ▸ negative_boundary_equations)
  unfold boundaryEquations at hb
  have hall := List.all_eq_true.mp hb n hn
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨hode,hl⟩,hr⟩ := hall
  have hl' := same_sound hl f 0
  have hr' := same_sound hr f 0
  simp only [value_atTime, Rat.cast_neg, Rat.cast_one] at hl' hr'
  refine ⟨hl',hr',fun t ↦ ⟨hasDerivAt_value _ _ _,?_⟩⟩
  rw [← same_sound hode f t]
  exact hasDerivAt_value _ _ _

theorem summed_sixth_midpoint (f : Tree → V) :
    value (pathTerm 1 6) f 0 + value (pathTerm (-1) 6) f 0 =
      value affineSixth f 0 + value higherSixth f 0 := by
  have h := sixth_value f
  simpa only [midpointCoefficient, pathTerm, value_collect, value_append, value_atTime,
    Rat.cast_zero] using h

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def positionCoefficient (paths : List TimePolynomial) (f : Tree → (Space d)) (t : ℝ) (j : ℕ) : (Space d) :=
  value (paths[j]?.getD []) f t

def velocityCoefficient (paths : List TimePolynomial) (f : Tree → (Space d)) (t : ℝ) (j : ℕ) : (Space d) :=
  value (differentiate (paths[j]?.getD [])) f t

def displacement (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (positionCoefficient (signedPaths σ) f t)

def velocity (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (velocityCoefficient (signedPaths σ) f t)

def acceleration (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (fun j ↦ value (forcing σ (signedPaths σ) j) f t)

theorem pathTerm_one (σ : ℚ) : pathTerm σ 1 = [⟨.direction,1,1⟩] := rfl

theorem position_one (σ : ℚ) (f : Tree → (Space d)) (t : ℝ) :
    positionCoefficient (signedPaths σ) f t 1 = t • f .direction := by
  change value (pathTerm σ 1) f t = _
  rw [pathTerm_one]
  simp [value,Term.value]

theorem velocity_one (σ : ℚ) (f : Tree → (Space d)) (t : ℝ) :
    velocityCoefficient (signedPaths σ) f t 1 = f .direction := by
  change value (differentiate (pathTerm σ 1)) f t = _
  rw [pathTerm_one]
  simp [differentiate,value,Term.value]

private theorem hasDerivAt_weightedSum (ns : List ℕ) (ε t : ℝ) (X Y : ℕ → ℝ → (Space d))
    (h : ∀ i ∈ ns, HasDerivAt (X i) (Y i t) t) :
    HasDerivAt (fun s ↦ (ns.map fun i ↦ ε^i • X i s).sum)
      ((ns.map fun i ↦ ε^i • Y i t).sum) t := by
  induction ns with
  | nil => exact hasDerivAt_const _ _
  | cons i ns ih =>
    exact ((h i (by simp)).const_smul (ε^i)).fun_add (ih (fun j hj ↦ h j (by simp [hj])))

theorem hasDerivAt_displacement (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) :
    HasDerivAt (displacement σ f ε) (velocity σ f ε t) t := by
  exact hasDerivAt_weightedSum (positiveOrders 6) ε t
    (fun i s ↦ positionCoefficient (signedPaths σ) f s i)
    (fun i s ↦ velocityCoefficient (signedPaths σ) f s i) (fun _ _ ↦ hasDerivAt_value _ f t)

theorem hasDerivAt_velocity {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (f : Tree → (Space d)) (ε t : ℝ) :
    HasDerivAt (velocity σ f ε) (acceleration σ f ε t) t := by
  refine hasDerivAt_weightedSum (positiveOrders 6) ε t
    (fun i s ↦ velocityCoefficient (signedPaths σ) f s i)
    (fun i s ↦ value (forcing σ (signedPaths σ) i) f s) ?_
  intro i hi
  change i ∈ ([1,2,3,4,5,6] : List ℕ) at hi
  rcases List.mem_cons.mp hi with rfl | hmem
  · change HasDerivAt (fun s ↦ velocityCoefficient (signedPaths σ) f s 1) (0:(Space d)) t
    simp only [velocity_one]
    exact hasDerivAt_const t (f .direction)
  · exact ((dirichlet_equations hσ hmem f).2.2 t).2

theorem displacement_endpoints {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (f : Tree → (Space d)) (ε : ℝ) :
    displacement σ f ε (-1) = -(ε • f .direction) ∧ displacement σ f ε 1 = ε • f .direction := by
  have hend (t : ℝ) (ht : ∀ i ∈ ([2,3,4,5,6] : List ℕ), positionCoefficient (signedPaths σ) f t i=0) :
      displacement σ f ε t = ε • (t • f .direction) := by
    simp only [displacement, amplitudeSum, show positiveOrders 6=[1,2,3,4,5,6] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, position_one, ht 2 (by decide),
      ht 3 (by decide), ht 4 (by decide), ht 5 (by decide), ht 6 (by decide), smul_zero,
      add_zero,pow_one]
  exact ⟨by simpa using hend (-1) (fun _ hi ↦ (dirichlet_equations hσ hi f).1),
    by simpa using hend 1 (fun _ hi ↦ (dirichlet_equations hσ hi f).2.1)⟩

theorem trajectory_size (σ : ℚ) (f : Tree → (Space d)) :
    ∃ B : ℝ, 1≤ B ∧ ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖displacement σ f ε t‖ ≤ B*|ε| ∧ ‖velocity σ f ε t‖ ≤ B*|ε| := by
  have hp (i : ℕ) (hi : i ∈ positiveOrders 6) : 1 ≤ i := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    omega
  have bound (P : ℕ → TimePolynomial) := compact_power_sum_bound (positiveOrders 6) id
    (fun i ↦ value (P i) f) (isCompact_Icc (a := (-1:ℝ)) (b := 1)) 1 hp
    (fun i _ ↦ (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_value (P i) f t).continuousAt).continuousOn)
  obtain ⟨B₁,h₁,hX⟩ := bound (pathTerm σ)
  obtain ⟨B₂,h₂,hV⟩ := bound (fun i ↦ differentiate (pathTerm σ i))
  refine ⟨max 1 (max B₁ B₂), le_max_left _ _,?_⟩
  intro ε t hε ht
  have hx := hX ε t hε ht
  have hv := hV ε t hε ht
  simp only [pow_one,id_eq,pathTerm] at hx hv
  dsimp only [displacement,velocity,amplitudeSum,positionCoefficient,velocityCoefficient]
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right
    ((le_max_left B₁ B₂).trans (le_max_right 1 _)) (abs_nonneg ε)),
    hv.trans (mul_le_mul_of_nonneg_right
    ((le_max_right B₁ B₂).trans (le_max_right 1 _)) (abs_nonneg ε))⟩

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def forceTerm (σ : ℚ) (paths : List TimePolynomial) (s : ℕ) (ds : List ℕ) : TimePolynomial :=
  let ps := (ds.take s).map fun j ↦ paths[j]?.getD []
  match ds.drop s with
  | [i,j] => scale (-σ/(s.factorial:ℚ))
      (applyProduct ps (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
  | _ => []

theorem forceTerm_value (σ : ℚ) (paths : List TimePolynomial) (s : ℕ) (ds : List ℕ)
    (hs : s≤4) (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    let f := Tree.realize D z
    value (forceTerm σ paths s ds) f t =
      forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t) (s,ds) := by
  have hlen : ((ds.take s).map fun j ↦ paths[j]?.getD []).length ≤ 4 :=
    (List.length_map ..).le.trans ((List.length_take_le ..).trans hs)
  simp only [forceTerm,forceValue,tupleValue]
  generalize ds.drop s = tail
  rcases tail with _ | ⟨i,tail⟩
  · simp [value]
  rcases tail with _ | ⟨j,tail⟩
  · simp [value]
  rcases tail with _ | ⟨k,tail⟩
  · rw [value_scale, value_applyProduct _ _ _ hlen D z t]
    simp [List.map_map, Function.comp_def, velocityCoefficient]
    rfl
  · simp [value]

theorem value_flatMap {V α : Type*} [AddCommGroup V] [Module ℝ V]
    (items : List α) (g : α → TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (items.flatMap g) f t = (items.map (fun a ↦ value (g a) f t)).sum := by
  simp [value,List.map_flatMap,sum_flatMap_eq]

theorem forcing_value (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) (hn : n≤6)
    (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    let f := Tree.realize D z
    value (forcing σ paths n) f t = degreeCoefficient (forceIndices 6 4) forceDegree
      (forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t)) n := by
  let f := Tree.realize D z
  change value (collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap (forceTerm σ paths s))) f t = _
  rw [value_collect, value_flatMap, degreeCoefficient_force _ n hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [value_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ds _
  exact forceTerm_value σ paths s ds (by have := List.mem_range.mp hs; omega) D z t

theorem continuous_forceValue (σ : ℚ) (paths : List TimePolynomial) (D : Derivatives d)
    (z : (Space d)) {a : ℕ × List ℕ} (ha : a ∈ forceIndices 6 4) :
    let f := Tree.realize D z
    Continuous (fun t ↦ forceValue σ D (positionCoefficient paths f t) (velocityCoefficient paths f t) a) := by
  rcases a with ⟨s,ds⟩
  rw [forceIndices_eq] at ha
  obtain ⟨s',hs',hds⟩ := List.mem_flatMap.mp ha
  obtain ⟨ds',_,he⟩ := List.mem_map.mp hds
  have hs : s≤4 := by
    have heq := congrArg Prod.fst he
    change s'=s at heq
    have := List.mem_range.mp hs'
    omega
  apply continuous_iff_continuousAt.mpr
  intro t
  simpa only [← forceTerm_value σ paths s ds hs D z] using
    (hasDerivAt_value (forceTerm σ paths s ds) (Tree.realize D z) t).continuousAt

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

theorem amplitudeSum_eq_range {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (ε : ℝ) (X : ℕ → V) (h0 : X 0 = 0) :
    amplitudeSum m ε X = ∑ k ∈ Finset.range (m+1), ε^k • X k := by
  rw [Finset.sum_range_succ']
  simp only [amplitudeSum, positiveOrders, List.map_map, Function.comp_def, sum_map_range,
    h0,smul_zero,add_zero]

theorem amplitudeSum_add {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (t : ℝ) (X Y : ℕ → V) :
    amplitudeSum m t (fun i ↦ X i+Y i) = amplitudeSum m t X+amplitudeSum m t Y := by
  simp only [amplitudeSum,positiveOrders,List.map_map,Function.comp_def,sum_map_range,
    smul_add,Finset.sum_add_distrib]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem horner_range (X : ℕ → V) (n : ℕ) (t : ℝ) :
    horner ((List.range n).map X) t = ∑ i ∈ Finset.range n, t^i • X i := by
  induction n generalizing X with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,horner,ih,
      Finset.sum_range_succ' (fun i ↦ t^i • X i) n,Finset.smul_sum]
    simp only [Function.comp_def, pow_zero, one_smul, pow_succ', smul_smul]
    rw [add_comm]

theorem last_coefficient_zero (m : ℕ) (X : ℕ → V) (h0 : X 0=0) {δ M : ℝ} (hδ : 0<δ)
    (hb : ∀ t : ℝ, 0< t → t<δ → ‖amplitudeSum m t X‖ ≤ M*t^(m+1)) : X m=0 := by
  let cs := (List.range (m+1)).map X
  refine horner_coefficients_zero cs (M := M) hδ ?_ (X m)
    (List.mem_map.mpr ⟨m,List.mem_range.mpr (Nat.lt_succ_self m),rfl⟩)
  intro t ht htd
  simpa only [cs,List.length_map,List.length_range,horner_range,← amplitudeSum_eq_range _ t X h0]
    using hb t ht htd

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem residual_of_force_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : ℝ) {a k full low : V} {R : ℝ} (hf : (-q) • k = full) (hl : low = a)
    (hb : ‖full - low‖ ≤ R) : ‖a + q • k‖ ≤ R := by
  rw [← hf, hl, norm_sub_rev, neg_smul, sub_neg_eq_add] at hb
  exact hb

private theorem residual_of_force_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : ℝ) {b realForce modelForce : V} {R S : ℝ} (hq : |q| = 1)
    (hm : ‖b + q • modelForce‖ ≤ R) (he : ‖realForce - modelForce‖ ≤ S) :
    ‖b + q • realForce‖ ≤ R + S := by
  have hs : ‖q • (realForce - modelForce)‖ ≤ S := by
    rw [norm_smul, Real.norm_eq_abs, hq, one_mul]
    exact he
  calc
    ‖b + q • realForce‖ = ‖(b + q • modelForce) + q • (realForce - modelForce)‖ := by
      apply congrArg (fun x : V ↦ ‖x‖)
      rw [smul_sub]
      abel
    _ ≤ R + S := (norm_add_le _ _).trans (add_le_add hm hs)

private theorem uniform_sixth_force_residual {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (terms : List ι) (degree : ι → ℕ)
    (F : ι → ℝ → V) {S : Set ℝ} (compact : IsCompact S)
    (continuous : ∀ a ∈ terms, ContinuousOn (F a) S) (q : ℝ)
    (acc force : ℝ → ℝ → V)
    (full : ∀ ε t : ℝ, (-q) • force ε t = (terms.map fun a ↦ ε^(degree a) • F a t).sum)
    (low : ∀ ε t : ℝ, (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient terms degree
      (fun a ↦ F a t) k) = acc ε t) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ S →
      ‖acc ε t + q • force ε t‖ ≤ T*|ε|^7 := by
  obtain ⟨T,hT,hb⟩ := uniform_remainder_after_collection terms degree F compact 6 continuous
  refine ⟨T,hT,?_⟩
  intro ε t he ht
  have bound := hb ε t he ht
  change ‖(terms.map fun a ↦ ε^(degree a) • F a t).sum -
    (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient terms degree (fun a ↦ F a t) k)‖ ≤
      T*|ε|^7 at bound
  exact residual_of_force_sum q (full ε t) (low ε t) bound

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem model_residual_on_paths (σ : ℚ) (D : Derivatives d) (z : Space d)
    (paths : List TimePolynomial) :
    let f := Tree.realize D z
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t) +
        (σ:ℝ) • K (taylorModel D 4 (amplitudeSum 6 ε (positionCoefficient paths f t)))
          (amplitudeSum 6 ε (velocityCoefficient paths f t))
          (amplitudeSum 6 ε (velocityCoefficient paths f t))‖ ≤ T*|ε|^7 := by
  let f := Tree.realize D z
  let X := fun t : ℝ ↦ positionCoefficient paths f t
  let V := fun t : ℝ ↦ velocityCoefficient paths f t
  have low (ε t : ℝ) :
      (∑ k ∈ Finset.range 7, ε^k • degreeCoefficient (forceIndices 6 4) forceDegree
        (forceValue σ D (X t) (V t)) k) =
          amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t) := by
    refine Eq.trans ?_ (amplitudeSum_eq_range 6 ε (fun k ↦ value (forcing σ paths k) f t) ?_).symm
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ 6 := by have := Finset.mem_range.mp hk; omega
      exact congrArg (fun u : Space d ↦ ε^k • u) (forcing_value σ paths k hk' D z t).symm
    · rfl
  exact uniform_sixth_force_residual (forceIndices 6 4) forceDegree
    (fun a t ↦ forceValue σ D (X t) (V t) a) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (fun _ ha ↦ (continuous_forceValue σ paths D z ha).continuousOn) (σ:ℝ)
    (fun ε t ↦ amplitudeSum 6 ε (fun k ↦ value (forcing σ paths k) f t))
    (fun ε t ↦ K (taylorModel D 4 (amplitudeSum 6 ε (X t)))
      (amplitudeSum 6 ε (V t)) (amplitudeSum 6 ε (V t)))
    (fun ε t ↦ full_force_expansion σ D (X t) (V t) 6 4 ε) low

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem model_residual (σ : ℚ) (D : Derivatives d) (z : (Space d)) :
    let f := Tree.realize D z
    ∃ T : ℝ, 0≤ T ∧ ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (taylorModel D 4 (displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*|ε|^7 := by
  unfold acceleration displacement velocity
  exact model_residual_on_paths σ D z (signedPaths σ)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem force_error (c a : (Cubic d)) (x v : (Space d)) (η B ε : ℝ)
    (hη : 0≤η) (hB : 0≤ B) (hε : 0≤ε) (hc : ‖c-a‖ ≤ η*‖x‖^5)
    (hx : ‖x‖≤ B*ε) (hv : ‖v‖≤ B*ε) :
    ‖K c v v-K a v v‖ ≤ 8*η*B^7*ε^7 := by
  rw [← K_sub_coeff]
  calc
    _ ≤ 8*‖c-a‖*‖v‖*‖v‖ := norm_K_le _ _ _
    _ ≤ 8*(η*(B*ε)^5)*(B*ε)*(B*ε) := by
      gcongr
      exact hc.trans (by gcongr)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_for_paths (C : (Space d) → (Cubic d)) (p : (Space d)) (model : (Space d) → (Cubic d)) (q : ℝ)
    (X V A : ℝ → ℝ → (Space d)) (ρ η B T : ℝ) (hρ : 0<ρ) (hη : 0≤η) (hB : 1≤B) (hT : 0≤T)
    (hq : |q|=1)
    (hTaylor : ∀ x : (Space d), ‖x‖<ρ → ‖C (p+x)-model x‖ ≤ η*‖x‖^5)
    (hsize : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖≤B*|ε| ∧ ‖V ε t‖≤B*|ε|)
    (hmodel : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (model (X ε t)) (V ε t) (V ε t)‖ ≤ T*|ε|^7) :
    ∃ δ S : ℝ, 0<δ ∧ 0≤S ∧ ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ S*ε^7 := by
  have hBpos : 0<B := by linarith only [hB]
  refine ⟨min 1 (ρ/B),T+8*η*B^7,by positivity,by positivity,?_⟩
  intro ε t hε hδ ht
  have hε1 : |ε|≤1 := by rw [abs_of_nonneg hε]; exact (lt_min_iff.mp hδ).1.le
  obtain ⟨hx,hv⟩ := hsize ε t hε1 ht
  rw [abs_of_nonneg hε] at hx hv
  have hxρ : ‖X ε t‖<ρ := hx.trans_lt (by
    simpa only [mul_comm] using (lt_div_iff₀ hBpos).mp (lt_min_iff.mp hδ).2)
  have hdiff := force_error (C (p+X ε t)) (model (X ε t)) (X ε t) (V ε t) η B ε
    hη hBpos.le hε (hTaylor _ hxρ) hx hv
  have hlow := hmodel ε t hε1 ht
  rw [abs_of_nonneg hε] at hlow
  calc
    ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ T*ε^7 + (8*η*B^7)*ε^7 :=
      residual_of_force_error q hq hlow hdiff
    _ = (T+8*η*B^7)*ε^7 := (add_mul _ _ _).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_of_estimates (C : Space d → Cubic d) (p : Space d)
    (model spatial : Space d → Cubic d) (q : ℝ) (X V A : ℝ → ℝ → Space d)
    (agree : ∀ x, model x = spatial x) (hq : |q| = 1)
    (spatialBound : ∃ ρ η : ℝ, 0 < ρ ∧ 0 ≤ η ∧ ∀ x : Space d, ‖x‖ < ρ →
      ‖C (p+x) - spatial x‖ ≤ η*‖x‖^5)
    (sizeBound : ∃ B : ℝ, 1 ≤ B ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖ ≤ B*|ε| ∧ ‖V ε t‖ ≤ B*|ε|)
    (modelBound : ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t + q • K (model (X ε t)) (V ε t) (V ε t)‖ ≤ T*|ε|^7) :
    ∃ δ S : ℝ, 0 < δ ∧ 0 ≤ S ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t + q • K (C (p + X ε t)) (V ε t) (V ε t)‖ ≤ S*ε^7 := by
  obtain ⟨ρ,η,hρ,hη,ht⟩ := spatialBound
  obtain ⟨B,hB,hs⟩ := sizeBound
  obtain ⟨T,hT,hm⟩ := modelBound
  exact actual_residual_for_paths C p model q X V A ρ η B T hρ hη hB hT hq
    (fun x hx ↦ by rw [agree x]; exact ht x hx) hs hm

private theorem cast_sign_abs_one {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) : |(σ : ℝ)| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem actual_residual_with_evaluator {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {p : Space d} (hp : p ∈ Ω)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) (f : Tree → Space d)
    (modelBound : ∃ T : ℝ, 0 ≤ T ∧ ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K
          (taylorModel (fieldDerivatives C p) 4 (displacement σ f ε t))
          (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*|ε|^7) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p + displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7 :=
  actual_residual_of_estimates C p (taylorModel (fieldDerivatives C p) 4) (spatialTaylor C 4 p)
    (σ : ℝ) (displacement σ f) (velocity σ f) (acceleration σ f)
    (taylorModel_field C p 4) (cast_sign_abs_one hσ)
    (exists_spatialTaylor_bound hΩ hC hp 4) (trajectory_size σ f) modelBound

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem actual_residual {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    {p : (Space d)} (hp : p ∈ Ω) {σ : ℚ} (hσ : σ=1 ∨ σ= -1) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    ∃ δ T : ℝ, 0<δ ∧ 0≤ T ∧ ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p+displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7 :=
  @actual_residual_with_evaluator d Ω C hΩ hC p hp σ hσ (Tree.realize (fieldDerivatives C p) z)
    (@model_residual d σ (fieldDerivatives C p) z)

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem scale_comparison_force (q : ℝ) (a v : (Space d)) (c : (Cubic d)) :
    (4 : ℝ) • a + K (q • c) ((2 : ℝ) • v) ((2 : ℝ) • v) =
    (4 : ℝ) • (a + q • K c v v) := by
  simp only [K_smul_coeff, K_smul_left, K_smul_right, smul_add, smul_smul]
  ring_nf

private theorem rescale_seventh_bound (L M r T ε : ℝ)
    (hsmall : 8*L*r^2+16*M*r < 1/2) (hR : 0 ≤ 4*T*ε^7) :
    (4*T)*ε^7/(1-8*L*r^2-16*M*r) ≤ (8*T)*ε^7 := by
  have hgap : 0 ≤ (1-8*L*r^2-16*M*r)-(1/2) := by linarith only [hsmall]
  apply (div_le_iff₀ (by linarith only [hsmall] : 0 < 1-8*L*r^2-16*M*r)).mpr
  nlinarith only [mul_nonneg hR hgap]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem sixth_comparison_for_paths (C : (Space d) → (Cubic d)) (p z : (Space d)) (q : ℝ) (hq : |q|=1)
    (X V A : ℝ → ℝ → (Space d)) (r M L : ℝ) (hr : 0<r) (hM : 0≤M) (hL : 0≤L)
    (hbound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2) (δ T B : ℝ) (hδ : 0<δ) (hT : 0≤T) (hB : 1≤B)
    (herr : ∀ ε t : ℝ, 0≤ε → ε<δ → t ∈ Icc (-1:ℝ) 1 →
      ‖A ε t+q • K (C (p+X ε t)) (V ε t) (V ε t)‖ ≤ T*ε^7)
    (hsize : ∀ ε t : ℝ, |ε|≤1 → t ∈ Icc (-1:ℝ) 1 →
      ‖X ε t‖≤B*|ε| ∧ ‖V ε t‖≤B*|ε|)
    (dX : ∀ ε t : ℝ, HasDerivAt (X ε) (V ε t) t)
    (dV : ∀ ε t : ℝ, HasDerivAt (V ε) (A ε t) t)
    (endpoints : ∀ ε : ℝ, X ε (-1) = -(ε • z) ∧ X ε 1 = ε • z) :
    ∃ δ' S : ℝ, 0<δ' ∧ 0≤S ∧ ∀ ε : ℝ, 0≤ε → ε<δ' → ∀ γ v : ℝ → (Space d),
      IsShortGeodesic C q p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+X ε 0)‖ ≤ S*ε^7 := by
  have hBpos : 0< B := by linarith only [hB]
  refine ⟨min δ (min 1 (r/(2*B))),8*T,by positivity,by positivity,?_⟩
  intro ε hε hεsmall γ v hγ
  obtain ⟨hεδ,hmin⟩ := lt_min_iff.mp hεsmall
  obtain ⟨hε1,hεB⟩ := lt_min_iff.mp hmin
  have hεabs : |ε|≤1 := by simpa only [abs_of_nonneg hε] using hε1.le
  have hBr : 2*(B*ε)< r := by linarith only [(lt_div_iff₀ (by positivity : 0<2*B)).mp hεB]
  let τ := fun t : ℝ ↦ 2*t-1
  let y := fun t ↦ p+X ε (τ t)
  let w := fun t ↦ (2:ℝ) • V ε (τ t)
  let b := fun t ↦ (4:ℝ) • A ε (τ t)
  let Cs := fun x ↦ q • C x
  have hτ (t : ℝ) : HasDerivAt τ 2 t := by
    simpa [τ] using (((hasDerivAt_id t).const_mul (2:ℝ)).sub_const (1:ℝ))
  have hτmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : τ t ∈ Icc (-1:ℝ) 1 :=
    ⟨by dsimp [τ]; linarith [ht.1], by dsimp [τ]; linarith [ht.2]⟩
  have hy (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt y (w t) t := by
    simpa only [y,w,Function.comp_def] using
      (((dX ε (τ t)).scomp t (hτ t)).const_add p)
  have hw (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt w (b t) t := by
    simpa only [w,b,Function.comp_def,smul_smul,show (2:ℝ)*2=4 by norm_num] using
      (((dV ε (τ t)).scomp t (hτ t)).fun_const_smul (2:ℝ))
  have hS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖X ε (τ t)‖≤ B*ε ∧ ‖V ε (τ t)‖≤ B*ε := by
    simpa only [abs_of_nonneg hε] using hsize ε (τ t) hεabs (hτmem t ht)
  have hyS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y t ∈ ball p r := by
    rw [mem_ball,dist_eq_norm]
    simpa only [y,add_sub_cancel_left] using (hS t ht).1.trans_lt
      (show B*ε< r by nlinarith [mul_nonneg hBpos.le hε])
  have hwS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖w t‖≤ r := by
    simp only [w,norm_smul,Real.norm_ofNat]
    linarith [(hS t ht).2]
  have hcM (x : (Space d)) (hx : x ∈ ball p r) : ‖Cs x‖≤ M := by
    simpa only [Cs,norm_smul,Real.norm_eq_abs,hq,one_mul] using hbound x hx
  have hcL (x : (Space d)) (hx : x ∈ ball p r) (y : (Space d)) (hy : y ∈ ball p r) :
      ‖Cs x-Cs y‖ ≤ L*‖x-y‖ := by
    simpa only [Cs,← smul_sub,norm_smul,Real.norm_eq_abs,hq,one_mul] using hLip x hx y hy
  have hend := endpoints ε
  have hy0 : γ 0 = y 0 := by
    change γ 0 = p + X ε (τ 0)
    rw [show τ 0 = -1 by norm_num [τ], hend.1]
    change γ 0 = p + -(ε • z)
    simpa only [sub_eq_add_neg] using hγ.2.1
  have hy1 : γ 1 = y 1 := by
    rw [show y 1=p+X ε (τ 1) from rfl,show τ 1=1 by norm_num [τ],hend.2]
    exact hγ.2.2.1
  have hres (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖b t+K (Cs (y t)) (w t) (w t)‖ ≤ (4*T)*ε^7 := by
    have he : b t+K (Cs (y t)) (w t) (w t) =
        (4:ℝ) • (A ε (τ t)+q •
          K (C (y t)) (V ε (τ t)) (V ε (τ t))) := by
      exact scale_comparison_force q (A ε (τ t)) (V ε (τ t)) (C (y t))
    rw [he,norm_smul,Real.norm_ofNat]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤4)
    dsimp only [y]
    exact herr ε (τ t) hε hεδ (hτmem t ht)
  have hc := geodesic_polynomial_comparison Cs (ball p r) M L r ((4*T)*ε^7)
    hM hL hr.le hcM hcL (by linarith only [hsmall]) γ v y w b hγ.1.1
    (by simpa only [Cs,K_smul_coeff,neg_smul] using hγ.1.2) hy hw hy0 hy1
    (fun t ht ↦ (hγ.2.2.2 t ht).1) hyS (fun t ht ↦ (hγ.2.2.2 t ht).2.le) hwS hres
    (1/2) (by norm_num)
  have hmid : τ (1/2)=0 := by norm_num [τ]
  have hR : 0≤4*T*ε^7 := by positivity
  have hmidBound := hc.1
  rw [show y (1/2)=p+X ε 0 by simp only [y,hmid]] at hmidBound
  exact hmidBound.trans (rescale_seventh_bound L M r T ε hsmall hR)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem sixth_comparison_with_tree (C : Space d → Cubic d) (p z : Space d)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (f : Tree → Space d) (direction : f .direction = z)
    (r M L : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (bound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (lip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (small : 8*L*r^2 + 16*M*r < 1/2)
    (residual : ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε t : ℝ, 0 ≤ ε → ε < δ → t ∈ Icc (-1:ℝ) 1 →
      ‖acceleration σ f ε t + (σ:ℝ) • K (C (p+displacement σ f ε t))
        (velocity σ f ε t) (velocity σ f ε t)‖ ≤ T*ε^7) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 ≤ T ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ → ∀ γ v : ℝ → Space d,
      IsShortGeodesic C (σ:ℝ) p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+displacement σ f ε 0)‖ ≤ T*ε^7 := by
  obtain ⟨δ,T,hδ,hT,error⟩ := residual
  obtain ⟨B,hB,size⟩ := trajectory_size σ f
  have sign : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have endpoints (ε : ℝ) : displacement σ f ε (-1) = -(ε • z) ∧ displacement σ f ε 1 = ε • z := by
    simpa only [direction] using displacement_endpoints hσ f ε
  exact sixth_comparison_for_paths C p z (σ:ℝ) sign
    (displacement σ f) (velocity σ f) (acceleration σ f) r M L hr hM hL bound lip small
    δ T B hδ hT hB error size (hasDerivAt_displacement σ f) (hasDerivAt_velocity hσ f) endpoints

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem sixth_geodesic_comparison {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) {p : (Space d)} (hp : p ∈ Ω) (z : (Space d)) {σ : ℚ} (hσ : σ=1 ∨ σ= -1)
    (r M L : ℝ) (hr : 0< r) (hM : 0≤ M) (hL : 0≤ L)
    (hbound : ∀ x ∈ ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2) :
    let f := Tree.realize (fieldDerivatives C p) z
    ∃ δ T : ℝ, 0<δ ∧ 0≤ T ∧ ∀ ε : ℝ, 0≤ε → ε<δ → ∀ γ v : ℝ → (Space d),
      IsShortGeodesic C (σ:ℝ) p r (p-ε • z) (p+ε • z) γ v →
      ‖γ (1/2)-(p+displacement σ f ε 0)‖ ≤ T*ε^7 :=
  sixth_comparison_with_tree C p z σ hσ (Tree.realize (fieldDerivatives C p) z) rfl
    r M L hr hM hL hbound hLip hsmall
    (actual_residual (Ω := Ω) (C := C) hΩ hC (p := p) hp (σ := σ) hσ z)

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

theorem sixth_obstruction_of_short_complementary_pairs {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {p : (Space d)} (hp : p ∈ Ω)
    (hpairs : ArbitrarilyShortComplementaryPairs C p) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0 := by
  let f := Tree.realize (fieldDerivatives C p) z
  let X := fun i ↦ positionCoefficient (signedPaths 1) f 0 i +
    positionCoefficient (signedPaths (-1)) f 0 i
  change value affineSixth f 0 + value higherSixth f 0 = 0
  rw [← summed_sixth_midpoint]
  change X 6=0
  have h0 : X 0=0 := by change (0:(Space d))+0=0; exact add_zero _
  obtain ⟨r,hr,M,hM,L,hL,_,hbound,hLip,hsmall⟩ :=
    local_coefficient_bounds hΩ hp (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp))
  obtain ⟨δ₁,T₁,hδ₁,hT₁,hPlus⟩ := sixth_geodesic_comparison hΩ hC hp z
    (σ := 1) (Or.inl rfl) r M L hr hM hL hbound hLip hsmall
  obtain ⟨δ₂,T₂,hδ₂,hT₂,hMinus⟩ := sixth_geodesic_comparison hΩ hC hp z
    (σ := -1) (Or.inr rfl) r M L hr hM hL hbound hLip hsmall
  obtain ⟨ρ,hρ,hpairs'⟩ := hpairs r hr
  let δ := min δ₁ (min δ₂ (ρ/(‖z‖+1)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  apply last_coefficient_zero 6 X h0 (M := T₁+T₂) hδ
  intro ε hε hεδ
  obtain ⟨hε₁,hεrest⟩ := lt_min_iff.mp hεδ
  obtain ⟨hε₂,hεend⟩ := lt_min_iff.mp hεrest
  have hz : ε*‖z‖<ρ := by
    nlinarith only [(lt_div_iff₀ (by positivity : 0<‖z‖+1)).mp hεend,hε]
  have hP : p-ε • z ∈ ball p ρ := by
    rwa [mem_ball,dist_eq_norm,show p-ε • z-p = -(ε • z) by abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  have hQ : p+ε • z ∈ ball p ρ := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  obtain ⟨γ,v,η,w,hγ,hη,hcomp⟩ := hpairs' _ _ hP hQ
  let x := displacement 1 f ε 0
  let y := displacement (-1) f ε 0
  have hx : ‖γ (1/2)-(p+x)‖≤ T₁*ε^7 :=
    hPlus ε hε.le hε₁ γ v (by simpa only [Rat.cast_one] using hγ)
  have hy : ‖η (1/2)-(p+y)‖≤ T₂*ε^7 :=
    hMinus ε hε.le hε₂ η w (by simpa only [Rat.cast_neg,Rat.cast_one] using hη)
  have hxy : amplitudeSum 6 ε X = x+y :=
    amplitudeSum_add 6 ε (positionCoefficient (signedPaths 1) f 0)
      (positionCoefficient (signedPaths (-1)) f 0)
  have hsum : γ (1/2)+η (1/2)=p+p := by rw [hcomp]; abel
  have hdef : x+y = (p+x-γ (1/2))+(p+y-η (1/2)) := by
    calc
      _ = (p+x)+(p+y)-(p+p) := by abel
      _ = _ := by rw [← hsum]; abel
  rw [hxy,hdef,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_sub_rev] using hx) (by simpa only [norm_sub_rev] using hy))

theorem sixth_obstruction_of_localMidpointInvariance {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hm : LocalMidpointInvariance Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (z : (Space d)) :
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0 :=
  sixth_obstruction_of_short_complementary_pairs hΩ hC hp
    (localMidpointInvariance_arbitrarilyShort hΩ hp (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm) z

end EuclideanMidpointRigidity
end
end

section

open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

structure MidpointJetEquations (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop where
  quartic : QuarticOn Ω C
  sixth : ∀ ⦃p⦄, p ∈ Ω → ∀ z : Space d,
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0

theorem MidpointJetEquations.of_midpoint {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hm : LocalMidpointInvariance Ω C) :
    MidpointJetEquations Ω C :=
  ⟨QuarticOn.of_midpoint hΩ (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm,
    fun _ hp z ↦ sixth_obstruction_of_localMidpointInvariance hΩ hC hm hp z⟩

theorem MidpointJetEquations.mono {Ω V : Set (Space d)} {C : Space d → Cubic d}
    (h : MidpointJetEquations Ω C) (hV : V ⊆ Ω) : MidpointJetEquations V C :=
  ⟨fun _ hp ↦ h.quartic (hV hp),fun _ hp ↦ h.sixth (hV hp)⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

structure LiftedSection (d : ℕ) where
  domain : Set (Space d)
  field : Space d → Cubic d
  axis : Space d → Space d
  isOpen : IsOpen domain
  smooth : ContDiffOn ℝ ∞ field domain
  smoothAxis : ContDiffOn ℝ ∞ axis domain
  equations : MidpointJetEquations domain field
  unit : ∀ p ∈ domain, ‖axis p‖=1
  critical : ∀ p ∈ domain, K (field p) (axis p) (axis p)=sectionValue field axis p • axis p
  positive : ∀ p ∈ domain, 0< sectionValue field axis p
  lift : ∀ p ∈ domain, fderiv ℝ axis p (axis p)=liftStep (sectionValue field axis p) (fderiv ℝ field p) (axis p)

namespace LiftedSection
variable (S : LiftedSection d)

def a := sectionValue S.field S.axis
end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def Maximizes (p : (Space d)) : Prop := ∀ z : (Space d), ‖z‖=1 → ⟪K (S.field p) z z,z⟫_ℝ ≤ S.a p


end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set MeasureTheory
namespace EuclideanMidpointRigidity.PathIntegral

abbrev Time := Icc (0:ℝ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (f : C(Time,E)) (t : ℝ) : E := f (projIcc 0 1 zero_le_one t)

theorem continuous_extend (f : C(Time,E)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

theorem extend_mem (f : C(Time,E)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extend f t=f ⟨t,ht⟩ := by simp [extend,projIcc_of_mem,ht]

def primitive (f : C(Time,E)) (t : ℝ) : E := ∫ s in (0:ℝ)..t, extend f s

theorem hasDerivAt_primitive (f : C(Time,E)) (t : ℝ) : HasDerivAt (primitive f) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend f).intervalIntegrable _ _)
    (continuous_extend f).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_extend f).continuousAt

theorem continuous_primitive (f : C(Time,E)) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive f t).continuousAt

theorem primitive_add (f g : C(Time,E)) (t : ℝ) : primitive (f+g) t=primitive f t+primitive g t :=
  intervalIntegral.integral_add ((continuous_extend f).intervalIntegrable _ _) ((continuous_extend g).intervalIntegrable _ _)

theorem primitive_smul (r : ℝ) (f : C(Time,E)) (t : ℝ) : primitive (r • f) t=r • primitive f t :=
  intervalIntegral.integral_smul r _

def integration : C(Time,E) →L[ℝ] C(Time,E) := by
  let L : C(Time,E) →ₗ[ℝ] C(Time,E) := {
    toFun := fun f ↦ ⟨fun s ↦ primitive f s,(continuous_primitive f).comp continuous_subtype_val⟩
    map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ primitive_add f g t
    map_smul' := fun r f ↦ ContinuousMap.ext fun t ↦ primitive_smul r f t }
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  change ‖∫ s in (0:ℝ)..t.val, extend f s‖ ≤ ‖f‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t.val)
    (f := extend f) (C := ‖f‖) (fun s _ ↦ f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f)])

end EuclideanMidpointRigidity.PathIntegral

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flowResidual (f : C(E,E)) (q : (E × ℝ) × (C(Time,E))) : (C(Time,E)) :=
  q.2 - ContinuousMap.const Time q.1.1 - q.1.2 • integration (f.comp q.2)

theorem contDiff_flowResidual (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) :
    ContDiff ℝ ∞ (flowResidual f) := by
  have hi : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  let constPath : E →L[ℝ] (C(Time,E)) := ContinuousLinearMap.const ℝ Time
  have hc : ContDiff ℝ ∞ (ContinuousMap.const Time : E → (C(Time,E))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E) (F := (C(Time,E))) constPath
  have hA : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ integration (f.comp q.2)) :=
    (integration (E := E)).contDiff.comp ((postcomp_contDiff f hf).comp contDiff_snd)
  exact (contDiff_snd.sub (hc.comp hi)).sub (ht.smul hA)

theorem smooth_flow_paths (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (s : E × ℝ → (C(Time,E))), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ s V ∧
      (∀ q ∈ V, s q=ContinuousMap.const Time q.1+q.2 • integration (f.comp (s q))) ∧
      ∀ q ∈ V, (fderiv ℝ (flowResidual f) (q,s q) ∘L .inr ℝ (E × ℝ) (C(Time,E))).IsInvertible := by
  let u : (E × ℝ) × (C(Time,E)) := ((p,0),ContinuousMap.const Time p)
  let R := flowResidual f
  let L := fun v : (E × ℝ) × (C(Time,E)) ↦ fderiv ℝ R v ∘L .inr ℝ (E × ℝ) (C(Time,E))
  have hr := contDiff_flowResidual f hf
  have hL : Continuous L := (hr.continuous_fderiv (by decide)).clm_comp continuous_const
  let O := L ⁻¹' {T : (C(Time,E)) →L[ℝ] (C(Time,E)) | T.IsInvertible}
  have hO : IsOpen O := ContinuousLinearEquiv.isOpen.preimage hL
  have hu : u ∈ O := by
    have hcomp := ((hr.differentiable (by decide) u).hasFDerivAt).comp u.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
    have hid : HasFDerivAt (fun Z : (C(Time,E)) ↦ flowResidual f (u.1,Z)) (ContinuousLinearMap.id ℝ (C(Time,E))) u.2 := by
      simpa [flowResidual,u] using (hasFDerivAt_id u.2).sub_const (ContinuousMap.const Time p)
    have he : L u=ContinuousLinearMap.id ℝ (C(Time,E)) := hcomp.unique hid
    change (L u).IsInvertible
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ (C(Time,E)),rfl⟩
  obtain ⟨V,D,s,hV,hD,huD,hs,hsol,hgraph⟩ := smooth_implicit_patch hO hr.contDiffOn
    (fun v hv ↦ (show (L v).IsInvertible from hv)) hu
  have hpV := (hgraph u huD).1
  have hsu : s (p,0)=ContinuousMap.const Time p := (hgraph u huD).2 rfl
  have hR₀ : R u=0 := by simp [R,u,flowResidual]
  let V' := V ∩ (fun q ↦ (q,s q)) ⁻¹' O
  have hV' : IsOpen V' := (continuousOn_id.prodMk hs.continuousOn).isOpen_inter_preimage hV hO
  refine ⟨V',s,hV',⟨hpV,by change ((p,0),s (p,0)) ∈ O; rwa [hsu]⟩,hs.mono inter_subset_left,?_,fun q hq ↦ hq.2⟩
  intro q hq
  have he := (hsol q hq.1).trans hR₀
  change s q-ContinuousMap.const Time q.1-q.2 • integration (f.comp (s q))=0 at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem smooth_autonomous_unique {F : E → E} (hF : ContDiff ℝ 1 F) {a b : ℝ → E}
    (ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a (F (a r)) r)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (F (b r)) r) (h₀ : a 0=b 0) :
    EqOn a b (Icc (0:ℝ) 1) := by
  have hca := HasDerivAt.continuousOn ha
  have hcb := HasDerivAt.continuousOn hb
  let S := a '' Icc (0:ℝ) 1 ∪ b '' Icc (0:ℝ) 1
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hca).union (isCompact_Icc.image_of_continuousOn hcb)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ S) (fun _ _ ↦ hK) hca
    (fun r hr ↦ (ha r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inl (mem_image_of_mem a (Ico_subset_Icc_self hr))) hcb
    (fun r hr ↦ (hb r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inr (mem_image_of_mem b (Ico_subset_Icc_self hr))) h₀

def flowCurve (f : C(E,E)) (y : E) (τ : ℝ) (Z : (C(Time,E))) (r : ℝ) : E := y+τ • primitive (f.comp Z) r

theorem flowCurve_at {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) (r : Time) : flowCurve f y τ Z r=Z r := by
  exact (congrArg (fun curve : C(Time,E) ↦ curve r) hZ).symm

theorem flowCurve_derivative {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (flowCurve f y τ Z) (τ • f (flowCurve f y τ Z r)) r := by
  have h := ((hasDerivAt_primitive (f.comp Z) r).fun_const_smul τ).const_add y
  rw [extend_mem _ hr] at h
  have hv : flowCurve f y τ Z r=Z ⟨r,hr⟩ := flowCurve_at hZ (⟨r,hr⟩ : Time)
  rw [hv]
  exact h

theorem flowCurve_scale (f : C(E,E)) (hf : ContDiff ℝ 1 (f : E → E)) {y : E} {τ k : ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) {Z Z' : (C(Time,E))} (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z))
    (hZ' : Z'=ContinuousMap.const Time y+(k*τ) • integration (f.comp Z')) :
    Z' (⟨1,by simp⟩ : Time)=flowCurve f y τ Z k := by
  let a := flowCurve f y (k*τ) Z'
  let b := fun r ↦ flowCurve f y τ Z (k*r)
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt b ((k*τ) • f (b r)) r := by
    have hm : k*r ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_right hk.1 hr.2).trans hk.2⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ k*s) k r := by simpa using (hasDerivAt_id r).const_mul k
    have h := (flowCurve_derivative hZ hm).scomp r hlin
    simpa [b,Function.comp_def,smul_smul] using h
  have ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a ((k*τ) • f (a r)) r := fun r hr ↦ flowCurve_derivative hZ' hr
  have h₀ : a 0=b 0 := by simp [a,b,flowCurve,primitive]
  have he := smooth_autonomous_unique (hf.const_smul (k*τ)) ha hb h₀ (x := 1) (by simp)
  simpa only [a,b,mul_one,flowCurve_at hZ' (⟨1,by simp⟩ : Time)] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_autonomous_flow (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨V,s,hV,hp,hs,hsol,_⟩ := smooth_flow_paths f hf p
  let one : Time := ⟨1,by simp⟩
  let L : (C(Time,E)) →L[ℝ] E := ContinuousMap.evalCLM ℝ one
  let Φ := fun q ↦ L (s q)
  have hph : ContDiffOn ℝ ∞ Φ V := L.contDiff.comp_contDiffOn hs
  have hs₀ (y : E) (hy : (y,0) ∈ V) : s (y,0)=ContinuousMap.const Time y := by simpa using hsol (y,0) hy
  have h₀ (y : E) (hy : (y,0) ∈ V) : Φ (y,0)=y := by change s (y,0) one=y; rw [hs₀ y hy]; rfl
  refine ⟨V,Φ,hV,hp,hph,h₀,?_⟩
  rintro ⟨y,τ⟩ hq
  let g := fun r ↦ Φ (y,r)
  have hline : ContDiff ℝ ∞ (fun r : ℝ ↦ (y,r)) := contDiff_const.prodMk contDiff_id
  have hsc : ContDiffAt ℝ ∞ (fun r ↦ s (y,r)) τ :=
    (hs.contDiffAt (hV.mem_nhds hq)).comp τ hline.contDiffAt
  have hgc : ContDiffAt ℝ ∞ g τ := L.contDiff.contDiffAt.comp τ hsc
  change HasDerivAt g (f (g τ)) τ
  by_cases ht : τ=0
  · subst τ
    let A := fun r ↦ L (integration (f.comp (s (y,r))))
    have hA : ContDiffAt ℝ ∞ A 0 := L.contDiff.contDiffAt.comp 0 ((integration (E := E)).contDiff.contDiffAt.comp 0
      ((postcomp_contDiff f hf).contDiffAt.comp 0 hsc))
    have he : g =ᶠ[𝓝 0] fun r ↦ y+r • A r := by
      filter_upwards [hline.continuous.continuousAt (hV.mem_nhds hq)] with r hr
      exact congrArg (fun a : (C(Time,E)) ↦ a one) (hsol (y,r) hr)
    have hpA : A 0=f y := by
      change primitive (f.comp (s (y,0))) 1=f y
      rw [hs₀ y hq]
      simp [primitive,extend]
    have h := (((hasDerivAt_id (0:ℝ)).smul (hA.differentiableAt (by decide)).hasDerivAt).const_add y)
    have hg₀ : g 0=y := h₀ y hq
    rw [hg₀]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [hpA,Function.id_def] using h
  · have h₁ : ContDiff ℝ 1 (f : E → E) := hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
    have hg := (hgc.differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r*τ) τ 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const τ
    have hd : HasDerivAt g (deriv g τ) (1*τ) := by simpa using hg
    have hleft := hd.scomp 1 hlin
    have hj : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hnear : ∀ᶠ r in 𝓝 (1:ℝ), (y,r*τ) ∈ V := by
      have hc : Continuous (fun r : ℝ ↦ (y,r*τ)) := continuous_const.prodMk (continuous_id.mul continuous_const)
      apply hc.continuousAt (hV.mem_nhds _)
      simpa using hq
    have heq : (fun r ↦ g (r*τ)) =ᶠ[𝓝[Icc (0:ℝ) 1] 1] flowCurve f y τ (s (y,τ)) := by
      filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with r hr hv
      exact flowCurve_scale f h₁ hr (hsol (y,τ) hq) (hsol (y,r*τ) hv)
    have hcurve := flowCurve_derivative (hsol (y,τ) hq) hj
    have hat : flowCurve f y τ (s (y,τ)) 1=g τ := flowCurve_at (hsol _ hq) one
    rw [hat] at hcurve
    have hright := hcurve.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq hj
    have huniq := uniqueDiffOn_Icc_zero_one 1 hj
    have hv := (hleft.hasDerivWithinAt.derivWithin huniq).symm.trans (hright.derivWithin huniq)
    have hd' : deriv g τ=f (g τ) := by
      simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using congrArg (fun v : E ↦ τ⁻¹ • v) hv
    rwa [hd'] at hg

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem smooth_local_flow {W : Set E} (hW : IsOpen W) {f : E → E} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      MapsTo Φ V W ∧ (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨g,hg,heq⟩ := local_smooth_representative hW hf hp
  obtain ⟨U,hUeq,hU,hpU⟩ := mem_nhds_iff.mp (heq.and (hW.mem_nhds hp))
  obtain ⟨V,Φ,hV,hpV,hs,h₀,hd⟩ := smooth_autonomous_flow (⟨g,hg.continuous⟩ : C(E,E)) hg p
  let D := V ∩ Φ ⁻¹' U
  have hD : IsOpen D := hs.continuousOn.isOpen_inter_preimage hV hU
  refine ⟨D,Φ,hD,⟨hpV,by change Φ (p,0) ∈ U; rwa [h₀ p hpV]⟩,hs.mono inter_subset_left,
    fun q hq ↦ (hUeq hq.2).2,fun y hy ↦ h₀ y hy.1,?_⟩
  intro q hq
  rw [← (hUeq hq.2).1]
  exact hd q hq.1

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem IsShortGeodesic.reverse {C : (Space d) → Cubic d} {σ r : ℝ} {p L R : (Space d)} {x v : ℝ → (Space d)}
    (h : IsShortGeodesic C σ p r L R x v) :
    IsShortGeodesic C σ p r R L (fun t ↦ x (1-t)) (fun t ↦ -v (1-t)) := by
  have rev {t : ℝ} (ht : t ∈ UnitInterval) : 1-t ∈ UnitInterval := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨⟨?_,?_⟩,by simpa only [sub_zero] using h.2.2.1,by simpa only [sub_self] using h.2.1,?_⟩
  · intro t ht
    simpa [Function.comp_def] using (h.1.1 (1-t) (rev ht)).scomp t ((hasDerivAt_id t).const_sub 1)
  · intro t ht
    simpa [Function.comp_def] using ((h.1.2 (1-t) (rev ht)).scomp t ((hasDerivAt_id t).const_sub 1)).fun_neg
  · intro t ht
    simpa only [norm_neg] using h.2.2.2 _ (rev ht)

theorem IsCanonicalLocalMidpoint.swap {Ω : Set (Space d)} {C : (Space d) → Cubic d} {σ r : ℝ} {p : (Space d)}
    {W : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)} (ha : IsCanonicalLocalMidpoint Ω C σ p r W A)
    {q : ((Space d) × (Space d))} (hq : q ∈ W) (hr : q.swap ∈ W) : A q.2 q.1=A q.1 q.2 := by
  obtain ⟨x,v,h,hm,_⟩ := ha.2.2.2.2 q.1 q.2 hq
  obtain ⟨y,w,_,hn,hu⟩ := ha.2.2.2.2 q.2 q.1 hr
  have he := (hu _ _ h.reverse middleParameter middleParameter.property).1
  rw [hn,hm]
  change x (1-1/2)=y (1/2) at he
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at he
  exact he.symm

theorem SmoothEndpointFamily.phase_unique {Ω : Set (Space d)} {C : (Space d) → Cubic d} {σ r : ℝ} {p : (Space d)}
    (F : SmoothEndpointFamily C σ p r) {W : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)} (ha : IsCanonicalLocalMidpoint Ω C σ p r W A)
    {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (hw : q ∈ W) {x v : ℝ → (Space d)} (h : IsShortGeodesic C σ p r q.1 q.2 x v) (t : UnitInterval) :
    F.phase q t=(x t,v t) := by
  obtain ⟨γ,u,_,_,hu⟩ := ha.2.2.2.2 q.1 q.2 hw
  obtain ⟨h₁,h₂⟩ := hu _ _ (F.short hq) _ t.property
  obtain ⟨h₃,h₄⟩ := hu _ _ h _ t.property
  rw [← F.phase_eq hq t,h₁,h₂,h₃,h₄]

structure OrientedEndpointChart (C : (Space d) → Cubic d) (p : (Space d)) where
  plusRadius : ℝ
  minusRadius : ℝ
  positivePlus : 0< plusRadius
  positiveMinus : 0< minusRadius
  plus : SmoothEndpointFamily C 1 p plusRadius
  minus : SmoothEndpointFamily C (-1) p minusRadius
  domain : Set ((Space d) × (Space d))
  isOpen : IsOpen domain
  center : (p,p) ∈ domain
  plusDomain : ∀ q ∈ domain, q ∈ plus.domain
  minusDomain : ∀ q ∈ domain, q.swap ∈ minus.domain
  plusUnique : ∀ q ∈ domain, ∀ x v, IsShortGeodesic C 1 p plusRadius q.1 q.2 x v →
    ∀ t : UnitInterval, plus.phase q t=(x t,v t)
  minusUnique : ∀ q ∈ domain, ∀ x v, IsShortGeodesic C (-1) p minusRadius q.2 q.1 x v →
    ∀ t : UnitInterval, minus.phase q.swap t=(x t,v t)
  law : ∀ q ∈ domain, (plus.phase q middleParameter).1 + (minus.phase q.swap middleParameter).1=q.1+q.2

theorem oriented_endpoint_chart {Ω : Set (Space d)} {C : (Space d) → Cubic d} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hm : LocalMidpointInvariance Ω C) {p : (Space d)} (hp : p ∈ Ω) : Nonempty (OrientedEndpointChart C p) := by
  obtain ⟨r,s,W,A,B,hA,hB,hlaw⟩ := hm p hp
  obtain ⟨F⟩ := exists_smooth_endpoint_family hΩ hC hp 1 hA.1
  obtain ⟨G⟩ := exists_smooth_endpoint_family hΩ hC hp (-1) hB.1
  let D := (W ∩ F.domain) ∩ Prod.swap ⁻¹' (W ∩ G.domain)
  have hD : IsOpen D := (hA.2.2.1.inter F.isOpen).inter ((hB.2.2.1.inter G.isOpen).preimage continuous_swap)
  refine ⟨⟨r,s,hA.1,hB.1,F,G,D,hD,⟨⟨hA.2.2.2.1,F.center⟩,hB.2.2.2.1,G.center⟩,fun _ h ↦ h.1.2,fun _ h ↦ h.2.2,
    fun _ h _ _ hg ↦ F.phase_unique hA h.1.2 h.1.1 hg,fun _ h _ _ hg ↦ G.phase_unique hB h.2.2 h.2.1 hg,?_⟩⟩
  intro q hq
  rw [F.midpoint_eq hA hq.1.2 hq.1.1,G.midpoint_eq hB hq.2.2 hq.2.1]
  exact (congrArg (fun v ↦ A q.1 q.2+v) (hB.swap hq.1.1 hq.2.1)).trans (hlaw _ _ hq.1.1)

namespace OrientedEndpointChart
variable {C : Space d → Cubic d} {p : Space d} (D : OrientedEndpointChart C p)

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

private theorem triangle (c : (Cubic d)) (h v : (Space d)) : ⟪K c v h,h⟫_ℝ =⟪K c h h,v⟫_ℝ := by
  rw [K_symm c v h,K_selfAdjoint,real_inner_comm]

theorem quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hQ : ∀ w, obstruction c J w=0) (h v : (Space d)) :
    10*⟪K (J (K c h v)) h h,h⟫_ℝ +15*⟪K (J (K c h h)) h h,v⟫_ℝ -
    4*⟪K c h v,K (J h) h h⟫_ℝ -2*⟪K c h h,K (J v) h h⟫_ℝ -4*⟪K c h h,K (J h) v h⟫_ℝ =0 := by
  let y := fun t : ℝ ↦ h+t • v
  have hy : HasDerivAt y v 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add h
  have hy₀ : y 0=h := by simp [y]
  let q := fun t ↦ K c (y t) (y t)
  have dq : HasDerivAt q ((2:ℝ) • K c h v) 0 := by
    convert! hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy using 1
    simp only [hy₀,K_symm c v h,two_smul]; simp [K]
  let u := fun t ↦ K (J (y t)) (y t) (y t)
  have du : HasDerivAt u (K (J v) h h+K (J h) v h+K (J h) h v) 0 := by
    simpa only [u,Function.comp_apply,hy₀] using hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hy) hy hy
  let s := fun t ↦ ⟪K (J (q t)) (y t) (y t),y t⟫_ℝ
  have ds := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dq) hy hy).inner ℝ hy
  have dt := dq.inner ℝ du
  have dh := (ds.const_mul 5).sub (dt.const_mul 2)
  have he : HasDerivAt (fun t ↦ 5*s t-2*⟪q t,u t⟫_ℝ) 0 0 := by
    have hz (t : ℝ) : 5*s t-2*⟪q t,u t⟫_ℝ =0 := by
      rw [← contract_obstruction,hQ,inner_zero_left]
    simp_rw [hz]; exact hasDerivAt_const _ _
  have eq := dh.unique he
  simp only [Function.comp_apply,q,u,hy₀,K_smul_coeff,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    K_symm (J (K c h h)) h v,K_symm (J h) h v,triangle] at eq
  linarith only [eq]

def doubleShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (2:ℝ) • K c h v+a • v
def tenShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (10:ℝ) • K c h v-(2*a) • v
def elevenShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (11*a) • v-(4:ℝ) • K c h v

def spatialSlice (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) →L[ℝ] (Space d) :=
  ((ContinuousLinearMap.apply ℝ (Space d) h).comp ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) h).comp (cubicSubspace d).subtypeL)).comp J

def transport (c : (Cubic d)) (h : (Space d)) (a : ℝ) (l : (Space d)) := tenShift c h a (doubleShift c h a l)

def correction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) (a : ℝ) (l : (Space d)) :=
  let v := doubleShift c h a l
  let w := elevenShift c h a l
  (spatialSlice J h).adjoint ((5:ℝ) • w-(15:ℝ) • v)-(4:ℝ) • K (J h) h w+
    (2:ℝ) • K (J v) h h+(4:ℝ) • K (J h) h v

private theorem vector_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (h : (Space d)) (a : ℝ) (δ : (Space d)) (hk : K c h h=a • h+δ)
    (hQ : obstruction c J h=0) :
    doubleShift c h a (K (J h) h h)= -(5:ℝ) • K (J δ) h h+(4:ℝ) • K (J h) h δ := by
  unfold obstruction at hQ
  rw [hk] at hQ
  simp only [map_add,map_smul,K_add_coeff,K_smul_coeff,K_add_right,K_smul_right] at hQ
  dsimp only [doubleShift]
  linear_combination (norm := module) hQ

private theorem scalar_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (h v : (Space d)) (a : ℝ) (δ : (Space d)) (hk : K c h h=a • h+δ)
    (hQ : ∀ w, obstruction c J w=0) :
    ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ +⟪elevenShift c h a v,K (J h) h h⟫_ℝ +
      15*⟪K (J δ) h h,v⟫_ℝ -2*⟪δ,K (J v) h h⟫_ℝ -4*⟪δ,K (J h) h v⟫_ℝ =0 := by
  have e := quartic_test hQ h v
  rw [hk] at e
  simp only [map_add,map_smul,K_add_coeff,K_smul_coeff,inner_add_left,real_inner_smul_left] at e
  have hp : ⟪h,K (J h) v h⟫_ℝ =⟪v,K (J h) h h⟫_ℝ := by
    calc
      _ = ⟪K (J h) v h,h⟫_ℝ := real_inner_comm _ _
      _ = ⟪K (J h) h h,v⟫_ℝ := triangle _ _ _
      _ = _ := real_inner_comm _ _
  rw [hp,real_inner_comm (K (J v) h h) h,real_inner_comm v (K (J h) h h)] at e
  simp only [tenShift,elevenShift,map_sub,map_smul,K_sub_coeff,K_smul_coeff,inner_sub_left,real_inner_smul_left,
    K_symm (J h) h v]
  linarith only [e]

theorem transport_identity {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hQ : ∀ w, obstruction c J w=0) (h : (Space d)) (a : ℝ) (l : (Space d)) :
    ⟪K (J (transport c h a l)) h h,h⟫_ℝ =⟪K c h h-a • h,correction c J h a l⟫_ℝ := by
  let δ := K c h h-a • h
  let v := doubleShift c h a l
  let w := elevenShift c h a l
  have hk : K c h h=a • h+δ := by dsimp only [δ]; abel
  have r₁ := vector_row h a δ hk (hQ h)
  have r₂ := scalar_row h v a δ hk hQ
  have he (z : (Space d)) : ⟪elevenShift c h a v,z⟫_ℝ =⟪w,doubleShift c h a z⟫_ℝ := by
    dsimp only [v,w,elevenShift,doubleShift]
    simp only [K_add_right,K_smul_right,inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    simp only [K_selfAdjoint c h]
    ring
  rw [he,r₁] at r₂
  change ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ =⟪δ,(spatialSlice J h).adjoint ((5:ℝ) • w-(15:ℝ) • v)-(4:ℝ) • K (J h) h w+
    (2:ℝ) • K (J v) h h+(4:ℝ) • K (J h) h v⟫_ℝ
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right] at r₂ ⊢
  change ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ =5*⟪K (J δ) h h,w⟫_ℝ -15*⟪K (J δ) h h,v⟫_ℝ -
    4*⟪δ,K (J h) h w⟫_ℝ +2*⟪δ,K (J v) h h⟫_ℝ +4*⟪δ,K (J h) h v⟫_ℝ
  rw [← K_selfAdjoint (J h) h δ w,real_inner_comm w (K (J h) h δ),real_inner_comm w (K (J δ) h h)]
  linarith only [r₂]

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

private theorem smooth_K {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y} {c : Y → (Cubic d)} {h u : Y → (Space d)}
    (hc : ContDiffOn ℝ ∞ c W) (hh : ContDiffOn ℝ ∞ h W) (hu : ContDiffOn ℝ ∞ u W) :
    ContDiffOn ℝ ∞ (fun q ↦ K (c q) (h q) (u q)) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) inc
  have hs := ContDiff.comp_contDiffOn («E» := Y) (F := (Cubic d)) (G := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) hi hc
  exact (hs.clm_apply hh).clm_apply hu

private theorem smooth_spatialSlice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y}
    {J : Y → ((Space d) →L[ℝ] (Cubic d))} {h : Y → (Space d)} (hj : ContDiffOn ℝ ∞ J W) (hh : ContDiffOn ℝ ∞ h W) :
    ContDiffOn ℝ ∞ (fun q ↦ spatialSlice (J q) (h q)) W := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let F := fun (i : Fin d) (q : Y) ↦ (innerSL ℝ (B i)).smulRight (K (J q (B i)) (h q) (h q))
  have hs (i : Fin d) : ContDiffOn ℝ ∞ (F i) W := contDiffOn_const.smulRight (smooth_K (hj.clm_apply contDiffOn_const) hh hh)
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ hs i)).congr
  intro q _
  apply ContinuousLinearMap.ext
  intro v
  let A := spatialSlice (J q) (h q)
  change A v=(∑ i, F i q) v
  calc
    A v = ∑ i, ⟪B i,v⟫_ℝ • A (B i) := by
      conv_lhs => rw [← B.sum_repr' v]
      simp only [map_sum,map_smul]
    _ = _ := by simp only [F,sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]; rfl

def phaseVector (C : (Space d) → (Cubic d)) (l : (Space d)) (q : (Space d) × (Space d)) : (Space d) × (Space d) :=
  let c := C q.1
  let h := q.2
  let a := directionProfile h c
  let g := correction c (fderiv ℝ C q.1) h a l
  (transport c h a l, (-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h))

theorem smooth_phaseVector {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (l : (Space d)) :
    ContDiffOn ℝ ∞ (phaseVector C l) (Ω ×ˢ (univ : Set (Space d))) := by
  let D := Ω ×ˢ (univ : Set (Space d))
  let c := fun q : (Space d) × (Space d) ↦ C q.1
  let h := (Prod.snd : (Space d) × (Space d) → (Space d))
  let a := fun q : (Space d) × (Space d) ↦ directionProfile (h q) (c q)
  let J := fun q : (Space d) × (Space d) ↦ fderiv ℝ C q.1
  have hp : MapsTo (Prod.fst : (Space d) × (Space d) → (Space d)) D Ω := fun _ H ↦ H.1
  have hc : ContDiffOn ℝ ∞ c D := hC.comp contDiffOn_fst hp
  have hh : ContDiffOn ℝ ∞ h D := contDiffOn_snd
  have hj : ContDiffOn ℝ ∞ J D := (hC.fderiv_of_isOpen hΩ (by simp)).comp contDiffOn_fst hp
  have ha : ContDiffOn ℝ ∞ a D := by simp only [a,directionProfile_apply]; exact (smooth_K hc hh hh).inner ℝ hh
  let v := fun q ↦ doubleShift (c q) (h q) (a q) l
  let w := fun q ↦ elevenShift (c q) (h q) (a q) l
  have hb := smooth_K hc hh (contDiffOn_const (c := l))
  have hv : ContDiffOn ℝ ∞ v D := ((contDiffOn_const (c := (2:ℝ))).smul hb).add (ha.smul contDiffOn_const)
  have hw : ContDiffOn ℝ ∞ w D := (((contDiffOn_const (c := (11:ℝ))).mul ha).smul contDiffOn_const).sub ((contDiffOn_const (c := (4:ℝ))).smul hb)
  have hx : ContDiffOn ℝ ∞ (fun q ↦ transport (c q) (h q) (a q) l) D :=
    ((contDiffOn_const (c := (10:ℝ))).smul (smooth_K hc hh hv)).sub (((contDiffOn_const (c := (2:ℝ))).mul ha).smul hv)
  let g := fun q ↦ correction (c q) (J q) (h q) (a q) l
  have hadj : ContDiffOn ℝ ∞ (fun q ↦ (spatialSlice (J q) (h q)).adjoint) D :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) («E» := (Space d)) (F := (Space d))).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn (smooth_spatialSlice hj hh)
  have hg : ContDiffOn ℝ ∞ g D := (((hadj.clm_apply (((contDiffOn_const (c := (5:ℝ))).smul hw).sub ((contDiffOn_const (c := (15:ℝ))).smul hv))).sub
    ((contDiffOn_const (c := (4:ℝ))).smul (smooth_K (hj.clm_apply hh) hh hw))).add
    ((contDiffOn_const (c := (2:ℝ))).smul (smooth_K (hj.clm_apply hv) hh hh))).add
    ((contDiffOn_const (c := (4:ℝ))).smul (smooth_K (hj.clm_apply hh) hh hv))
  exact hx.prodMk ((contDiffOn_const (c := (-1/3:ℝ))).smul (((hh.inner ℝ hh).smul hg).sub ((hh.inner ℝ hg).smul hh)))

theorem tangent (C : (Space d) → (Cubic d)) (l : (Space d)) (q : (Space d) × (Space d)) : ⟪q.2,(phaseVector C l q).2⟫_ℝ =0 := by
  dsimp only [phaseVector]
  simp only [real_inner_smul_right,inner_sub_right]
  ring

theorem profile_rate {C : (Space d) → (Cubic d)} (l : (Space d)) (q : (Space d) × (Space d)) (hu : ‖q.2‖=1)
    (hQ : ∀ w, obstruction (C q.1) (fderiv ℝ C q.1) w=0) :
    let v := phaseVector C l q
    directionProfile q.2 (fderiv ℝ C q.1 v.1)+3*⟪v.2,K (C q.1) q.2 q.2⟫_ℝ =0 := by
  let h := q.2
  let c := C q.1
  let a := directionProfile h c
  let g := correction c (fderiv ℝ C q.1) h a l
  have he := transport_identity hQ h a l
  dsimp only
  rw [directionProfile_apply]
  change ⟪K (fderiv ℝ C q.1 (transport c h a l)) h h,h⟫_ℝ +3*⟪(-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h),K c h h⟫_ℝ =0
  rw [he]
  change ⟪K c h h-a • h,g⟫_ℝ +3*⟪(-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h),K c h h⟫_ℝ =0
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,show ‖h‖=1 from hu,one_pow,one_mul]
  rw [real_inner_comm (K c h h) g,real_inner_comm (K c h h) h]
  dsimp only [a]
  rw [directionProfile_apply]
  ring

theorem correction_of_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {h : (Space d)} (hJ : J h=0) (hh : ∀ v, K (J v) h h=0) (a : ℝ) (l : (Space d)) :
    correction c J h a l=0 := by
  have he : spatialSlice J h=0 := by ext v : 1; exact hh v
  have h₀ (v : (Space d)) : K (0:(Cubic d)) h v=0 := rfl
  simp only [correction,he,map_zero,hJ,hh,h₀,zero_apply,smul_zero,sub_self,zero_add]

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}
theorem hasDerivAt_first_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt s h

theorem hasDerivAt_second_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt s h

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

theorem hasDerivAt_profile {c : ℝ → (Cubic d)} {h : ℝ → (Space d)} {t : ℝ} {b : (Cubic d)} {v : (Space d)}
    (hc : HasDerivAt c b t) (hh : HasDerivAt h v t) : HasDerivAt (fun s ↦ directionProfile (h s) (c s))
      (directionProfile (h t) b+3*⟪v,K (c t) (h t) (h t)⟫_ℝ) t := by
  simp only [directionProfile_apply]
  convert! (hasDerivAt_K hc hh hh).inner ℝ hh using 1
  simp only [inner_add_left,K_symm (c t) v (h t),K_selfAdjoint (c t) (h t) v (h t)]
  linarith only [real_inner_comm (K (c t) (h t) (h t)) v]

theorem phase_invariants {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : QuarticOn Ω C)
    (l : (Space d)) {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I) (h₀ : 0 ∈ I) {γ : ℝ → (Space d) × (Space d)}
    (hdom : ∀ t ∈ I, (γ t).1 ∈ Ω) (hd : ∀ s ∈ I, HasDerivAt γ (phaseVector C l (γ s)) s)
    (hu : ‖(γ 0).2‖=1) : ∀ s ∈ I, ‖(γ s).2‖=1 ∧ directionProfile (γ s).2 (C (γ s).1)=directionProfile (γ 0).2 (C (γ 0).1) := by
  let x := fun t ↦ (γ t).1
  let e := fun t ↦ (γ t).2
  let b := fun t ↦ phaseVector C l (γ t)
  have dx (t : ℝ) (ht : t ∈ I) : HasDerivAt x (b t).1 t := hasDerivAt_first_projection (hd t ht)
  have de (t : ℝ) (ht : t ∈ I) : HasDerivAt e (b t).2 t := hasDerivAt_second_projection (hd t ht)
  have dnorm (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s ↦ ⟪e s,e s⟫_ℝ) 0 t := by
    convert! (de t ht).inner ℝ (de t ht) using 1
    have hz : ⟪e t,(b t).2⟫_ℝ =0 := tangent C l (γ t)
    linarith only [hz,real_inner_comm (e t) (b t).2]
  have un (t : ℝ) (ht : t ∈ I) : ‖e t‖=1 := by
    have H := hI.is_const_of_deriv_eq_zero hconn (fun u h ↦ (dnorm u h).differentiableAt.differentiableWithinAt)
      (fun {u} h ↦ (dnorm u h).deriv) ht h₀
    simp only [real_inner_self_eq_norm_sq,show ‖e 0‖=1 from hu,one_pow] at H
    nlinarith [norm_nonneg (e t)]
  have dv (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s ↦ directionProfile (e s) (C (x s))) 0 t := by
    have dc := ((hC.contDiffAt (hΩ.mem_nhds (hdom t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    have h := hasDerivAt_profile dc (de t ht)
    exact (profile_rate l (γ t) (un t ht) (hQ (hdom t ht))) ▸ h
  exact fun t ht ↦ ⟨un t ht,hI.is_const_of_deriv_eq_zero hconn (fun u h ↦ (dv u h).differentiableAt.differentiableWithinAt)
    (fun {u} h ↦ (dv u h).deriv) ht h₀⟩

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem active_profile_stationary {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (ha : ∀ q ∈ Ω, amplitude (C q)=a) {p z : (Space d)} (hp : p ∈ Ω) (hu : ‖z‖=1) (hz : directionProfile z (C p)=a) (l : (Space d)) :
    directionProfile z (fderiv ℝ C p l)=0 := by
  have hb : z ∈ closedBall 0 1 := by simp [mem_closedBall,dist_zero_right,hu]
  have hm : IsLocalMax (directionProfile z ∘ C) p := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    change directionProfile z (C q)≤ directionProfile z (C p)
    rw [hz,← ha q hq]
    exact directionProfile_le_amplitude hb _
  have hd := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have he := hm.hasFDerivAt_eq_zero ((directionProfile z).hasFDerivAt.comp p hd)
  exact congrArg (fun L : (Space d) →L[ℝ] ℝ ↦ L l) he

theorem extremal_liftStep_zero {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hQ : QuarticOn Ω C) (ha : a≠0) (hamp : ∀ q ∈ Ω, amplitude (C q)=|a|) {p z : (Space d)}
    (hp : p ∈ Ω) (hu : ‖z‖=1) (hz : K (C p) z z=a • z) : liftStep a (fderiv ℝ C p) z=0 := by
  let J := fderiv ℝ C p
  let u := K (J z) z z
  have heval : directionProfile z (C p)=a := by rw [directionProfile_apply,hz,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]; ring
  have hneg (c : (Cubic d)) : directionProfile (-z) c= -directionProfile z c := by simp [directionProfile_apply,K]
  have hj : directionProfile z (J u)=0 := by
    by_cases hpos : 0≤ a
    · exact active_profile_stationary hΩ hC hamp hp hu (heval.trans (abs_of_nonneg hpos).symm) u
    · have he : directionProfile (-z) (C p)=|a| := by rw [hneg,heval,abs_of_neg (lt_of_not_ge hpos)]
      have H := active_profile_stationary hΩ hC hamp hp (by simpa only [norm_neg] using hu : ‖-z‖=1) he u
      rw [hneg,neg_eq_zero] at H
      exact H
  rw [directionProfile_apply] at hj
  have h := critical_axis_source ha hz (hQ hp)
  change 7*⟪K (J u) z z,z⟫_ℝ =13*⟪u,u⟫_ℝ at h
  rw [hj,real_inner_self_eq_norm_sq] at h
  have hzero : ‖u‖=0 := by nlinarith
  change (2*a)⁻¹ • u=0
  rw [norm_eq_zero.mp hzero,smul_zero]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def smoothCoefficients (W : Set X) : Subring (X → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f W}
  add_mem' := fun hf hg ↦ ContDiffOn.add hf hg
  zero_mem' := contDiffOn_const
  neg_mem' := fun hf ↦ ContDiffOn.neg hf
  mul_mem' := fun hf hg ↦ ContDiffOn.mul hf hg
  one_mem' := contDiffOn_const

abbrev SmoothCoefficient (W : Set X) : Type _ := smoothCoefficients W

namespace SmoothPolynomial
variable {W : Set X} {n : ℕ}

def evaluateCoefficient (x : X) : (SmoothCoefficient W) →+* ℝ :=
  (Pi.evalRingHom (fun _ : X ↦ ℝ) x).comp (smoothCoefficients W).subtype

def specialize (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) : MvPolynomial (Fin n) ℝ := MvPolynomial.map (evaluateCoefficient x) f

@[simp] theorem specialize_pderiv (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (i : Fin n) (x : X) :
    specialize (MvPolynomial.pderiv i f) x=MvPolynomial.pderiv i (specialize f x) := by
  exact MvPolynomial.pderiv_map.symm

end SmoothPolynomial
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem contDiffOn_cubic_entry {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (u v w : (Space d)) :
    ContDiffOn ℝ ∞ (fun p ↦ ⟪K (C p) u v,w⟫_ℝ) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) W := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hc
  exact ((hi.clm_apply contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

def cubicCoordinate {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (i j k : Fin d) :
    SmoothCoefficient W := ⟨_,contDiffOn_cubic_entry hc ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) k)⟩

theorem expand_cubic (c : (Cubic d)) (v : (Space d)) :
    ⟪K c v v,v⟫_ℝ = ∑ i, ∑ j, ∑ k, ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ * v i * v j * v k := by
  have hv : ∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i=v := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have flip (i j k : Fin d) : ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by
    rw [K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),K_selfAdjoint,real_inner_comm,K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) i)]
  calc
    _ = ⟪K c (∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i) (∑ j, v j • (EuclideanSpace.basisFun (Fin d) ℝ) j),∑ k, v k • (EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by rw [hv]
    _ = _ := by
      simp only [K,map_sum,map_smul,sum_apply,smul_apply,
        sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
      simp only [mul_comm,mul_left_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [show ⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ from flip i j k]

end EuclideanMidpointRigidity

end
end

section

open Set Topology
namespace EuclideanMidpointRigidity

theorem exists_subpatch_of_locallyClosed_cover {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {W : Set X} (hW : IsOpen W) (hn : W.Nonempty)
    (T : ι → Set X) (hT : ∀ i, IsLocallyClosed (T i)) (hcover : W ⊆ ⋃ i, T i) :
    ∃ (i : ι) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ V ⊆ T i := by
  let _ : BaireSpace W := hW.baireSpace
  let _ : Nonempty W := hn.to_subtype
  let F := fun i ↦ ((↑) : W → X) ⁻¹' closure (T i)
  have hF (i : ι) : IsClosed (F i) := isClosed_closure.preimage continuous_subtype_val
  have hc : ⋃ i, F i=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨i,subset_closure hi⟩
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed hF hc
  let U := ((↑) : W → X) '' interior (F i)
  have hU : IsOpen U := hW.isOpenMap_subtype_val _ isOpen_interior
  have hUW : U ⊆ W := by rintro x ⟨w,_,rfl⟩; exact w.property
  have hUF : U ⊆ closure (T i) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (show w ∈ F i from interior_subset hw)
  obtain ⟨x,hx⟩ := hi.image ((↑) : W → X)
  obtain ⟨y,hy,ht⟩ := mem_closure_iff.mp (hUF hx) U hU hx
  refine ⟨i,U ∩ coborder (T i),hU.inter (hT i).isOpen_coborder,
    ⟨y,hy,subset_coborder ht⟩,fun _ h ↦ hUW h.1,?_⟩
  intro w hw
  by_contra hn
  exact hw.2 ⟨hUF hw.1, hn⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Polynomial
open scoped ContDiff
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

def fiber (P : Polynomial (SmoothCoefficient W)) (x : E) : Polynomial ℝ := P.map (evaluateCoefficient x)

theorem smooth_fiber_eval (P : Polynomial (SmoothCoefficient W)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ (fiber P q.1).eval q.2) (W ×ˢ univ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [fiber,Polynomial.map_add,Polynomial.eval_add] using hP.add hQ
  | monomial j a =>
    simp only [fiber,Polynomial.map_monomial,Polynomial.eval_monomial]
    have proj : MapsTo (Prod.fst : E × ℝ → E) (W ×ˢ univ) W := fun _ h ↦ h.1
    exact (a.property.comp contDiffOn_fst proj).mul (contDiffOn_snd.pow j)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
variable {W : Set E}

structure ScalarChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen_domain : IsOpen domain
  val : E → ℝ
  smooth : ContDiffOn ℝ ∞ val domain

private theorem scalar_invertible {a : ℝ} (ha : a≠0) : (ContinuousLinearMap.toSpanSingleton ℝ a).IsInvertible := by
  let f := ContinuousLinearMap.toSpanSingleton ℝ a
  have hb : Function.Bijective f.toLinearMap := by
    constructor
    · intro x y h
      change x*a=y*a at h
      exact mul_right_cancel₀ ha h
    · intro y
      exact ⟨y/a,by change y/a*a=y; field_simp⟩
  refine ⟨(LinearEquiv.ofBijective f.toLinearMap hb).toContinuousLinearEquiv,?_⟩
  ext
  rfl

theorem countable_simple_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, ∀ z : ℝ,
      (fiber P x).eval z=0 → (fiber P x).derivative.eval z≠0 →
      ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  let f := fun v : E × ℝ ↦ (fiber P v.1).eval v.2
  let df := fun v : E × ℝ ↦ (fiber P v.1).derivative.eval v.2
  let O := (W ×ˢ (univ : Set ℝ)) ∩ df ⁻¹' ({0}ᶜ : Set ℝ)
  have hdf : ContinuousOn df (W ×ˢ univ) := by
    simpa only [df,fiber,Polynomial.derivative_map] using (smooth_fiber_eval P.derivative).continuousOn
  have hO : IsOpen O := hdf.isOpen_inter_preimage (hW.prod isOpen_univ) isClosed_singleton.isOpen_compl
  have hf : ContDiffOn ℝ ∞ f O := (smooth_fiber_eval P).mono inter_subset_left
  have hinv (v : E × ℝ) (hv : v ∈ O) : (fderiv ℝ f v ∘L .inr ℝ E ℝ).IsInvertible := by
    have hl := ((hf.contDiffAt (hO.mem_nhds hv)).differentiableAt (by decide)).hasFDerivAt
    have hcomp := hl.comp v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((fiber P v.1).hasDerivAt v.2).hasFDerivAt
    have he : (fderiv ℝ f v ∘L .inr ℝ E ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (df v) := hcomp.unique hd
    rw [he]
    exact scalar_invertible hv.2
  let T := {v : E × ℝ | v ∈ O ∧ f v=0}
  have charts (v : T) : ∃ (D : Set (E × ℝ)) (s : ScalarChart E), IsOpen D ∧ v.val ∈ D ∧
      ∀ y ∈ D, y.1 ∈ s.domain ∧ (f y=0 → s.val y.1=y.2) := by
    obtain ⟨V,D,s,hV,hD,hvD,hs,_,hgraph⟩ := smooth_implicit_patch hO hf hinv v.property.1
    refine ⟨D,⟨V,hV,s,hs⟩,hD,hvD,?_⟩
    intro y hy
    exact ⟨(hgraph y hy).1,fun h ↦ (hgraph y hy).2 (h.trans v.property.2.symm)⟩
  choose D s hD hbase hgraph using charts
  obtain ⟨I,hI,he⟩ := eq_open_union_countable D hD
  refine ⟨s '' I,hI.image s,?_⟩
  intro x hx z hz hd
  have hT : (x,z) ∈ T := ⟨⟨⟨hx,trivial⟩,hd⟩,hz⟩
  have hmem : (x,z) ∈ ⋃ i ∈ I, D i := he ▸ mem_iUnion.mpr ⟨⟨(x,z),hT⟩,hbase _⟩
  obtain ⟨i,hmem⟩ := mem_iUnion.mp hmem
  obtain ⟨hi,hy⟩ := mem_iUnion.mp hmem
  exact ⟨s i,mem_image_of_mem s hi,(hgraph i _ hy).1,(hgraph i _ hy).2 hz⟩

private theorem exists_simple_derived_root {P : Polynomial ℝ} (hP : P≠0) {z : ℝ} (hz : P.eval z=0) :
    ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z=0 ∧
      ((Polynomial.derivative^[j]) P).derivative.eval z≠0 := by
  classical
  have hex : ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z≠0 := by
    refine ⟨P.natDegree,?_⟩
    rw [← Polynomial.factorial_smul_hasseDeriv,LinearMap.smul_apply,Polynomial.hasseDeriv_natDegree_eq_C]
    simp [Polynomial.leadingCoeff_ne_zero.mpr hP,Nat.factorial_ne_zero]
  have hn := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he,Function.iterate_zero_apply] at hn
    exact hn hz
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j,?_,?_⟩
  · by_contra h
    exact Nat.find_min hex (by omega : j< Nat.find hex) h
  · simpa only [hj,Function.iterate_succ_apply'] using hn

theorem countable_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, fiber P x≠0 → ∀ z : ℝ,
      (fiber P x).eval z=0 → ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  choose S hS hcover using fun j : ℕ ↦ countable_simple_root_charts ((Polynomial.derivative^[j]) P) hW
  refine ⟨⋃ j, S j,countable_iUnion hS,?_⟩
  intro x hx hP z hz
  obtain ⟨j,h₀,h₁⟩ := exists_simple_derived_root hP hz
  have he : fiber ((Polynomial.derivative^[j]) P) x=(Polynomial.derivative^[j]) (fiber P x) :=
    (Polynomial.iterate_derivative_map P (evaluateCoefficient x) j).symm
  obtain ⟨s,hs,hxD,hv⟩ := hcover j x hx z (he ▸ h₀) (he ▸ h₁)
  exact ⟨s,mem_iUnion.mpr ⟨j,hs⟩,hxD,hv⟩

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def radialObjective (c : (Cubic d)) (z : (Space d)) : ℝ := directionProfile z c-‖z‖^4

theorem directionProfile_smul (c : (Cubic d)) (s : ℝ) (e : (Space d)) :
    directionProfile (s • e) c=s^3*directionProfile e c := by
  simp only [directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem directionProfile_le_radial (c : (Cubic d)) (v : (Space d)) :
    directionProfile v c ≤ amplitude c*‖v‖^3 := by
  have h := cubic_diagonal_norm_bound c (amplitude c) (amplitude_nonneg c) (by
    intro w hw
    rw [← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hw]) c) v
  rw [directionProfile_apply]
  calc
    _ ≤ ‖K c v v‖*‖v‖ := real_inner_le_norm _ _
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

theorem continuous_radialObjective (c : (Cubic d)) : Continuous (radialObjective c) :=
  (continuous_directionProfile.comp (Continuous.prodMk_right c)).sub (continuous_norm.pow _)

theorem normalized_radial_max {c : (Cubic d)} (ha : 0< amplitude c) {z : (Space d)}
    (hm : ∀ v, radialObjective c v ≤ radialObjective c z) :
    z≠0 ∧ ‖‖z‖⁻¹ • z‖=1 ∧ directionProfile (‖z‖⁻¹ • z) c=amplitude c := by
  obtain ⟨e,hu,he⟩ := exists_unit_max_of_pos ha
  have hs (r : ℝ) (hr : 0≤ r) :
      radialObjective c (r • e)=r^3*amplitude c-r^4 := by
    simp [radialObjective,directionProfile_smul,he,norm_smul,abs_of_nonneg hr,hu]
  have h₀ : z≠0 := by
    rintro rfl
    have h := hm ((amplitude c / 2) • e)
    rw [hs _ (by positivity)] at h
    have hz : radialObjective c 0=0 := by simp [radialObjective,directionProfile_apply,K]
    rw [hz] at h
    nlinarith only [h,pow_pos ha 4]
  have hn := norm_pos_iff.mpr h₀
  have hu' : ‖‖z‖⁻¹ • z‖=1 := by simp [norm_smul,hn.ne']
  refine ⟨h₀,hu',?_⟩
  have h := hm (‖z‖ • e)
  rw [hs _ hn.le] at h
  have he' : directionProfile z c=amplitude c*‖z‖^3 := by
    apply le_antisymm (directionProfile_le_radial c z)
    dsimp only [radialObjective] at h
    rw [mul_comm (amplitude c)]
    linarith only [h]
  rw [directionProfile_smul,he']
  field_simp

theorem radial_perturbation_limit (c : (Cubic d)) (L : (Space d) → ℝ) (hL : Continuous L)
    (hpos : ∀ z, 0≤ L z) (hzero : L 0=0) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j v, radialObjective c v-t j*L v ≤ radialObjective c (z j)-t j*L (z j)) ∧
      ∀ v, radialObjective c v ≤ radialObjective c w := by
  let s : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0< s j := by dsimp [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := closedBall (0:(Space d)) (amplitude c+1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have h₀ : (0:(Space d)) ∈ B := mem_closedBall_self (by linarith [amplitude_nonneg c])
  let P := fun j z ↦ radialObjective c z-s j*L z
  have hex (j : ℕ) : ∃ z ∈ B, ∀ v, P j v ≤ P j z := by
    have hc : Continuous (P j) := (continuous_radialObjective c).sub (continuous_const.mul hL)
    obtain ⟨z,hz,hm⟩ := hB.exists_isMaxOn ⟨0,h₀⟩ hc.continuousOn
    refine ⟨z,hz,fun v ↦ ?_⟩
    by_cases hv : v ∈ B
    · exact isMaxOn_iff.mp hm v hv
    · apply le_trans _ (isMaxOn_iff.mp hm 0 h₀)
      have hnorm : amplitude c+1<‖v‖ := by simpa [B,mem_closedBall,dist_zero_right] using hv
      have hdiff : 0≤‖v‖-amplitude c := by linarith
      have hpow : 0≤‖v‖^3 := by positivity
      have hpr := directionProfile_le_radial c v
      have hz₀ : P j 0=0 := by simp [P,radialObjective,directionProfile_apply,K,hzero]
      rw [hz₀]
      dsimp only [P,radialObjective]
      nlinarith only [mul_nonneg hdiff hpow,hpr,mul_nonneg (hs j).le (hpos v)]
  choose u hu hmax using hex
  obtain ⟨w,_,φ,hφ,hlim⟩ := hB.tendsto_subseq hu
  have ht := hst.comp hφ.tendsto_atTop
  refine ⟨w,s ∘ φ,u ∘ φ,ht,fun j ↦ hs _,hlim,fun j v ↦ hmax _ _,?_⟩
  intro v
  have hleft := (tendsto_const_nhds (x := radialObjective c v)).sub (ht.mul_const (L v))
  have hright := ((continuous_radialObjective c).continuousAt.tendsto.comp hlim).sub
    (ht.mul (hL.continuousAt.tendsto.comp hlim))
  simpa only [zero_mul,sub_zero] using le_of_tendsto_of_tendsto' hleft hright (fun j ↦ hmax (φ j) v)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
variable {n : ℕ}

def coordinateStep (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (j : Fin n) : ℝ :=
  z j+t*(if j=i then 1 else 0)

@[simp] theorem coordinateStep_zero (z : Fin n → ℝ) (i : Fin n) : coordinateStep z i 0=z := by
  funext j
  simp [coordinateStep]

theorem hasDerivAt_coordinateStep (z : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t ↦ coordinateStep z i t j) (if j=i then 1 else 0) 0 := by
  simpa [coordinateStep] using (((hasDerivAt_id (0:ℝ)).mul_const (if j=i then (1:ℝ) else 0)).const_add (z j))

theorem hasDerivAt_eval_coordinate (f : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (coordinateStep z i t) f)
      (MvPolynomial.eval z (MvPolynomial.pderiv i f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add f g hf hg =>
    simpa only [map_add] using hf.fun_add hg
  | mul_X f j hf =>
    have h := hf.fun_mul (hasDerivAt_coordinateStep z i j)
    by_cases hij : j=i
    · subst j
      simpa [MvPolynomial.pderiv_mul,mul_comm,add_comm] using h
    · simpa [MvPolynomial.pderiv_mul,hij,coordinateStep,mul_comm] using h

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

def radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W) :
    MvPolynomial (Fin d) (SmoothCoefficient W) :=
  (∑ i, ∑ j, ∑ k, MvPolynomial.C (cubicCoordinate hC i j k) *
    MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) -
    (∑ i : Fin d, MvPolynomial.X i^2)^2

theorem eval_radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (z : Fin d → ℝ) :
    MvPolynomial.eval z (specialize (radialPolynomial hC) p) =
      radialObjective (C p) (WithLp.toLp 2 z) := by
  rw [radialObjective,directionProfile_apply,expand_cubic,
    show ‖(WithLp.toLp 2 z : (Space d))‖^4=(‖(WithLp.toLp 2 z : (Space d))‖^2)^2 by ring,
    EuclideanSpace.real_norm_sq_eq]
  simp [radialPolynomial,specialize,cubicCoordinate,evaluateCoefficient]

def evenPenalty (b : ℕ) (z : Fin d → ℝ) : ℝ :=
  (∑ j, z j^(2*b+2))/(2*(b:ℝ)+2)

theorem evenPenalty_nonneg (b : ℕ) (z : Fin d → ℝ) : 0≤ evenPenalty b z := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro j _
  rw [show 2*b+2=2*(b+1) by omega,pow_mul]
  positivity

theorem hasDerivAt_evenPenalty (b : ℕ) (z : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ evenPenalty b (coordinateStep z i s)) (z i^(2*b+1)) 0 := by
  have h (j : Fin d) := (hasDerivAt_coordinateStep z i j).fun_pow (2*b+2)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)).div_const (2*(b:ℝ)+2)
  change HasDerivAt (fun s ↦ (∑ j : Fin d, (coordinateStep z i s j)^(2*b+2)) /
    (2*(b:ℝ)+2)) (z i^(2*b+1)) 0
  have hden : 2*(b:ℝ)+2 ≠ 0 := by positivity
  apply hd.congr_deriv
  simp [coordinateStep_zero, mul_ite, show 2*b+2-1=2*b+1 by omega]
    <;> field_simp [hden] <;> ring

theorem critical_radial_perturbation {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) (t : ℝ) {z : (Space d)} (hm : ∀ v : (Space d),
      radialObjective (C p) v-t*evenPenalty b v.ofLp ≤ radialObjective (C p) z-t*evenPenalty b z.ofLp)
    (i : Fin d) :
    t*z i^(2*b+1)=(MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) z.ofLp := by
  let f := specialize (radialPolynomial hC) p
  let g := fun s ↦ MvPolynomial.eval (coordinateStep z.ofLp i s) f-t*evenPenalty b (coordinateStep z.ofLp i s)
  have hg : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro s
    change g s≤ g 0
    simpa only [g,f,eval_radialPolynomial,coordinateStep_zero,WithLp.toLp_ofLp] using
      hm (WithLp.toLp 2 (coordinateStep z.ofLp i s))
  have hd := (hasDerivAt_eval_coordinate f z.ofLp i).fun_sub ((hasDerivAt_evenPenalty b z.ofLp i).const_mul t)
  have he := hg.hasDerivAt_eq_zero hd
  rw [MvPolynomial.eval₂_eq_eval_map]
  change _=MvPolynomial.eval z.ofLp (specialize (MvPolynomial.pderiv i (radialPolynomial hC)) p)
  rw [specialize_pderiv]
  exact (sub_eq_zero.mp he).symm

theorem polynomial_perturbation_limit {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j i, t j*(z j i)^(2*b+1) =
        (MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) (z j).ofLp) ∧
      ∀ v, radialObjective (C p) v≤ radialObjective (C p) w := by
  let L := fun z : (Space d) ↦ evenPenalty b z.ofLp
  have hL : Continuous L := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow _
  have h₀ : L 0=0 := by simp [L,evenPenalty]
  obtain ⟨w,t,z,ht,hpos,hz,hm,hmax⟩ := radial_perturbation_limit (C p) L hL (fun z ↦ evenPenalty_nonneg b _) h₀
  exact ⟨w,t,z,ht,hpos,hz,fun j i ↦ critical_radial_perturbation hC p b (t j) (hm j) i,hmax⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

def scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R)) :
    Polynomial (Polynomial R) :=
  H.eval₂ (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))
    (Polynomial.X * Polynomial.C Polynomial.X)

theorem eval_scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R))
    (φ : R →+* ℝ) (t z : ℝ) :
    (scaledCoordinates H).eval₂ (Polynomial.eval₂RingHom φ z) t =
      H.eval₂ (Polynomial.eval₂RingHom φ t) (t*z) := by
  have hc : (Polynomial.eval₂RingHom φ z).comp Polynomial.C = φ := by ext x; simp
  induction H using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [scaledCoordinates,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | monomial k a =>
    simp [scaledCoordinates,Polynomial.eval₂_monomial,Polynomial.eval₂_map,hc,
      Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.coe_eval₂RingHom] <;> left <;> ring

theorem scaledCoordinates_has_coefficient {R : Type*} [CommRing R] {H : Polynomial (Polynomial R)}
    (hm : H.Monic) (φ : R →+* ℝ) :
    ∃ j, ((scaledCoordinates H).coeff j).map φ≠0 := by
  classical
  by_contra h
  push Not at h
  let M := H.map (Polynomial.eval₂RingHom φ (1:ℝ))
  have hM : M=0 := by
    apply Polynomial.funext
    intro z
    have hc : (scaledCoordinates H).map (Polynomial.eval₂RingHom φ z)=0 := by
      ext j
      rw [Polynomial.coeff_map,Polynomial.coeff_zero]
      change ((scaledCoordinates H).coeff j).eval₂ φ z=0
      rw [Polynomial.eval₂_eq_eval_map,h,Polynomial.eval_zero]
    have he := eval_scaledCoordinates H φ 1 z
    rw [Polynomial.eval₂_eq_eval_map,hc,Polynomial.eval_zero,one_mul] at he
    simpa [M,Polynomial.eval_map] using he.symm
  exact (hm.map (Polynomial.eval₂RingHom φ (1:ℝ))).ne_zero hM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

theorem limiting_coordinate_polynomial {H : Polynomial (Polynomial (SmoothCoefficient W))} (hm : H.Monic)
    {U : Set E} (hU : IsOpen U) (hn : U.Nonempty) (hUW : U ⊆ W) :
    ∃ (V : Set E) (q : Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, fiber q x≠0) ∧ ∀ x ∈ V, ∀ (t z : ℕ → ℝ) (w : ℝ),
        Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) → (∀ j, t j≠0) →
        (∀ j, H.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
        (fiber q x).eval w=0 := by
  classical
  let P := scaledCoordinates H
  have hex : ∃ j, ∃ x ∈ U, fiber (P.coeff j) x≠0 := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨j,hj⟩ := scaledCoordinates_has_coefficient hm (evaluateCoefficient (W := W) x)
    exact ⟨j,x,hx,hj⟩
  let r := Nat.find hex
  obtain ⟨p,hp,hr⟩ := Nat.find_spec hex
  change fiber (P.coeff r) p≠0 at hr
  have low {j : ℕ} (hj : j< r) {x : E} (hx : x ∈ U) : fiber (P.coeff j) x=0 := by
    by_contra hne
    exact Nat.find_min hex hj ⟨x,hx,hne⟩
  obtain ⟨b,hb⟩ : ∃ b, (fiber (P.coeff r) p).coeff b≠0 := by
    by_contra h
    push Not at h
    apply hr
    ext j
    exact (h j).trans (Polynomial.coeff_zero j).symm
  let F := ((P.coeff r).coeff b).val
  let V := U ∩ F ⁻¹' ({0}ᶜ : Set ℝ)
  have hV : IsOpen V := (((P.coeff r).coeff b).property.continuousOn.mono hUW).isOpen_inter_preimage
    hU isClosed_singleton.isOpen_compl
  have hcoeff (x : E) : (fiber (P.coeff r) x).coeff b=F x := Polynomial.coeff_map ..
  refine ⟨V,P.coeff r,hV,⟨p,hp,by change F p≠0; simpa only [hcoeff] using hb⟩,inter_subset_left,?_,?_⟩
  · intro x hx h
    have h₀ := congrArg (fun q : Polynomial ℝ ↦ q.coeff b) h
    exact hx.2 (by change F x=0; simpa only [hcoeff,Polynomial.coeff_zero] using h₀)
  intro x hx t z w ht hz ht₀ hroot
  let Q := fun j ↦ fiber (P.coeff j) x
  let G := fun u : ℝ × ℝ ↦ ∑ j ∈ P.support, if r≤ j then (Q j).eval u.2*u.1^(j-r) else 0
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro j _
    by_cases h : r≤ j
    · simp only [if_pos h]
      exact ((Q j).continuous.comp continuous_snd).mul (continuous_fst.pow _)
    · simp only [if_neg h]
      exact continuous_const
  have atzero : G (0,w)=(Q r).eval w := by
    dsimp only [G]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      by_cases h : r≤ j
      · have hpos : j-r≠0 := by omega
        simp [h,hpos]
      · simp [h]
    · intro h
      have he : P.coeff r=0 := Polynomial.notMem_support_iff.mp h
      simp [Q,fiber,he]
  have hdiv (j : ℕ) : G (t j,z j)=0 := by
    have he := (eval_scaledCoordinates H (evaluateCoefficient x) (t j) (z j)).trans (hroot j)
    have hf : (t j)^r*G (t j,z j)=P.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (z j)) (t j) := by
      rw [Polynomial.eval₂_eq_sum]
      change (t j)^r*(∑ k ∈ P.support, _) = ∑ k ∈ P.support, _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hk : Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)=(Q k).eval (z j) := by
        exact Polynomial.eval₂_eq_eval_map _
      change (t j)^r*(if r≤ k then (Q k).eval (z j)*(t j)^(k-r) else 0) =
        Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)*(t j)^k
      rw [hk]
      by_cases h : r≤ k
      · rw [if_pos h,show t j^k=t j^r*t j^(k-r) by rw [← pow_add,Nat.add_sub_of_le h]]
        ring
      · have hq : Q k=0 := low (lt_of_not_ge h) hx.1
        simp [h,hq]
    exact (mul_eq_zero.mp (hf.trans he)).resolve_left (pow_ne_zero _ (ht₀ j))
  have htend := hG.continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  have hlim : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 (G (0,w))) := htend
  have h₀ : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 0) := by
    simpa only [hdiv] using (show Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
  rw [← atzero]
  exact tendsto_nhds_unique hlim h₀

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set MvPolynomial
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def powerReductionIdeal (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range fun i ↦ (MvPolynomial.X i)^m-g i)

theorem finite_power_reduction (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m) :
    Module.Finite R ((MvPolynomial (Fin n) R) ⧸ powerReductionIdeal m g) := by
  classical
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let f : (MvPolynomial (Fin n) R) →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let mon := fun a : Fin n →₀ ℕ ↦ MvPolynomial.monomial a (1:R)
  let exp := fun u : Fin n → Fin m ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (u i : ℕ))
  let V : Submodule R Q := Submodule.span R (Set.range fun u ↦ f (mon (exp u)))
  have power (i : Fin n) : f (MvPolynomial.X i)^m=f (g i) := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  let deg := fun a : Fin n →₀ ℕ ↦ ∑ i, a i
  have addDeg (a b : Fin n →₀ ℕ) : deg (a+b)=deg a+deg b := by simp [deg,Finset.sum_add_distrib]
  have small (i : Fin n) {a : Fin n →₀ ℕ} (ha : a ∈ (g i).support) : deg a< m := by
    have h := MvPolynomial.le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h.trans_lt (hg i)
  have inside (a : Fin n →₀ ℕ) : f (mon a) ∈ V := by
    induction a using (measure deg).wf.induction with
    | h a ih =>
      by_cases hbox : ∀ i, a i< m
      · apply Submodule.subset_span
        refine ⟨fun i ↦ ⟨a i,hbox i⟩,?_⟩
        exact congrArg (fun b ↦ f (mon b)) (Finsupp.ext fun _ ↦ rfl)
      push Not at hbox
      obtain ⟨i,hi⟩ := hbox
      let β := a-Finsupp.single i m
      have hle : Finsupp.single i m ≤ a := by
        intro j
        by_cases hji : i=j
        · subst j; simpa using hi
        · simp [hji]
      have heq : β+Finsupp.single i m=a := tsub_add_cancel_of_le hle
      have hdeg : deg β+m=deg a := by
        rw [← heq,addDeg]
        simp [deg]
      have split : mon a=mon β*(MvPolynomial.X i)^m := by
        rw [← heq]
        simp [mon,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul]
      rw [split,map_mul,map_pow,power,← map_mul]
      have hsum : mon β*g i=∑ b ∈ (g i).support, (g i).coeff b • mon (β+b) := by
        conv_lhs => rhs; rw [(g i).as_sum]
        simp only [Finset.mul_sum,mon,MvPolynomial.monomial_mul,one_mul,
          MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
      rw [hsum,map_sum]
      apply Submodule.sum_mem
      intro b hb
      rw [map_smul]
      apply Submodule.smul_mem
      apply ih
      change deg (β+b)< deg a
      rw [addDeg,← hdeg]
      exact Nat.add_lt_add_left (small i hb) _
  have htop : V=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f p ∈ V
    have he := congrArg f p.as_sum
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro b _
    have h : MvPolynomial.monomial b (p.coeff b)=p.coeff b • mon b := by
      simp [mon,MvPolynomial.smul_monomial]
    rw [h,map_smul]
    exact V.smul_mem _ (inside b)
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

theorem monic_relation_of_power_reductions (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ Polynomial.aeval (MvPolynomial.X i) h ∈ powerReductionIdeal m g := by
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let _ : Module.Finite R Q := finite_power_reduction m g hg
  obtain ⟨h,hm,hz⟩ := IsIntegral.of_finite (R := R) (algebraMap (MvPolynomial (Fin n) R) Q (MvPolynomial.X i))
  refine ⟨h,hm,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change algebraMap (MvPolynomial (Fin n) R) Q (Polynomial.aeval (MvPolynomial.X i) h)=0
  rwa [← Polynomial.aeval_algebraMap_apply]

theorem specialized_power_relation (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ ∀ (φ : R →+* ℝ) (z : Fin n → ℝ),
      (∀ j, z j^m=(g j).eval₂ φ z) → h.eval₂ φ (z i)=0 := by
  obtain ⟨h,hm,hI⟩ := monic_relation_of_power_reductions m g hg i
  refine ⟨h,hm,?_⟩
  intro φ z hz
  let F := MvPolynomial.eval₂Hom φ z
  have hk : powerReductionIdeal m g ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_pow]
    apply sub_eq_zero.mpr
    simpa only [F,MvPolynomial.eval₂Hom_X',MvPolynomial.coe_eval₂Hom] using (hz j)
  have he := RingHom.mem_ker.mp (hk hI)
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂] at he
  have hcomp : F.comp (algebraMap R (MvPolynomial (Fin n) R))=φ := by
    ext a
    exact MvPolynomial.eval₂Hom_C φ z a
  simpa only [hcomp,F,MvPolynomial.eval₂Hom_X'] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def scaledRightSide (k : ℕ) (g : (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) (Polynomial R) :=
  ∑ a ∈ g.support, MvPolynomial.monomial a
    (Polynomial.C (g.coeff a)*Polynomial.X^(k-∑ i, a i))

theorem scaledRightSide_degree {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) :
    (scaledRightSide k g).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans ((MvPolynomial.le_totalDegree ha).trans hg)

theorem eval_scaledRightSide {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) (φ : R →+* ℝ)
    (t : ℝ) (z : Fin n → ℝ) :
    (scaledRightSide k g).eval₂ (Polynomial.eval₂RingHom φ t) (fun i ↦ t*z i) =
      t^k*g.eval₂ φ z := by
  classical
  rw [MvPolynomial.eval₂_eq' φ z g,Finset.mul_sum]
  change MvPolynomial.eval₂Hom _ _ (∑ a ∈ g.support, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hdeg := (MvPolynomial.le_totalDegree ha).trans hg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have ht : t^(k-∑ i, a i)*t^(∑ i, a i)=t^k := by rw [← pow_add,Nat.sub_add_cancel hdeg]
  linear_combination (φ (g.coeff a)*(∏ i, z i ^ a i))*ht

theorem regularized_coordinate_relation (k : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree ≤ k)
    (i : Fin n) : ∃ h : Polynomial (Polynomial R), h.Monic ∧ ∀ (φ : R →+* ℝ) (t : ℝ) (z : Fin n → ℝ),
      (∀ j, t*z j^(k+1)=(g j).eval₂ φ z) → h.eval₂ (Polynomial.eval₂RingHom φ t) (t*z i)=0 := by
  obtain ⟨h,hm,he⟩ := specialized_power_relation (k+1) (fun j ↦ scaledRightSide k (g j))
    (fun j ↦ Nat.lt_succ_of_le (scaledRightSide_degree (hg j))) i
  refine ⟨h,hm,?_⟩
  intro φ t z hz
  apply he (Polynomial.eval₂RingHom φ t) (fun j ↦ t*z j)
  intro j
  rw [eval_scaledRightSide (hg j),← hz j,mul_pow,pow_succ t]
  ring

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E} {n : ℕ}

theorem regularized_coordinate_patch (g : Fin n → MvPolynomial (Fin n) (SmoothCoefficient W)) (k : ℕ)
    (hg : ∀ i, (g i).totalDegree≤ k) (hW : IsOpen W) (hn : W.Nonempty) :
    ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧
      ∀ x ∈ V, ∀ (t : ℕ → ℝ) (z : ℕ → Fin n → ℝ) (w : Fin n → ℝ),
        Tendsto t atTop (𝓝 0) → (∀ j, t j≠0) → (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) →
        (∀ j i, t j*(z j i)^(k+1)=(g i).eval₂ (evaluateCoefficient x) (z j)) →
        ∀ i, (fiber (q i) x).eval (w i)=0 := by
  classical
  choose H hmon hrel using regularized_coordinate_relation k g hg
  let Q := fun (i : Fin n) (q : Polynomial (SmoothCoefficient W)) (x : E) ↦ fiber q x≠0 ∧
    ∀ (t z : ℕ → ℝ) (w : ℝ), Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) →
      (∀ j, t j≠0) →
      (∀ j, (H i).eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
      (fiber q x).eval w=0
  have aux (S : Finset (Fin n)) : ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ ∀ i ∈ S, ∀ x ∈ V, Q i (q i) x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨W,0,hW,hn,Subset.rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨U,q,hU,hnU,hUW,hq⟩ := ih
      obtain ⟨V,q',hV,hnV,hVU,hne,hl⟩ := limiting_coordinate_polynomial (hmon i) hU hnU hUW
      refine ⟨V,Function.update q i q',hV,hnV,hVU.trans hUW,?_⟩
      intro a ha x hx
      rcases Finset.mem_insert.mp ha with rfl | h
      · rw [Function.update_self]
        exact ⟨hne _ hx,hl _ hx⟩
      · have hai : a≠i := by rintro rfl; exact hi h
        rw [Function.update_of_ne hai]
        exact hq a h x (hVU hx)
  obtain ⟨V,q,hV,hnV,hVW,hq⟩ := aux Finset.univ
  refine ⟨V,q,hV,hnV,hVW,fun x hx i ↦ (hq i (Finset.mem_univ i) x hx).1,?_⟩
  intro x hx t z w ht ht₀ hz he i
  apply (hq i (Finset.mem_univ i) x hx).2 t (fun j ↦ z j i) (w i) ht (hz i) ht₀
  exact fun j ↦ hrel i (evaluateCoefficient x) (t j) (z j) (he j)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem maximizing_coordinate_patch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) :
    ∃ (V : Set (Space d)) (q : Fin d → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧ ∀ x ∈ V, ∃ w : (Space d),
        (∀ i, (fiber (q i) x).eval (w i)=0) ∧ ∀ v, radialObjective (C x) v≤ radialObjective (C x) w := by
  let g := fun i ↦ MvPolynomial.pderiv i (radialPolynomial hC)
  let b := Finset.univ.sup (fun i ↦ (g i).totalDegree)
  have hb (i : Fin d) : (g i).totalDegree≤ b := Finset.le_sup (f := fun i ↦ (g i).totalDegree) (Finset.mem_univ i)
  obtain ⟨V,q,hV,hnV,hVW,hq,hlim⟩ := regularized_coordinate_patch g (2*b)
    (fun i ↦ by have := hb i; omega) hW hn
  refine ⟨V,q,hV,hnV,hVW,hq,?_⟩
  intro x hx
  obtain ⟨w,t,z,ht,hpos,hz,he,hm⟩ := polynomial_perturbation_limit hC x b
  refine ⟨w,hlim x hx t (fun j ↦ (z j).ofLp) w.ofLp ht (fun j ↦ (hpos j).ne') ?_ he,hm⟩
  exact fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem continuous_joint_radialObjective :
    Continuous (fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2) :=
  continuous_directionProfile.sub (continuous_snd.norm.pow _)

set_option maxHeartbeats 1200000 in
private theorem closed_maximizing_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → ℝ) (z : X → Y) (hf : Continuous f) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, f (x,v)≤ f (x,z x)} := by
  have hright : Continuous (fun x ↦ f (x,z x)) := hf.comp (continuous_id.prodMk hz)
  rw [show {x : X | ∀ v, f (x,v)≤ f (x,z x)}=⋂ v, {x : X | f (x,v)≤ f (x,z x)} by
    ext x; simp only [mem_ofPred_eq,mem_iInter]]
  apply isClosed_iInter
  intro v
  exact isClosed_le (hf.comp (continuous_id.prodMk (continuous_const (y := v)))) hright

set_option maxHeartbeats 1200000 in
private theorem closed_radial_graph {X : Type} [TopologicalSpace X] (c : X → (Cubic d)) (z : X → (Space d))
    (hc : Continuous c) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, radialObjective (c x) v ≤ radialObjective (c x) (z x)} := by
  let f := fun p : X × (Space d) ↦ radialObjective (c p.1) p.2
  have hleft : Continuous (fun p : X × (Space d) ↦ c p.1) := hc.comp continuous_fst
  have hpair : Continuous (fun p : X × (Space d) ↦ (c p.1,p.2)) := hleft.prodMk continuous_snd
  have hf : Continuous f := Continuous.comp (g := fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2)
    (f := fun p : X × (Space d) ↦ (c p.1,p.2)) continuous_joint_radialObjective hpair
  exact closed_maximizing_graph f z hf hz

set_option maxHeartbeats 1200000 in
theorem smooth_maximizing_direction_on_subpatch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) (ha : ∀ x ∈ W, 0< amplitude (C x)) :
    ∃ (U : Set (Space d)) (e : (Space d) → (Space d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ ContDiffOn ℝ ∞ e U ∧
      ∀ x ∈ U, ‖e x‖=1 ∧ directionProfile (e x) (C x)=amplitude (C x) := by
  classical
  obtain ⟨V,q,hV,hnV,hVW,hq,hw⟩ := maximizing_coordinate_patch hW hn hC
  choose S hS hcharts using fun i ↦ countable_root_charts (q i) hW
  let (i : Fin d) : Countable (S i) := (hS i).to_subtype
  let I := (i : Fin d) → S i
  let D := fun l : I ↦ V ∩ ⋂ i, (l i).val.domain
  let z := fun (l : I) (x : (Space d)) ↦ (WithLp.toLp 2 (fun i ↦ (l i).val.val x) : (Space d))
  have hD (l : I) : IsOpen (D l) := hV.inter (isOpen_iInter_of_finite (fun i ↦ (l i).val.isOpen_domain))
  have hDW (l : I) : D l ⊆ W := inter_subset_left.trans hVW
  have hz (l : I) : ContDiffOn ℝ ∞ (z l) (D l) := by
    have h : ContDiffOn ℝ ∞ (fun x i ↦ (l i).val.val x) (D l) :=
      contDiffOn_pi.mpr fun i ↦ (l i).val.smooth.mono (fun x hx ↦ mem_iInter.mp hx.2 i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn h
  let F := fun l : I ↦ {x : D l | ∀ v, radialObjective (C x) v ≤ radialObjective (C x) (z l x)}
  let T := fun l : I ↦ ((↑) : D l → (Space d)) '' F l
  have hT (l : I) : IsLocallyClosed (T l) := by
    have hC' := (hC.continuousOn.mono (hDW l)).domRestrict
    have hz' := (hz l).continuousOn.domRestrict
    have hF : IsClosed (F l) := closed_radial_graph (X := D l) (fun u ↦ C u.val)
      (fun u ↦ z l u.val) hC' hz'
    apply hF.isLocallyClosed.image Topology.IsInducing.subtypeVal
    rw [Subtype.range_coe]
    exact (hD l).isLocallyClosed
  have cover : V ⊆ ⋃ l, T l := by
    intro x hx
    obtain ⟨w,hroot,hm⟩ := hw x hx
    have hc (i : Fin d) : ∃ s : S i, x ∈ s.val.domain ∧ s.val.val x=w i := by
      obtain ⟨s,hs,hxD,he⟩ := hcharts i x (hVW hx) (hq x hx i) (w i) (hroot i)
      exact ⟨⟨s,hs⟩,hxD,he⟩
    choose l hxl hl using hc
    have hxD : x ∈ D l := ⟨hx,mem_iInter.mpr hxl⟩
    have he : z l x=w := by ext i; exact hl i
    exact mem_iUnion.mpr ⟨l,⟨x,hxD⟩,by change ∀ v, _; rw [he]; exact hm,rfl⟩
  obtain ⟨l,U,hU,hnU,hUV,hUT⟩ := exists_subpatch_of_locallyClosed_cover hV hnV T hT cover
  have hUD : U ⊆ D l := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := hUT hx
    exact u.property
  have hnorm (x : (Space d)) (hx : x ∈ U) : z l x≠0 ∧ ‖‖z l x‖⁻¹ • z l x‖=1 ∧
      directionProfile (‖z l x‖⁻¹ • z l x) (C x)=amplitude (C x) := by
    obtain ⟨u,hu,he⟩ := hUT hx
    apply normalized_radial_max (ha x (hVW (hUV hx)))
    change ∀ v, radialObjective (C u.val) v ≤ radialObjective (C u.val) (z l u.val) at hu
    simpa only [← he] using hu
  have hzu := (hz l).mono hUD
  have hnn := hzu.norm ℝ (fun x hx ↦ (hnorm x hx).1)
  exact ⟨U,fun x ↦ ‖z l x‖⁻¹ • z l x,hU,hnU,hUV.trans hVW,
    (hnn.inv (fun x hx ↦ norm_ne_zero_iff.mpr (hnorm x hx).1)).smul hzu,fun x hx ↦ (hnorm x hx).2⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem critical_of_fixed_maximum {C : Cubic d} {z : (Space d)} {a : ℝ} (ha : 0< a) (hC : amplitude C=a)
    (hu : ‖z‖=1) (hm : directionProfile z C=a) : K C z z=a • z := by
  apply maximizing_axis_product ha.le _ hu ((directionProfile_apply z C).symm.trans hm)
  intro v hv
  rw [← directionProfile_apply,← hC]
  exact directionProfile_le_amplitude (by simp [Metric.mem_closedBall,dist_zero_right,hv]) _

/-- The first jet at every smooth locally maximizing graph on a subdomain. -/
def LocalMaximizingJet (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ (W : Set (Space d)) (e : Space d → Space d) (a : ℝ), IsOpen W → W ⊆ Ω →
    ContDiffOn ℝ ∞ e W → 0 < a →
    (∀ q ∈ W, amplitude (C q) = a ∧ ‖e q‖ = 1 ∧ K (C q) (e q) (e q) = a • e q) →
    ∀ p ∈ W, fderiv ℝ C p (e p) = 0 ∧ ∀ l, K (fderiv ℝ C p l) (e p) (e p) = 0

theorem LocalMaximizingJet.mono {Ω U : Set (Space d)} {C : Space d → Cubic d}
    (jet : LocalMaximizingJet Ω C) (inside : U ⊆ Ω) : LocalMaximizingJet U C :=
  fun W e a hW hsub he ha hdata ↦ jet W e a hW (hsub.trans inside) he ha hdata

theorem maximizing_slice_jet {Ω U : Set (Space d)} {C : (Space d) → Cubic d} {X n : (Space d) → (Space d)} {a : ℝ}
    (gate : LocalMaximizingJet Ω C) (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (hn : ContDiffOn ℝ ∞ n U)
    (hm : ∀ q ∈ U, X q ∈ Ω ∧ ‖n q‖=1 ∧ directionProfile (n q) (C (X q))=a)
    {p : (Space d)} (hp : p ∈ U) (hi : (fderiv ℝ X p).IsInvertible) :
    fderiv ℝ C (X p) (n p)=0 ∧ ∀ l, K (fderiv ℝ C (X p) l) (n p) (n p)=0 := by
  obtain ⟨V,r,hV,hpV,hrp,hr,hsol⟩ := smooth_spatial_inverse hU hX hp hi
  let e := n ∘ r
  have he : ContDiffOn ℝ ∞ e V := hn.comp hr (fun q h ↦ (hsol q h).1)
  have h (q : (Space d)) (hq : q ∈ V) : q ∈ Ω ∧ ‖e q‖=1 ∧ directionProfile (e q) (C q)=a := by
    obtain ⟨hu,hx,_⟩ := hsol q hq
    have H := hm (r q) hu
    rwa [hx] at H
  have hVΩ : V ⊆ Ω := fun q hq ↦ (h q hq).1
  have hk (q : (Space d)) (hq : q ∈ V) := critical_of_fixed_maximum ha (hamp q (hVΩ hq)) (h q hq).2.1 (h q hq).2.2
  have H := gate V e a hV hVΩ he ha
    (fun q hq ↦ ⟨hamp q (hVΩ hq), (h q hq).2.1, hk q hq⟩) (X p) hpV
  simpa only [e,Function.comp_apply,hrp] using H

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def selectionBlock (v : E) (L : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.fst ℝ E ℝ)+(ContinuousLinearMap.snd ℝ E ℝ).smulRight v).prod (L.comp (.fst ℝ E ℝ))

theorem selectionBlock_invertible {v : E} {L : E →L[ℝ] ℝ} (h : L v≠0) : (selectionBlock v L).IsInvertible := by
  let B := selectionBlock v L
  have hs : Function.Surjective B := by
    rintro ⟨u,t⟩
    let k := (L u-t)/(L v)
    refine ⟨(u-k • v,k),Prod.ext ?_ ?_⟩
    · change u-k • v+k • v=u; abel
    · change L (u-k • v)=t
      rw [map_sub,map_smul,smul_eq_mul]
      dsimp only [k]
      field_simp
      ring
  let e := (LinearEquiv.ofBijective B.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext (fun _ ↦ rfl)⟩

theorem derivative_initial_motion {p v : E} {X : E × ℝ → E} (hX : DifferentiableAt ℝ X (p,0))
    (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y) (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0) (z : E × ℝ) :
    fderiv ℝ X (p,0) z=z.1+z.2 • v := by
  let B := fderiv ℝ X (p,0)
  have hl := hX.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
  have hi : HasFDerivAt (fun y ↦ X (y,0)) (ContinuousLinearMap.id ℝ E) p := (hasFDerivAt_id p).congr_of_eventuallyEq hinit
  have hf (x : E) : B (x,0)=x := congrArg (fun L : E →L[ℝ] E ↦ L x) (hl.unique hi)
  have hr : B (0,1)=v := (hX.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id (0:ℝ)))).unique hvel
  change B z=_
  have hs : z=(z.1,0)+z.2 • ((0,1) : E × ℝ) := by ext <;> simp
  calc
    B z=B ((z.1,0)+z.2 • ((0,1) : E × ℝ)) := congrArg B hs
    _ = _ := by rw [map_add,map_smul,hf,hr]

theorem transverse_scalar_coordinates {p v : E} {X : E × ℝ → E} {f : E → Z} (L : Z →L[ℝ] ℝ)
    (hX : DifferentiableAt ℝ X (p,0)) (hf : DifferentiableAt ℝ f p)
    (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y) (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0)
    (hv : L (fderiv ℝ f p v)≠0) : (fderiv ℝ (fun q : E × ℝ ↦ (X q,L (f q.1))) (p,0)).IsInvertible := by
  let M := L.comp (fderiv ℝ f p)
  have h := hX.hasFDerivAt.prodMk ((L.hasFDerivAt.comp p hf.hasFDerivAt).comp (p,(0:ℝ)) hasFDerivAt_fst)
  have he : fderiv ℝ (fun q : E × ℝ ↦ (X q,L (f q.1))) (p,0)=selectionBlock v M := by
    change HasFDerivAt (fun q : E × ℝ ↦ (X q,L (f q.1))) _ _ at h
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext (derivative_initial_motion hX hinit hvel z) rfl
  rw [he]
  exact selectionBlock_invertible hv

def derivativeRank (f : E → Z) (p : E) := Module.finrank ℝ (fderiv ℝ f p).toLinearMap.range

theorem strict_rank_on_slice {L : Z →L[ℝ] ℝ} {A B : E →L[ℝ] Z} {v : E} (hv : L (A v)≠0)
    (hab : B.toLinearMap.range ≤ A.toLinearMap.range) (hz : ∀ w, L (B w)=0) :
    Module.finrank ℝ B.toLinearMap.range< Module.finrank ℝ A.toLinearMap.range := by
  apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hab ?_)
  intro he
  obtain ⟨w,hw⟩ := (show A v ∈ B.toLinearMap.range from he ▸ ⟨v,rfl⟩)
  exact hv (hw ▸ hz w)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem selection_rank_drop {W : Set E} (hW : IsOpen W) {f : E → Z} (hf : ContDiffOn ℝ ∞ f W)
    {O : Set (E × ℝ)} (hO : IsOpen O) {X : E × ℝ → E} (hX : ContDiffOn ℝ ∞ X O)
    {p v : E} (hp : p ∈ W) (hpO : (p,0) ∈ O) (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y)
    (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0) (hne : fderiv ℝ f p v≠0)
    {k : ℕ} (hrank : ∀ y ∈ W, derivativeRank f y≤ k)
    {R : E → Z → Prop} (hmove : ∀ q ∈ O, R (X q) (f q.1)) :
    ∃ (U : Set E) (g : E → Z), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U, R y (g y) ∧ derivativeRank g y< k := by
  let w := fderiv ℝ f p v
  let L : Z →L[ℝ] ℝ := innerSL ℝ w
  have hw : L (fderiv ℝ f p v)≠0 := by
    change ⟪w,w⟫_ℝ≠0
    exact inner_self_ne_zero.mpr hne
  let c := L (f p)
  let D := W ∩ (fun y ↦ L (fderiv ℝ f y v)) ⁻¹' ({0} : Set ℝ)ᶜ
  have hD : IsOpen D := (L.continuous.comp_continuousOn ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const)).isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
  let B := O ∩ (Prod.fst : E × ℝ → E) ⁻¹' D
  have hB : IsOpen B := hO.inter (hD.preimage continuous_fst)
  have hpB : (p,(0:ℝ)) ∈ B := ⟨hpO,hp,hw⟩
  let M := fun q : E × ℝ ↦ (X q,L (f q.1))
  have hBmap : MapsTo (Prod.fst : E × ℝ → E) B W := fun _ h ↦ h.2.1
  have hM : ContDiffOn ℝ ∞ M B := (hX.mono inter_subset_left).prodMk (L.contDiff.comp_contDiffOn (hf.comp contDiffOn_fst hBmap))
  have hi := transverse_scalar_coordinates L ((hX.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp))
    ((hf.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) hinit hvel hw
  obtain ⟨V,r,hV,hmV,_,hr,hsol⟩ := smooth_spatial_inverse hB hM hpB hi
  let I := fun y : E ↦ (y,c)
  have hI : ContDiff ℝ ∞ I := contDiff_id.prodMk contDiff_const
  let U := W ∩ I ⁻¹' V
  have hU : IsOpen U := hW.inter (hV.preimage hI.continuous)
  have hm0 : M (p,0)=I p := Prod.ext hinit.self_of_nhds rfl
  have hpU : p ∈ U := ⟨hp,by change I p ∈ V; rwa [← hm0]⟩
  let q := r ∘ I
  let y := fun x ↦ (q x).1
  have hq : ContDiffOn ℝ ∞ q U := hr.comp hI.contDiffOn (fun _ h ↦ h.2)
  have hy : ContDiffOn ℝ ∞ y U := hq.fst
  have hyD (x : E) (hx : x ∈ U) : y x ∈ D := (hsol (I x) hx.2).1.2
  let g := f ∘ y
  have hg : ContDiffOn ℝ ∞ g U := hf.comp hy (fun x hx ↦ (hyD x hx).1)
  have he (x : E) (hx : x ∈ U) : M (q x)=I x := (hsol _ hx.2).2.1
  have hlevel (x : E) (hx : x ∈ U) : L (g x)=c := congrArg Prod.snd (he x hx)
  refine ⟨U,g,hU,hpU,inter_subset_left,hg,?_⟩
  intro x hx
  have hXeq : X (q x)=x := congrArg Prod.fst (he x hx)
  have hrel := hmove (q x) (hsol _ hx.2).1.1
  rw [hXeq] at hrel
  refine ⟨hrel,?_⟩
  have hyw := (hyD x hx).1
  have hDf := (hf.contDiffAt (hW.mem_nhds hyw)).differentiableAt (by simp)
  have hDy := (hy.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hDg : fderiv ℝ g x=(fderiv ℝ f (y x)).comp (fderiv ℝ y x) := (hDf.hasFDerivAt.comp x hDy.hasFDerivAt).fderiv
  have hrange : (fderiv ℝ g x).toLinearMap.range ≤ (fderiv ℝ f (y x)).toLinearMap.range := by
    rintro z ⟨u,rfl⟩
    exact ⟨fderiv ℝ y x u,by rw [hDg]; rfl⟩
  have hconst : L ∘ g =ᶠ[𝓝 x] (fun _ ↦ c) := (show ∀ᶠ x' in 𝓝 x, x' ∈ U from hU.mem_nhds hx).mono (fun z hz ↦ hlevel z hz)
  have hder := ((L.hasFDerivAt.comp x ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_const c x).congr_of_eventuallyEq hconst))
  exact (strict_rank_on_slice (hyD x hx).2 hrange (fun u ↦ congrArg (fun D : E →L[ℝ] ℝ ↦ D u) hder)).trans_le (hrank _ hyw)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

theorem fixed_test_motion {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ} (gate : LocalMaximizingJet Ω C) (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (he : ContDiffOn ℝ ∞ e Ω) (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a)
    (hm : ∀ y ∈ Ω, ‖e y‖=1 ∧ directionProfile (e y) (C y)=a) {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    ∃ (O : Set ((Space d) × ℝ)) (X : (Space d) × ℝ → (Space d)), IsOpen O ∧ (p,0) ∈ O ∧ ContDiffOn ℝ ∞ X O ∧
      (∀ᶠ y in 𝓝 p, X (y,0)=y) ∧ HasDerivAt (fun t ↦ X (p,t)) (transport (C p) (e p) a l) 0 ∧
      ∀ q ∈ O, X q ∈ Ω ∧ ‖e q.1‖=1 ∧ directionProfile (e q.1) (C (X q))=a := by
  let D := Ω ×ˢ (univ : Set (Space d))
  let i := fun y : (Space d) ↦ (y,e y)
  have hi : ContDiffOn ℝ ∞ i Ω := contDiffOn_id.prodMk he
  obtain ⟨B,F,hB,hpB,hF,hrange,hstart,hd⟩ := smooth_local_flow (hΩ.prod isOpen_univ) (smooth_phaseVector hΩ hC l)
    (show i p ∈ D from ⟨hp,trivial⟩)
  let I := fun q : (Space d) × ℝ ↦ (i q.1,q.2)
  let W := Ω ×ˢ (univ : Set ℝ)
  have hW : IsOpen W := hΩ.prod isOpen_univ
  have hi' : ContDiffOn ℝ ∞ I W := (hi.comp contDiffOn_fst (fun q (h : q ∈ W) ↦ h.1)).prodMk contDiffOn_snd
  let O := W ∩ I ⁻¹' B
  have hO : IsOpen O := hi'.continuousOn.isOpen_inter_preimage hW hB
  have hpO : (p,(0:ℝ)) ∈ O := ⟨⟨hp,trivial⟩,hpB⟩
  let γ := F ∘ I
  let X := fun q ↦ (γ q).1
  let n := fun q ↦ (γ q).2
  have hγ : ContDiffOn ℝ ∞ γ O := hF.comp (hi'.mono inter_subset_left) (fun q h ↦ h.2)
  have hX : ContDiffOn ℝ ∞ X O := hγ.fst
  have hn : ContDiffOn ℝ ∞ n O := hγ.snd
  have h₀ (y : (Space d)) (hy : (y,(0:ℝ)) ∈ O) : γ (y,0)=i y := hstart _ hy.2
  have htime (q : (Space d) × ℝ) (hq : q ∈ O) : HasDerivAt (fun t ↦ γ (q.1,t)) (phaseVector C l (γ q)) q.2 := hd _ hq.2
  let J := fun q ↦ (fderiv ℝ X q).comp (.inl ℝ (Space d) ℝ)
  have hJ : ContinuousOn J O := (hX.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
  have hinitial : ∀ᶠ y in 𝓝 p, X (y,0)=y := by
    have hy : ∀ᶠ y in 𝓝 p, (y,(0:ℝ)) ∈ O := (continuous_id.prodMk continuous_const).continuousAt (hO.mem_nhds hpO)
    exact hy.mono (fun y h ↦ congrArg Prod.fst (h₀ y h))
  have hj₀ : J (p,0)=ContinuousLinearMap.id ℝ (Space d) := by
    have hid : HasFDerivAt (fun y ↦ X (y,0)) (ContinuousLinearMap.id ℝ (Space d)) p := (hasFDerivAt_id p).congr_of_eventuallyEq hinitial
    have hcomp := ((hX.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
    exact hcomp.unique hid
  let N := O ∩ J ⁻¹' {A : (Space d) →L[ℝ] (Space d) | A.IsInvertible}
  have hN : IsOpen N := hJ.isOpen_inter_preimage hO ContinuousLinearEquiv.isOpen
  have hpN : (p,(0:ℝ)) ∈ N := ⟨hpO,by change (J (p,0)).IsInvertible; rw [hj₀]; exact ⟨ContinuousLinearEquiv.refl ℝ (Space d),rfl⟩⟩
  obtain ⟨M,hM,L,hL,hmL⟩ := mem_nhds_prod_iff.mp (hN.mem_nhds hpN)
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨r,hr,hrL⟩ := Metric.mem_nhds_iff.mp hL
  let V := ball (0:ℝ) r
  have hv₀ : (0:ℝ) ∈ V := mem_ball_self hr
  have hsub : U ×ˢ V ⊆ N := (prod_mono hUM hrL).trans hmL
  have hgood (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : X (y,s) ∈ Ω ∧ ‖n (y,s)‖=1 ∧ directionProfile (n (y,s)) (C (X (y,s)))=a := by
    have hb (t : ℝ) (ht : t ∈ V) := (hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩)).1
    have hbase := h₀ y (hb 0 hv₀)
    have hprops := hm y (hb 0 hv₀).1.1
    have H := phase_invariants hΩ hC hQ.quartic l isOpen_ball (convex_ball _ _).isPreconnected hv₀
      (γ := fun t ↦ γ (y,t)) (fun t ht ↦ (hrange (hb t ht).2).1) (fun t ht ↦ htime _ (hb t ht))
      (by rw [hbase]; exact hprops.1) s hs
    exact ⟨(hrange (hb s hs).2).1,H.1,H.2.trans (by rw [hbase]; exact hprops.2)⟩
  have dj (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : HasDerivAt (fun t ↦ n (y,t)) 0 s := by
    have hentry (q : (Space d)) (hq : q ∈ U) := hsub (show (q,s) ∈ U ×ˢ V from ⟨hq,hs⟩)
    have hI : ContDiff ℝ ∞ (fun q : (Space d) ↦ (q,s)) := contDiff_id.prodMk contDiff_const
    have hmap : MapsTo (fun q : (Space d) ↦ (q,s)) U O := fun q hq ↦ (hentry q hq).1
    have hdiff := ((hX.contDiffAt (hO.mem_nhds (hentry y hy).1)).differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)
    have hi' : (fderiv ℝ (fun q ↦ X (q,s)) y).IsInvertible := by
      change HasFDerivAt (fun q ↦ X (q,s)) _ _ at hdiff
      rw [hdiff.fderiv]; exact (hentry y hy).2
    obtain ⟨h₁,h₂⟩ := maximizing_slice_jet gate hΩ hC hQ hc ha hamp hU (hX.comp hI.contDiffOn hmap) (hn.comp hI.contDiffOn hmap)
      (fun q hq ↦ hgood q hq s hs) hy hi'
    have hv := hasDerivAt_second_projection (htime (y,s) (hentry y hy).1)
    have hz : correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l=0 := correction_of_zero (c := C (X (y,s))) h₁ h₂ (directionProfile (n (y,s)) (C (X (y,s)))) l
    change HasDerivAt (fun t ↦ n (y,t)) ((-1/3:ℝ) • (⟪n (y,s),n (y,s)⟫_ℝ • correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l-⟪n (y,s),correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l⟫_ℝ • n (y,s))) s at hv
    simpa only [hz,smul_zero,inner_zero_right,zero_smul,sub_zero] using hv
  have fixed (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : n (y,s)=e y := by
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht ↦ (dj y hy t ht).differentiableAt.differentiableWithinAt) (fun {t} ht ↦ (dj y hy t ht).deriv) hs hv₀
    exact H.trans (congrArg Prod.snd (h₀ y (hsub ⟨hy,hv₀⟩).1))
  refine ⟨U ×ˢ V,X,hU.prod isOpen_ball,⟨hpU,hv₀⟩,hX.mono (hsub.trans inter_subset_left),hinitial,?_,?_⟩
  · have H := hasDerivAt_first_projection (htime (p,0) hpO)
    rw [h₀ p hpO] at H
    change HasDerivAt (fun t ↦ X (p,t)) (transport (C p) (e p) (directionProfile (e p) (C p)) l) 0 at H
    rwa [(hm p hp).2] at H
  · rintro ⟨y,s⟩ ⟨hy,hs⟩
    have H := hgood y hy s hs
    rwa [fixed y hy s hs] at H

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem Horizontal.transport_eigen {c : (Cubic d)} {h v : (Space d)} {a b : ℝ} (he : K c h v=b • v) :
    Horizontal.transport c h a v=((2*b+a)*(10*b-2*a)) • v := by
  simp only [transport,tenShift,doubleShift,K_add_right,K_smul_right,he,smul_add,smul_smul]
  module

structure HorizontalPatch (S : LiftedSection d) : Prop where
  maximizes : ∀ q ∈ S.domain, S.Maximizes q
  charts : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)
  horizontal : ∀ q ∈ S.domain, ∀ l, fderiv ℝ S.axis q (Horizontal.transport (S.field q) (S.axis q) (S.a q) l)=0

theorem exists_horizontal_patch {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (gate : LocalMaximizingJet Ω C) (hΩ : IsOpen Ω) (hn : Ω.Nonempty)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) :
    ∃ S : LiftedSection d, S.field=C ∧ S.domain.Nonempty ∧ S.domain ⊆ Ω ∧ HorizontalPatch S := by
  classical
  let P := fun k : ℕ ↦ ∃ (U : Set (Space d)) (e : (Space d) → (Space d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ e U ∧
    ∀ y ∈ U, (‖e y‖=1 ∧ directionProfile (e y) (C y)=a) ∧ derivativeRank e y≤ k
  have hP : ∃ k, P k := by
    obtain ⟨U,e,hU,hne,hs,he,hm⟩ := smooth_maximizing_direction_on_subpatch hΩ hn hC (fun q h ↦ (hamp q h).symm ▸ ha)
    exact ⟨Module.finrank ℝ (Space d),U,e,hU,hne,hs,he,fun y hy ↦ ⟨⟨(hm y hy).1,(hm y hy).2.trans (hamp y (hs hy))⟩,Submodule.finrank_le _⟩⟩
  let k := Nat.find hP
  obtain ⟨U,e,hU,hne,hs,he,H⟩ := Nat.find_spec hP
  have hm (q : (Space d)) (hq : q ∈ U) := (H q hq).1
  have hh (p : (Space d)) (hp : p ∈ U) (l : (Space d)) : fderiv ℝ e p (Horizontal.transport (C p) (e p) a l)=0 := by
    by_contra hbad
    obtain ⟨O,X,hO,hpO,hX,h₀,hv,hmove⟩ := Horizontal.fixed_test_motion (gate.mono hs) hU (hC.mono hs) (hQ.mono hs)
      (fun q h ↦ hc q (hs h)) he ha (fun q h ↦ hamp q (hs h)) hm hp l
    let R := fun (q z : (Space d)) ↦ q ∈ U ∧ ‖z‖=1 ∧ directionProfile z (C q)=a
    obtain ⟨V,g,hV,hpV,hVU,hg,hr⟩ := selection_rank_drop (R := R) hU he hO hX hp hpO h₀ hv hbad
      (fun q hq ↦ (H q hq).2) hmove
    have hk : 0< k := Nat.zero_le _ |>.trans_lt (hr p hpV).2
    have hnew : P (k-1) := ⟨V,g,hV,⟨p,hpV⟩,hVU.trans hs,hg,fun q hq ↦ ⟨(hr q hq).1.2,Nat.le_pred_of_lt (hr q hq).2⟩⟩
    have hle : k≤ k-1 := Nat.find_min' hP hnew
    omega
  have hk (q : (Space d)) (hq : q ∈ U) := critical_of_fixed_maximum ha (hamp q (hs hq)) (hm q hq).1 (hm q hq).2
  have hv (q : (Space d)) (hq : q ∈ U) : sectionValue C e q=a :=
    (directionProfile_apply (e q) (C q)).symm.trans (hm q hq).2
  have hlift (q : (Space d)) (hq : q ∈ U) : fderiv ℝ e q (e q)=liftStep (sectionValue C e q) (fderiv ℝ C q) (e q) := by
    rw [hv q hq,extremal_liftStep_zero hΩ hC hQ.quartic ha.ne' (fun x h ↦ (hamp x h).trans (abs_of_pos ha).symm)
      (hs hq) (hm q hq).1 (hk q hq)]
    have h := hh q hq (e q)
    rw [Horizontal.transport_eigen (hk q hq),map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by apply mul_ne_zero <;> nlinarith)
  let S : LiftedSection d := ⟨U,C,e,hU,hC.mono hs,he,hQ.mono hs,fun q h ↦ (hm q h).1,
    fun q h ↦ by rw [hv q h]; exact hk q h,fun q h ↦ (hv q h).symm ▸ ha,hlift⟩
  refine ⟨S,rfl,hne,hs,⟨?_,fun q h ↦ hc q (hs h),?_⟩⟩
  · intro q hq z hz
    change ⟪K (C q) z z,z⟫_ℝ ≤ sectionValue C e q
    rw [hv q hq,← hamp q (hs hq),← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) _
  · intro q hq l
    change fderiv ℝ e q (Horizontal.transport (C q) (e q) (sectionValue C e q) l)=0
    rw [hv q hq]; exact hh q hq l

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

end HorizontalPatch
end EuclideanMidpointRigidity

end
end


section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

namespace MidpointCatalogBridge

theorem symmetric_tensor {d : ℕ} {B : ConnectionTensor d} (h : CubicSymmetric B) :
    (∀ u v, B u v = B v u) ∧
      ∀ u v w, inner ℝ (B u v) w = inner ℝ v (B u w) := by
  refine ⟨fun u v => ext_inner_right ℝ (fun w => (h u v w).1), ?_⟩
  intro u v w
  exact (h u v w).2.trans (real_inner_comm v (B u w))

theorem smooth_lift {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : Submodule ℝ W) {Ω : Set V} {B : V → W}
    (hB : ContDiffOn ℝ ∞ B Ω) (hS : ∀ x ∈ Ω, B x ∈ S) :
    ∃ C : V → S, ContDiffOn ℝ ∞ C Ω ∧ ∀ x ∈ Ω, (C x : W) = B x := by
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let L := (S.projectionOnto T hT).toContinuousLinearMap
  refine ⟨L ∘ B, L.contDiff.comp_contDiffOn hB, ?_⟩
  intro x hx
  change ((S.projectionOnto T hT (B x) : S) : W) = B x
  rw [Submodule.projectionOnto_apply_of_mem_left hT (hS x hx)]

theorem two_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X V₁ A : ℝ → V} (hX : ∀ t, HasDerivAt X (V₁ t) t)
    (hV : ∀ t, HasDerivAt V₁ (A t) t) (hA : Continuous A) : ContDiff ℝ 2 X := by
  have dX : deriv X = V₁ := funext fun t => (hX t).deriv
  have dV : deriv V₁ = A := funext fun t => (hV t).deriv
  change ContDiff ℝ (1 + 1) X
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (hX t).differentiableAt, by simp, ?_⟩
  rw [dX]
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (hV t).differentiableAt, dV.symm ▸ hA⟩

theorem registered_geodesic {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {X V A : ℝ → Space d}
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : Continuous A) (hΩ : MapsTo X (Icc 0 1) Ω)
    (hforce : ∀ t ∈ Ioo (0:ℝ) 1, A t = -(B (X t) (V t) (V t))) :
    Geodesic Ω B X := by
  refine ⟨hΩ, fun _ _ => (two_derivatives hX hV hA).contDiffAt, ?_⟩
  have dX : deriv X = V := funext fun t => (hX t).deriv
  intro t ht
  rw [dX, (hV t).deriv, hforce t ht, neg_add_cancel]

end MidpointCatalogBridge
end

section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

noncomputable section
namespace MidpointCatalogBridge
open EuclideanMidpointRigidity (Cubic IsShortGeodesic IsGeodesicSegment
  AccelerationCurve UnitInterval pathExtend pathExtend_mem continuous_pathExtend
  bvpPosition bvpVelocity hasDerivAt_bvpPosition hasDerivAt_bvpVelocity
  dirichlet_unique dirichlet_velocity_bound)

theorem short_registered {d : ℕ} {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {C : Space d → Cubic d} {p P Q : Space d} {r σ : ℝ} {γ v : ℝ → Space d}
    (h : IsShortGeodesic C σ p r P Q γ v) (hb : ball p r ⊆ Ω)
    (continuous_force : ∀ g w : ℝ → Space d, ContinuousOn g UnitInterval →
      ContinuousOn w UnitInterval → MapsTo g UnitInterval Ω →
      ContinuousOn (fun t => -(B (g t) (w t) (w t))) UnitInterval)
    (force : ∀ x ∈ Ω, ∀ u, -σ • EuclideanMidpointRigidity.K (C x) u u = -(B x u u)) :
    ∃ X, Geodesic Ω B X ∧ (∀ t ∈ UnitInterval, X t = γ t) ∧
      ∀ t ∈ UnitInterval, deriv X t = v t := by
  have hγΩ (t : ℝ) (ht : t ∈ UnitInterval) : γ t ∈ Ω :=
    hb (by simpa [mem_ball, dist_eq_norm] using (h.2.2.2 t ht).1)
  have hγ : ContinuousOn γ UnitInterval := fun t ht => (h.1.1 t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v UnitInterval := fun t ht => (h.1.2 t ht).continuousAt.continuousWithinAt
  let a : AccelerationCurve d :=
    ⟨fun t => -(B (γ t) (v t) (v t)), continuousOn_iff_continuous_domRestrict.mp
      (continuous_force γ v hγ hv hγΩ)⟩
  have ha (t : ℝ) (ht : t ∈ UnitInterval) :
      pathExtend a t = -(B (γ t) (v t) (v t)) := by rw [pathExtend_mem a t ht]; rfl
  let X := bvpPosition P Q a
  let V := bvpVelocity P Q a
  let xd := fun t => γ t - X t
  let vd := fun t => v t - V t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xd (vd t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hy (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vd 0 t := by
    have hh := (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
    simpa only [vd, V, ha t ht, force (γ t) (hγΩ t ht) (v t), sub_self] using hh
  have hz : xd 0 = 0 := by simp [xd, X, h.2.1]
  have ho : xd 1 = 0 := by simp [xd, X, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : X t = γ t :=
    (sub_eq_zero.mp (dirichlet_unique xd vd hx hy hz ho t ht)).symm
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : V t = v t := by
    have hbnd := dirichlet_velocity_bound xd vd (fun _ => 0) 0 hx hy (by simp) hz ho t ht
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbnd (norm_nonneg _)))).symm
  refine ⟨X, registered_geodesic (hasDerivAt_bvpPosition P Q a)
    (hasDerivAt_bvpVelocity P Q a) (continuous_pathExtend a) ?_ ?_, hpos, ?_⟩
  · intro t ht
    rw [hpos t ht]
    exact hγΩ t ht
  · intro t ht
    have ht' : t ∈ UnitInterval := ⟨ht.1.le,ht.2.le⟩
    change pathExtend a t = -(B (X t) (V t) (V t))
    rw [hpos t ht', hvel t ht', ha t ht']
  · intro t ht
    exact (hasDerivAt_bvpPosition P Q a t).deriv.trans (hvel t ht)

theorem canonical_of_registered {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hB : ContinuousOn B Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (agree : ∀ x ∈ Ω, (C x : ConnectionTensor d) = B x)
    (hm : MidpointInvariant Ω B) :
    EuclideanMidpointRigidity.LocalMidpointInvariance Ω C := by
  apply EuclideanMidpointRigidity.localMidpointInvariance_of_pairs hΩ hC
  intro p hp r hr
  obtain ⟨δ,s,hδ,hs,hmid⟩ := hm p hp
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let ρ := min r (min s e)
  have hρ : 0 < ρ := lt_min hr (lt_min hs he)
  have hrρ : ρ ≤ r := min_le_left _ _
  have hsρ : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have heρ : ρ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  obtain ⟨dp,hdp,sp⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd 1 ρ hρ
  obtain ⟨dm,hdm,sm⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd (-1) ρ hρ
  let ε := min δ (min dp dm)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεp : ε ≤ dp := (min_le_right _ _).trans (min_le_left _ _)
  have hεm : ε ≤ dm := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min hδ (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  obtain ⟨γ,v,hγ⟩ := sp P Q (ball_subset_ball hεp hP) (ball_subset_ball hεp hQ)
  obtain ⟨η,w,hη⟩ := sm P Q (ball_subset_ball hεm hP) (ball_subset_ball hεm hQ)
  have hinside : ball p ρ ⊆ Ω := (ball_subset_ball heρ).trans hball
  have applied (g w : ℝ → Space d) (hg : ContinuousOn g UnitInterval)
      (hw : ContinuousOn w UnitInterval) (hgΩ : MapsTo g UnitInterval Ω) :
      ContinuousOn (fun t => B (g t) (w t) (w t)) UnitInterval :=
    ((hB.comp hg hgΩ).clm_apply hw).clm_apply hw
  obtain ⟨X,Xgeo,Xpos,Xvel⟩ := short_registered hγ hinside
    (fun g w hg hw hgΩ => (applied g w hg hw hgΩ).neg) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  obtain ⟨Y,Ygeo,Ypos,Yvel⟩ := short_registered (B := -B) hη hinside
    (fun g w hg hw hgΩ => by
      change ContinuousOn (fun t => -(-(B (g t) (w t) (w t)))) UnitInterval
      simpa only [neg_neg] using applied g w hg hw hgΩ) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  have hz : (0:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have ho : (1:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have hhalf : (1/2:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have Xz := (Xpos 0 hz).trans hγ.2.1
  have Xo := (Xpos 1 ho).trans hγ.2.2.1
  have Yz := (Ypos 0 hz).trans hη.2.1
  have Yo := (Ypos 1 ho).trans hη.2.2.1
  have hmid' := hmid X Y Xgeo Ygeo (Xz.symm ▸ ball_subset_ball hεδ hP)
    (Xz.trans Yz.symm) (Xo.trans Yo.symm)
    (by rw [Xvel 0 hz]; exact (hγ.2.2.2 0 hz).2.trans_le hsρ)
    (by rw [Yvel 0 hz]; exact (hη.2.2.2 0 hz).2.trans_le hsρ)
  refine ⟨γ,v,η,w,hγ.mono_radius hrρ,hη.mono_radius hrρ,?_⟩
  simpa only [Xpos _ hhalf, Ypos _ hhalf, Xz, Xo] using hmid'

end MidpointCatalogBridge
end
end


noncomputable section
open Set Filter
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor)
open EuclideanMidpointRigidity (Cubic cubicNormedAddCommGroup cubicNormedSpace)
namespace MidpointCatalogJets
private abbrev JetCLM (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := V →L[ℝ] W

private abbrev NativeJetMap (d : ℕ) :=
  @JetCLM (EuclideanMidpointRigidity.Cubic d) (OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) inferInstance inferInstance

private def boundedReadout {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (read : F → G)
    (add : ∀ x y, read (x+y) = read x + read y)
    (smul : ∀ (r : ℝ) x, read (r • x) = r • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) : F →L[ℝ] G :=
  let L : F →ₗ[ℝ] G := { toFun := read, map_add' := add, map_smul' := smul }
  L.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)


private def tensorMap (d : ℕ) : MidpointCatalogJets.NativeJetMap d :=
  @boundedReadout (Cubic d) (ConnectionTensor d) (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)


private theorem linear_fderiv_value {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : F →L[ℝ] V) (G : E → F) (p v : E) (smooth : ContDiffAt ℝ ∞ G p) :
    fderiv ℝ (L ∘ G) p v = L (fderiv ℝ G p v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp p (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv v


end MidpointCatalogJets
end

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
open OMA.S_arxiv_2609_07551
namespace MidpointCatalogJets

/-- Symmetrized spatial derivative at a list of directions. -/
def symmetricJet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V) (p : E) (dirs : List E) : V :=
  (Fintype.card (Equiv.Perm (Fin dirs.length)) : ℝ)⁻¹ •
    ∑ π : Equiv.Perm (Fin dirs.length), iteratedFDeriv ℝ dirs.length F p (dirs.get ∘ π)

/-- Sixth-order vector for the four operation arities in the midpoint expansion. -/
def sixthValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (node : List E → E → E → E) (h : E) : E :=
  let opK := node []
  let opJ := fun p ↦ node [p]
  let opH := fun p q ↦ node [p,q]
  let opT := fun p q r ↦ node [p,q,r]
  let affineRows : List (ℚ × E) :=
    let k := opK h h
    let l := opK h k
    let m := opK h l
    let n := opK k k
    let L := opK h
    let U := opJ h k h
    let V := opJ k h h
    let T := opJ h h h
    [
      (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
      (2,L (opK k T)), (4,L (opJ h l h)), (12,L (opJ h k k)),
      (-18,L (opJ k k h)), (-6,L (opJ l h h)),
      (12,opK k (L T)), (-16,opK k U), (26,opK k V), (-12,opK l T),
      (24,opJ h m h), (-8,opJ h n h), (-4,opJ h l k),
      (-32,opJ k l h), (9,opJ k k k), (12,opJ l k h),
      (-22,opJ m h h), (14,opJ n h h)]
  let higherRows : List (ℚ × E) :=
    let k := opK h h
    let U := opJ h h h
    let V := opH h h h h
    let W := opT h h h h h
    [
      (1/90,opK h W), (-1/45,opJ h h V), (7/180,opJ V h h),
      (-1/180,opH h h h U), (1/60,opH h U h h),
      (-1/45,opT h h h h k), (1/40,opT h h k h h)]

  ((1 / 180 : ℚ) : ℝ) • (affineRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
    (higherRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum

def sixthTensor {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (p h : OMA.S_arxiv_2609_07551.Space d) : OMA.S_arxiv_2609_07551.Space d :=
  sixthValue (fun dirs u v ↦ symmetricJet B p dirs u v) h

private theorem registeredRows_iff {d : ℕ} (op : List (Space d) → ConnectionTensor d) (h : Space d) :
    (
      let X := op
      let K := X []
      let J a := X [a]
      let H a b := X [a,b]
      let T a b c := X [a,b,c]
      let k := K h h
      let l := K h k
      let m := K h l
      let n := K k k
      let L := K h
      let U := J h k h
      let V := J k h h
      let t := J h h h
      let v := H h h h h
      let w := T h h h h h
      let sum (r : List (ℚ × Space d)) := (r.map fun i ↦ (i.1 : ℝ) • i.2).sum
      ((1/180 : ℚ) : ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),
        (2,L (K k t)),(4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),
        (12,K k (L t)),(-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),
        (-4,J h l k),(-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),(1/60,H h t h h),
        (-1/45,T h h h h k),(1/40,T h h k h h)] = 0) ↔ sixthValue (fun s v w ↦ op s v w) h = 0 := Iff.rfl

private theorem registeredRows_from_local_parts {d : ℕ}
    (h : Space d) (X : List (Space d) → ConnectionTensor d)
    (K : ConnectionTensor d) (J : Space d → ConnectionTensor d)
    (H : Space d → Space d → ConnectionTensor d)
    (T : Space d → Space d → Space d → ConnectionTensor d)
    (k l m n : Space d) (L : Space d →L[ℝ] Space d)
    (U V t v w : Space d) (sum : List (ℚ × Space d) → Space d)
    (hK : K = X []) (hJ : J = fun a ↦ X [a])
    (hH : H = fun a b ↦ X [a,b]) (hT : T = fun a b c ↦ X [a,b,c])
    (hk : k = K h h) (hl : l = K h k) (hm : m = K h l) (hn : n = K k k)
    (hL : L = K h) (hU : U = J h k h) (hV : V = J k h h)
    (ht : t = J h h h) (hv : v = H h h h h) (hw : w = T h h h h h)
    (hSum : sum = fun r ↦ (r.map fun i ↦ (i.1 : ℝ) • i.2).sum)
    (zero : sixthValue (fun s a b ↦ X s a b) h = 0) :
    ((1/180 : ℚ) : ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),
        (2,L (K k t)),(4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),
        (12,K k (L t)),(-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),
        (-4,J h l k),(-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),(1/60,H h t h h),
        (-1/45,T h h h h k),(1/40,T h h k h h)] = 0 := by
  subst sum
  subst w
  subst v
  subst t
  subst V
  subst U
  subst L
  subst n
  subst m
  subst l
  subst k
  subst T
  subst H
  subst J
  subst K
  exact (registeredRows_iff X h).mpr zero


def quarticTensor {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) : Space d :=
  2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h -
    4 • (fderiv ℝ B p h) h (B p h h)

end MidpointCatalogJets

end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

private theorem realize_product_default (D : Derivatives d) (z : (Space d))
    (ps : List Tree) (u v fallback : Tree) (hs : ps.length ≤ 4) :
    ((product ps u v).getD fallback).realize D z =
      K (listForm D (ps.map (Tree.realize D z))) (u.realize D z) (v.realize D z) := by
  obtain ⟨w,hw⟩ := product_exists ps u v hs
  simpa only [hw,Option.getD_some] using product_realize hw D z

theorem canonical_realize (t : Tree) (D : Derivatives d) (z : (Space d)) :
    (canonical t).realize D z = t.realize D z := by
  induction t <;> simp [canonical, realize_product_default, Tree.realize, *]

theorem value_literal (rows : List (ℚ × Tree)) (D : Derivatives d) (z : (Space d)) (t : ℝ) :
    value (literal rows) (Tree.realize D z) t =
      (rows.map (fun q ↦ (q.1:ℝ) • q.2.realize D z)).sum := by
  simp [literal,value,Term.value,List.map_map,Function.comp_def,canonical_realize]

end EuclideanMidpointRigidity.Jet
end
end


noncomputable section
open Set
open scoped ContDiff
namespace MidpointCatalogJets

theorem symmetricJet_map {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {F : E → V} {p : E} (hF : ContDiffAt ℝ ∞ F p) (dirs : List E) :
    symmetricJet (L ∘ F) p dirs = L (symmetricJet F p dirs) := by
  classical
  unfold symmetricJet
  rw [map_smul, map_sum, L.iteratedFDeriv_comp_left hF (by
    first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | simp)] <;> rfl

end MidpointCatalogJets
end

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet
variable {d : ℕ}

theorem sixth_value_as_tensor_table (D : Derivatives d) (h : Space d) :
    value affineSixth (Tree.realize D h) 0 + value higherSixth (Tree.realize D h) 0 =
      MidpointCatalogJets.sixthValue (fun ps u v ↦ K (listForm D ps) u v) h := by
  rw [affineSixth, value_scale, value_literal, higherSixth, value_literal] <;> rfl

theorem listForm_eq_symmetricJet (F : Space d → Cubic d) (p : Space d) (dirs : List (Space d)) :
    listForm (fieldDerivatives F p) dirs = MidpointCatalogJets.symmetricJet F p dirs :=
  symmetricPart_apply (iteratedFDeriv ℝ dirs.length F p) dirs.get

private def checkedNativeNode (F : Space d → Cubic d) (p : Space d) :
    List (Space d) → Space d → Space d → Space d :=
  fun ds u v ↦ K (listForm (fieldDerivatives F p) ds) u v

private def checkedCatalogNode
    (G : Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d) (p : Space d) :
    List (Space d) → Space d → Space d → Space d :=
  fun ds u v ↦ MidpointCatalogJets.symmetricJet G p ds u v

private theorem transportCheckedNodes {D A B U V W : Type*}
    (n s : D → A) (c : D → B) (f : A → B)
    (k : A → U → V → W) (b : B → U → V → W)
    (hn : ∀ i, n i = s i) (hc : ∀ i, c i = f (s i))
    (he : ∀ z u v, b (f z) u v = k z u v) :
    (fun i u v ↦ k (n i) u v) = (fun i u v ↦ b (c i) u v) := by
  funext i u v
  exact (congrArg (fun z ↦ k z u v) (hn i)).trans
    ((he (s i) u v).symm.trans (congrArg (fun z ↦ b z u v) (hc i).symm))

private abbrev checkedCatalogJet_mapPoint (d : ℕ) :=
  @MidpointCatalogJets.symmetricJet_map (Space d) (Cubic d)
    (OMA.S_arxiv_2609_07551.ConnectionTensor d) inferInstance inferInstance
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) inferInstance inferInstance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6400000 in
private theorem checkedNativeNode_map
    (L : MidpointCatalogJets.NativeJetMap d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    checkedNativeNode F p = checkedCatalogNode (L ∘ F) p :=
  @transportCheckedNodes (List (Space d)) (Cubic d)
    (OMA.S_arxiv_2609_07551.ConnectionTensor d) (Space d) (Space d) (Space d)
    (listForm (fieldDerivatives F p)) (MidpointCatalogJets.symmetricJet F p)
    (MidpointCatalogJets.symmetricJet (L ∘ F) p) (fun z ↦ L z)
    (fun z u v ↦ K z u v) (fun z u v ↦ z u v)
    (listForm_eq_symmetricJet F p) (@checkedCatalogJet_mapPoint d L F p smooth) evaluate

private theorem checkedNativeEndpoint (F : Space d → Cubic d) (p h : Space d) :
    value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0 =
        MidpointCatalogJets.sixthValue (checkedNativeNode F p) h := by
  unfold checkedNativeNode
  exact sixth_value_as_tensor_table (fieldDerivatives F p) h

private theorem checkedSixthEndpoint
    (G : Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d) (p h : Space d) :
    MidpointCatalogJets.sixthValue (checkedCatalogNode G p) h =
      MidpointCatalogJets.sixthTensor G p h := by
  unfold MidpointCatalogJets.sixthTensor checkedCatalogNode
  rfl

private theorem transportSixthNode {A N : Type*} (x y : A) (f : N → A) (n m : N)
    (hx : x = f n) (hn : n = m) (hy : f m = y) : x = y :=
  hx.trans ((congrArg f hn).trans hy)

section

set_option maxHeartbeats 1600000 in
theorem sixth_value_as_catalog_tensor
    (L : MidpointCatalogJets.NativeJetMap d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p h : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0 =
        MidpointCatalogJets.sixthTensor (L ∘ F) p h :=
  transportSixthNode (A := Space d) (N := List (Space d) → Space d → Space d → Space d)
    (value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0)
    (MidpointCatalogJets.sixthTensor (L ∘ F) p h)
    (fun op ↦ MidpointCatalogJets.sixthValue op h)
    (checkedNativeNode F p) (checkedCatalogNode (L ∘ F) p)
    (checkedNativeEndpoint F p h)
    (checkedNativeNode_map L evaluate F p smooth)
    (checkedSixthEndpoint (L ∘ F) p h)
end

end EuclideanMidpointRigidity.Jet
end

noncomputable section
open Set Filter
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor)
namespace MidpointCatalogJets
private theorem symmetricJet_congr {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : E → V} {p : E}
    (same : F =ᶠ[𝓝 p] G) (ds : List E) : symmetricJet F p ds = symmetricJet G p ds := by
  unfold symmetricJet
  rw [(same.iteratedFDeriv (𝕜 := ℝ) ds.length).eq_of_nhds]

private theorem sixthTensor_congr {d : ℕ} {F G : Space d → ConnectionTensor d} {p : Space d}
    (same : F =ᶠ[𝓝 p] G) (h : Space d) : sixthTensor F p h = sixthTensor G p h :=
  congrArg (fun node : List (Space d) → Space d → Space d → Space d ↦ sixthValue node h)
    (funext fun ds ↦ funext fun u ↦ funext fun v ↦
      congrArg (fun c : ConnectionTensor d ↦ c u v) (symmetricJet_congr same ds))

end MidpointCatalogJets
end


noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K amplitude LocalMaximizingJet directionProfile_apply
  cubicNormedAddCommGroup cubicNormedSpace)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.H3 := by
  change ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    OMA.S_arxiv_2609_07551.MidpointInvariant Ω B → _
  intro d Ω B openΩ smooth symmetric midpoint
  obtain ⟨C, smoothC, agree⟩ := MidpointCatalogBridge.smooth_lift
    (EuclideanMidpointRigidity.cubicSubspace d) smooth
    (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (symmetric q hq))
  have canonical := MidpointCatalogBridge.canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have jets := EuclideanMidpointRigidity.MidpointJetEquations.of_midpoint openΩ smoothC canonical
  let L := MidpointCatalogJets.tensorMap d
  have coeff (q : Space d) (hq : q ∈ Ω) (v : Space d) :
      (fderiv ℝ C q v : Cubic d).val = fderiv ℝ B q v := by
    have germ : L ∘ C =ᶠ[𝓝 q] B :=
      (show ∀ᶠ x in 𝓝 q, x ∈ Ω from openΩ.mem_nhds hq).mono fun x hx ↦ agree x hx
    exact (@MidpointCatalogJets.linear_fderiv_value (Space d) (Cubic d) (ConnectionTensor d) _ _
      (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _ L C q v
      (smoothC.contDiffAt (openΩ.mem_nhds hq))).symm.trans
      (DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) v)
  have amplitudeRaw (q : Space d) (hq : q ∈ Ω) :
      amplitude (C q) = sSup ((fun z : Space d ↦ inner ℝ (B q z z) z) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, K, agree q hq]
  constructor
  · intro p hp h
    constructor
    · change MidpointCatalogJets.quarticTensor B p h = 0
      simp only [MidpointCatalogJets.quarticTensor, ← coeff p hp, ← agree p hp]
      exact jets.quartic hp h
    · have germ : L ∘ C =ᶠ[𝓝 p] B :=
        (show ∀ᶠ x in 𝓝 p, x ∈ Ω from openΩ.mem_nhds hp).mono fun x hx ↦ agree x hx
      have catalogSixth : MidpointCatalogJets.sixthTensor B p h = 0 :=
        (MidpointCatalogJets.sixthTensor_congr germ h).symm.trans
          ((EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L
            (fun (c : Cubic d) (u v : Space d) ↦ rfl)
            C p h (smoothC.contDiffAt (openΩ.mem_nhds hp))).symm.trans (jets.sixth hp h))
      intro X K J H T k l m n L U V t v w sum
      have hn : X = fun ds ↦ MidpointCatalogJets.symmetricJet B p ds := rfl
      have hz : MidpointCatalogJets.sixthValue (fun s a b ↦ X s a b) h = 0 :=
        (congrArg (fun f : List (Space d) → ConnectionTensor d ↦
          MidpointCatalogJets.sixthValue (fun s a b ↦ f s a b) h = 0) hn).mpr catalogSixth
      exact MidpointCatalogJets.registeredRows_from_local_parts h X K J H T k l m n L U V t v w sum
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
  · intro gate U a openU nonemptyU subU positive level
    have nativeGate : LocalMaximizingJet Ω C := by
      intro W e b openW subW he hb data q hq
      have raw (x : Space d) (hx : x ∈ W) :
          sSup ((fun z : Space d ↦ inner ℝ (B x z z) z) '' closedBall 0 1) = b ∧
          ‖e x‖ = 1 ∧ B x (e x) (e x) = b • e x := by
        obtain ⟨maximum,unit,axis⟩ := data x hx
        refine ⟨(amplitudeRaw x (subW hx)).symm.trans maximum, unit, ?_⟩
        simpa only [K, agree x (subW hx)] using axis
      obtain ⟨stationary,slots⟩ := gate W e b openW subW he hb raw q hq
      refine ⟨Subtype.ext ((coeff q (subW hq) (e q)).trans stationary), ?_⟩
      intro l
      change (fderiv ℝ C q l : Cubic d).val (e q) (e q) = 0
      rw [coeff q (subW hq) l]
      exact slots l
    have height (x : Space d) (hx : x ∈ U) : amplitude (C x) = a :=
      (amplitudeRaw x (subU hx)).trans (level x hx)
    obtain ⟨S,same,nonempty,inside,patch⟩ := EuclideanMidpointRigidity.exists_horizontal_patch
      (nativeGate.mono subU) openU nonemptyU (smoothC.mono subU) (jets.mono subU)
      (fun q hq ↦ EuclideanMidpointRigidity.oriented_endpoint_chart openΩ smoothC canonical (subU hq))
      positive height
    refine ⟨S.domain,S.axis,S.isOpen,nonempty,inside,S.smoothAxis,?_⟩
    intro q hq
    have equal : (S.field q).val = B q := by rw [same]; exact agree q (subU (inside hq))
    have equalDeriv (l : Space d) : (fderiv ℝ S.field q l : Cubic d).val = fderiv ℝ B q l := by
      rw [same]
      exact coeff q (subU (inside hq)) l
    have maximal : amplitude (S.field q) = S.a q :=
      EuclideanMidpointRigidity.amplitude_eq_of_unit_max (S.unit q hq) (S.positive q hq).le
        (patch.maximizes q hq) rfl
    have value : S.a q = a := maximal.symm.trans (by rw [same]; exact height q (inside hq))
    refine ⟨S.unit q hq, ?_, ?_, ?_, ?_⟩
    · have property := S.critical q hq
      change (S.field q).val (S.axis q) (S.axis q) = S.a q • S.axis q at property
      simpa only [equal, value] using property
    · have property := S.lift q hq
      change fderiv ℝ S.axis q (S.axis q) =
        (2*S.a q)⁻¹ • (fderiv ℝ S.field q (S.axis q) : Cubic d).val (S.axis q) (S.axis q) at property
      simpa only [equalDeriv, value] using property
    · intro z hz
      have property := patch.maximizes q hq z hz
      change inner ℝ ((S.field q).val z z) z ≤ S.a q at property
      simpa only [equal, value] using property
    · intro l
      have ten (z : Space d) : (10 : ℝ) • z = (10 : ℕ) • z := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 10 z)
      have two (z : Space d) : (2 : ℝ) • z = (2 : ℕ) • z := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 2 z)
      have property := patch.horizontal q hq l
      simpa only [EuclideanMidpointRigidity.Horizontal.transport, EuclideanMidpointRigidity.Horizontal.tenShift,
        EuclideanMidpointRigidity.Horizontal.doubleShift, K, equal, value, ten, two] using property
end
