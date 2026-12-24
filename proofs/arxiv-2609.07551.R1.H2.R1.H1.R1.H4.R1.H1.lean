import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1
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

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_smul_left (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c (r • u) v = r • K c u v := by simp [K]

end EuclideanMidpointRigidity
end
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

end PathContraction

def affinePhase (P Q : (Space dim)) : (PhaseCurve dim) :=
  ⟨fun t => (P + (t : ℝ) • (Q - P), Q - P), by fun_prop⟩

end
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

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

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

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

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

def listForm (B : ∀ k, SpatialForm U V k) (vs : List U) : V :=
  symmetricPart (B vs.length) vs.get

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

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Term.value (m : Term) (f : Tree → V) (t : ℝ) : V :=
  ((m.coeff:ℝ)*t^m.power) • f m.tree

def value (p : TimePolynomial) (f : Tree → V) (t : ℝ) : V :=
  (p.map (fun m ↦ m.value f t)).sum

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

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

def fieldDerivatives (C : (Space d) → (Cubic d)) (p : (Space d)) : Derivatives d :=
  fun k ↦ iteratedFDeriv ℝ k C p

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def directional (f : E → F) (w : E) (p : E) := fderiv ℝ f p w

def directions (f : E → F) : List E → E → F
  | [] => f
  | w::ws => directional (directions f ws) w

namespace directions

end directions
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

variable [CompleteSpace E]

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

end SmoothEndpointFamily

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
  fixedHeight : ∃ a : ℝ, ∀ p ∈ domain, amplitude (field p) = a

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
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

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

def doubleShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (2:ℝ) • K c h v+a • v
def tenShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (10:ℝ) • K c h v-(2*a) • v
def transport (c : (Cubic d)) (h : (Space d)) (a : ℝ) (l : (Space d)) := tenShift c h a (doubleShift c h a l)

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

structure HorizontalPatch (S : LiftedSection d) : Prop where
  maximizes : ∀ q ∈ S.domain, S.Maximizes q
  charts : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)
  horizontal : ∀ q ∈ S.domain, ∀ l, fderiv ℝ S.axis q (Horizontal.transport (S.field q) (S.axis q) (S.a q) l)=0
  rawAxial : ∀ q ∈ S.domain, fderiv ℝ S.field q (S.axis q) = 0

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def idempotent (p : (Space d)) := (S.a p)⁻¹ • S.axis p

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

def InactiveThrough (S : LiftedSection d) (n : ℕ) := ∀ xs : List (Space d), xs.length≤ n →
  ∀ q ∈ S.domain, fderiv ℝ S.field q (directions S.axis xs q)=0

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def fixedDirections (C : (Space d) → (Cubic d)) (W : Set (Space d)) : Submodule ℝ (Space d) where
  carrier := {z | ∀ p ∈ W, fderiv ℝ C p z=0 ∧ ∀ l v, K (fderiv ℝ C p l) z v=0}
  zero_mem' := by simp [K]
  add_mem' := by
    intro a b ha hb p hp
    obtain ⟨h₁,h₂⟩ := ha p hp
    obtain ⟨h₃,h₄⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).add_mem h₁ h₃, fun l v ↦ by rw [K_add_left,h₂,h₄,add_zero]⟩
  smul_mem' := by
    intro a b hb p hp
    obtain ⟨h₁,h₂⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).smul_mem a h₁, fun l v ↦ by rw [K_smul_left,h₂,smul_zero]⟩

end EuclideanMidpointRigidity

end
end


noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
class ScalarJetAmplitude : Prop where
  constant : ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a
end EuclideanMidpointRigidity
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

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

section

end

variable {d : ℕ}

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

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

variable {dim : ℕ}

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

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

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

theorem MidpointJetEquations.of_midpoint {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hm : LocalMidpointInvariance Ω C) :
    MidpointJetEquations Ω C :=
  ⟨QuarticOn.of_midpoint hΩ (hC.of_le (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)) hm,
    fun _ hp z ↦ sixth_obstruction_of_localMidpointInvariance hΩ hC hm hp z⟩

end EuclideanMidpointRigidity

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

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

section

end

variable {d : ℕ}

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

end EuclideanMidpointRigidity
end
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

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem hasDerivAt_critical_value {c : ℝ → (Cubic d)} {e : ℝ → (Space d)} {t a : ℝ} {c' : (Cubic d)} {e' : (Space d)}
    (hc : HasDerivAt c c' t) (he : HasDerivAt e e' t) (hunit : ∀ᶠ s in 𝓝 t, ‖e s‖=1)
    (hcrit : K (c t) (e t) (e t)=a • e t) :
    HasDerivAt (fun s ↦ ⟪K (c s) (e s) (e s),e s⟫_ℝ) ⟪K c' (e t) (e t),e t⟫_ℝ t := by
  have hs : ∀ᶠ s in 𝓝 t, ⟪e s,e s⟫_ℝ =1 := hunit.mono fun s h ↦ by
    rw [real_inner_self_eq_norm_sq,h,one_pow]
  have hd : HasDerivAt (fun s ↦ ⟪e s,e s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hs
  have htan := (he.inner ℝ he).unique hd
  have hcomm : ⟪e t,e'⟫_ℝ =⟪e',e t⟫_ℝ := real_inner_comm _ _
  have h₀ : ⟪e',e t⟫_ℝ =0 := by rw [hcomm] at htan; linarith
  have hcross : ⟪K (c t) (e t) e',e t⟫_ℝ =0 := by
    rw [K_selfAdjoint,hcrit,real_inner_smul_right,h₀,mul_zero]
  have h := (hasDerivAt_K hc he he).inner ℝ he
  simpa only [inner_add_left,K_symm (c t) e' (e t),hcross,hcrit,
    real_inner_smul_left,hcomm,h₀,mul_zero,add_zero,zero_add] using h

end EuclideanMidpointRigidity
end
end


section

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem K_zero_left' (c : (Cubic d)) (h : (Space d)) : K c 0 h = 0 := by simp [K]
private theorem K_zero_right' (c : (Cubic d)) (h : (Space d)) : K c h 0 = 0 := by simp [K]

theorem hasDerivAt_obstruction {c : ℝ → (Cubic d)} {j : ℝ → (Space d) →L[ℝ] (Cubic d)}
    {c' : (Cubic d)} {j' : (Space d) →L[ℝ] (Cubic d)} {t : ℝ}
    (hc : HasDerivAt c c' t) (hj : HasDerivAt j j' t) (h : (Space d)) :
    HasDerivAt (fun s ↦ obstruction (c s) (j s) h)
      (obstruction (c t) j' h + obstruction c' (j t) h) t := by
  have hh := hasDerivAt_const t h
  have hjh : HasDerivAt (fun s ↦ j s h) (j' h) t := by simpa using hj.clm_apply hh
  have hq : HasDerivAt (fun s ↦ K (c s) h h) (K c' h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hc hh hh
  have hu : HasDerivAt (fun s ↦ K (j s h) h h) (K (j' h) h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hjh hh hh
  have h₁ := (hasDerivAt_K hc hh hu).const_smul (2:ℝ)
  have h₂ := (hasDerivAt_K (hj.clm_apply hq) hh hh).const_smul (5:ℝ)
  have h₃ := (hasDerivAt_K hjh hh hq).const_smul (4:ℝ)
  have hv := (h₁.add h₂).sub h₃
  simp only [obstruction, ← Nat.cast_smul_eq_nsmul ℝ]
  convert! hv using 1
  simp only [K_zero_left', K_zero_right', K_add_coeff, add_zero]
  push_cast
  module

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem prolongation_of_quartic {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ 2 C Ω) (hm : QuarticOn Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (l h : (Space d)) :
    obstruction (C p) ((fderiv ℝ (fderiv ℝ C) p) l) h +
      obstruction ((fderiv ℝ C p) l) (fderiv ℝ C p) h = 0 := by
  let line := fun s : ℝ ↦ p+s • l
  have hline : HasDerivAt line l 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have h₀ : line 0 = p := by simp [line]
  have hC := smooth.contDiffAt (hΩ.mem_nhds hp)
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) p := hC.fderiv_right (by norm_num)
  have hc := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hd := hasDerivAt_obstruction hc hj h
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), line s ∈ Ω :=
    hline.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hz : HasDerivAt (fun s ↦ obstruction (C (line s)) (fderiv ℝ C (line s)) h) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq
      (hnear.mono fun s hs ↦ hm hs h)
  simpa only [Function.comp_apply, h₀] using hd.unique hz

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contDiffOn_sectionValue {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)}
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) : ContDiffOn ℝ ∞ (sectionValue C e) Ω := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) Ω := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hC
  exact ((hi.clm_apply he).clm_apply he).inner ℝ he

private theorem line_derivative (p l : (Space d)) : HasDerivAt (fun t : ℝ ↦ p+t • l) l 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p

theorem sectionValue_gradient {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) {p : (Space d)} (hp : p ∈ Ω) {a : ℝ}
    (hc : K (C p) (e p) (e p)=a • e p) (l : (Space d)) :
    ⟪gradient (sectionValue C e) p,l⟫_ℝ = ⟪K (fderiv ℝ C p l) (e p) (e p),e p⟫_ℝ := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have hA := hasDerivAt_critical_value dC de (hnear.mono fun t ht ↦ hunit _ ht)
    (by simpa only [Function.comp_apply,h₀] using hc)
  have hF := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  rw [inner_gradient_left]
  simpa only [Function.comp_apply,h₀] using hF.unique hA

theorem critical_section_differential {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    sectionValue C e p • fderiv ℝ e p l - (2:ℝ) • K (C p) (e p) (fderiv ℝ e p l) =
      K (fderiv ℝ C p l) (e p) (e p) - (fderiv ℝ (sectionValue C e) p l) • e p := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have dA := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have lhs := hasDerivAt_K dC de de
  have rhs := dA.smul de
  have h := lhs.unique (rhs.congr_of_eventuallyEq (hnear.mono fun t ht ↦ hc _ ht))
  simp only [Function.comp_apply,h₀,K_symm (C p) (fderiv ℝ e p l) (e p)] at h
  linear_combination (norm := module) -h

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

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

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

theorem amplitude_eq_zero_iff (c : (Cubic d)) : amplitude c=0 ↔ c=0 := by
  constructor
  · intro ha
    have hub (z : (Space d)) (hz : ‖z‖=1) : ⟪K c z z,z⟫_ℝ ≤ 0 := by
      rw [← ha,← directionProfile_apply]
      exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c
    have hz (z : (Space d)) : K c z z=0 := by
      apply norm_le_zero_iff.mp
      simpa using cubic_diagonal_norm_bound c 0 le_rfl hub z
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h := hz (u+v)
    simp only [K_add_left,K_add_right,hz u,hz v,K_symm c v u,zero_add,add_zero] at h
    change K c u v=0
    simpa using (show (2:ℝ) • K c u v=0 by simpa [two_smul] using h)
  · rintro rfl
    obtain ⟨z,_,he,_⟩ := exists_maximizing_direction (0:(Cubic d))
    simpa [directionProfile_apply,K] using he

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

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace directions

theorem smooth {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (xs : List E) :
    ContDiffOn ℝ ∞ (directions f xs) W := by
  induction xs with
  | nil => exact hf
  | cons w ws ih => exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem add {W : Set E} {f g : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W)
    (xs : List E) : EqOn (directions (fun x ↦ f x+g x) xs) (fun x ↦ directions f xs x+directions g xs x) W := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    have df := (((smooth hW hf ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have dg := (((smooth hW hg ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn).trans (df.fun_add dg).fderiv) w

theorem zero (xs : List E) : directions (fun _ : E ↦ (0:F)) xs=fun _ ↦ 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih => funext p; simp [directions,ih,directional]

end directions
end EuclideanMidpointRigidity

end
end









section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem obstruction_smul_coeff (s : ℝ) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (w : (Space d)) :
    obstruction (s • c) J w=s • obstruction c J w := by
  simp only [obstruction,K_smul_coeff,map_smul,K_smul_right]
  module

end EuclideanMidpointRigidity
end
end




section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem first_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    (2:ℝ) • K c z U + (2:ℝ) • B (R z) + (4:ℝ) • B (Z z) +
      (10:ℝ) • R (B z) + (6*a) • Z z - (4*a) • R z - (8:ℝ) • Z (B z) = 0 := by
  let y := fun t : ℝ ↦ e+t • z
  have hy : HasDerivAt y z 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add e
  have h₀ : y 0=e := by simp [y]
  have hj := J.hasFDerivAt.comp_hasDerivAt 0 hy
  have hq := hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy
  have hu := hasDerivAt_K hj hy hy
  have ht₁ := (hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hu).fun_const_smul (2:ℝ)
  have ht₂ := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).fun_const_smul (5:ℝ)
  have ht₃ := (hasDerivAt_K hj hy hq).fun_const_smul (4:ℝ)
  have hd := (ht₁.fun_add ht₂).fun_sub ht₃
  have hz : HasDerivAt (fun t ↦ obstruction c J (y t)) 0 0 := by
    simpa only [hE] using hasDerivAt_const (0:ℝ) (0:(Space d))
  have hh := hd.unique (by simpa [obstruction,← Nat.cast_smul_eq_nsmul ℝ] using hz)
  have hzero (u v : (Space d)) : K (0:(Cubic d)) u v=0 := rfl
  simp only [Function.comp_apply,h₀,he,hzero,zero_add,map_add,map_smul,K_add_coeff,K_add_right,
    K_smul_coeff,K_smul_right,K_symm _ z e] at hh
  dsimp only
  linear_combination (norm := module) hh

private theorem second_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let k := K c z z
    (2:ℝ) • K c z (R z+(2:ℝ) • Z z) +
      (2:ℝ) • B (K (J e) z z + (2:ℝ) • K (J z) e z) +
      (5:ℝ) • R k + (20:ℝ) • K (J (B z)) e z + (5*a) • K (J e) z z -
      (4*a) • K (J z) e z - (8:ℝ) • K (J z) e (B z) -
      (8:ℝ) • K (J e) z (B z) - (4:ℝ) • Z k = 0 := by
  have h₁ := hE (e+z)
  have h₂ := hE (e-z)
  have h₃ := hE e
  have h₄ := hE z
  dsimp only
  simp only [obstruction,sub_eq_add_neg,map_add,map_neg,map_smul,K_add_coeff,K_add_left,
    K_add_right,K_neg_coeff,K_neg_left,K_neg_right,K_smul_coeff,K_smul_right,
    K_symm _ z e,he,← Nat.cast_smul_eq_nsmul ℝ] at h₁ h₂ h₃ h₄ ⊢
  push_cast at h₁ h₂ h₃ h₄
  linear_combination (norm := module) (1/2:ℝ) • h₁ + (1/2:ℝ) • h₂ - h₃ - h₄

private theorem inner_axis_pair (c : (Cubic d)) (e x y : (Space d)) :
    ⟪K c x y,e⟫_ℝ =⟪K c e x,y⟫_ℝ := by
  rw [K_selfAdjoint,K_symm c x e,real_inner_comm]

theorem second_quartic_normal_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    let k := K c z z
    20*⟪R (B z),z⟫_ℝ -6*⟪B z,R z⟫_ℝ +(7*a)*⟪Z z,z⟫_ℝ -
      4*⟪Z z,B z⟫_ℝ +5*⟪R k,e⟫_ℝ -4*⟪U,k⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ) (second_quartic_test he hE z)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,
    inner_axis_pair _ e,he,inner_add_right,real_inner_smul_right,real_inner_smul_left] at h
  rw [show ⟪e,K (J e) z z⟫_ℝ =⟪K (J e) z z,e⟫_ℝ from real_inner_comm _ _,
    show ⟪e,K (J z) e z⟫_ℝ =⟪K (J z) e z,e⟫_ℝ from real_inner_comm _ _] at h
  simp only [inner_axis_pair _ e] at h
  rw [show ⟪K c e z,K (J e) e z⟫_ℝ =⟪K (J e) e z,K c e z⟫_ℝ from real_inner_comm _ _,
    show ⟪K (J z) e e,K c e z⟫_ℝ =⟪K c e z,K (J z) e e⟫_ℝ from real_inner_comm _ _] at h
  linear_combination (norm := ring_nf) h

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem eigenpair_vector_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (2*s+10*b-4*a)*⟪K (J x) e e,y⟫_ℝ +(4*s+6*a-8*b)*⟪K (J e) e x,y⟫_ℝ +
      2*⟪U,K c x y⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,y⟫_ℝ) (first_quartic_test hc hE x)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,hx,map_smul,
    K_smul_coeff,K_smul_right,K_selfAdjoint c e _ y,hy,real_inner_smul_right,
    K_selfAdjoint c x _ y] at h
  linarith only [h]

theorem eigenpair_normal_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e g x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hg : ∀ l, ⟪K (J l) e e,e⟫_ℝ =⟪g,l⟫_ℝ)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (20*b-6*s)*⟪K (J x) e e,y⟫_ℝ + (20*s-6*b)*⟪K (J y) e e,x⟫_ℝ +
      (14*a-4*(b+s))*⟪K (J e) e x,y⟫_ℝ + 10*⟪g,K c x y⟫_ℝ - 8*⟪U,K c x y⟫_ℝ =0 := by
  have h := second_quartic_normal_test hc hE (x+y)
  have h₁ := second_quartic_normal_test hc hE x
  have h₂ := second_quartic_normal_test hc hE y
  dsimp only at h h₁ h₂ ⊢
  have hz : ⟪K (J e) e y,x⟫_ℝ =⟪K (J e) e x,y⟫_ℝ := by
    rw [K_selfAdjoint,real_inner_comm]
  simp only [K_add_left,K_add_right,map_add,K_add_coeff,inner_add_left,inner_add_right,
    K_symm c y x,hx,hy,map_smul,K_smul_coeff,real_inner_smul_left,real_inner_smul_right,hg,hz,
    show ⟪x,K (J y) e e⟫_ℝ =⟪K (J y) e e,x⟫_ℝ from real_inner_comm _ _,
    show ⟪y,K (J x) e e⟫_ℝ =⟪K (J x) e e,y⟫_ℝ from real_inner_comm _ _] at h h₁ h₂
  linear_combination h-h₁-h₂

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

namespace LiftedSection
variable (S : LiftedSection d)

def cubic (p : (Space d)) := (S.a p)⁻¹ • S.field p
theorem normalized_eigenvector {p : (Space d)} (hp : p ∈ S.domain) {f : (Space d)} {s : ℝ}
    (hf : K (S.field p) (S.axis p) f=(s*S.a p) • f) :
    K (S.cubic p) (S.axis p) f=s • f := by
  simp only [cubic,K_smul_coeff,hf,smul_smul]
  rw [mul_left_comm,inv_mul_cancel₀ (show S.a p≠0 from (S.positive p hp).ne'),mul_one]

theorem normalized_axis {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.cubic p) (S.axis p) (S.axis p)=(1:ℝ) • S.axis p :=
  S.normalized_eigenvector hp (by simpa only [a,one_mul] using S.critical p hp)

end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Submodule
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

theorem extend_orthonormal_eigenvectors {d : ℕ} {ι : Type*} [Fintype ι]
    (T : Space d →ₗ[ℝ] Space d) (hT : T.IsSymmetric) (f : ι → Space d) (a : ι → ℝ)
    (hf : Orthonormal ℝ f) (he : ∀ i, T (f i)=a i • f i) :
    ∃ (n : ℕ) (B : OrthonormalBasis (ι ⊕ Fin n) ℝ (Space d)) (s : Fin n → ℝ),
      (∀ i, B (.inl i)=f i) ∧ ∀ i, T (B (.inr i))=s i • B (.inr i) := by
  classical
  let P := span ℝ (range f)
  have hP : ∀ z ∈ P, T z ∈ P := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [he]
      exact P.smul_mem _ (subset_span (mem_range_self i))
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul r x _ hx => simpa using P.smul_mem r hx
  have hi : ∀ z ∈ Pᗮ, T z ∈ Pᗮ := by
    intro z hz
    apply (P.mem_orthogonal _).2
    intro w hw
    rw [← hT w z]
    exact P.inner_right_of_mem_orthogonal (hP w hw) hz
  let n := Module.finrank ℝ Pᗮ
  let H := hT.restrict_invariant hi
  let V : OrthonormalBasis (Fin n) ℝ Pᗮ := H.eigenvectorBasis rfl
  let s : Fin n → ℝ := H.eigenvalues rfl
  let F : ι ⊕ Fin n → Space d := Sum.elim f (fun i ↦ (V i : Space d))
  have horth (i : ι) (j : Fin n) : ⟪f i,(V j : Space d)⟫_ℝ =0 :=
    P.inner_right_of_mem_orthogonal (subset_span (mem_range_self i)) (V j).property
  have hon : Orthonormal ℝ F := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [F] using orthonormal_iff_ite.mp hf i j
      | inr j => simpa [F] using horth i j
    | inr i =>
      cases j with
      | inl j => simpa [F] using (inner_eq_zero_symm.mp (horth j i))
      | inr j =>
        have h := orthonormal_iff_ite.mp V.orthonormal i j
        simpa [F,Submodule.coe_inner] using h
  let Q := span ℝ (range F)
  have hpq : P≤ Q := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact subset_span (mem_range_self (f := F) (Sum.inl i)))
  have hq : Pᗮ≤ Q := by
    intro w hw
    let z : Pᗮ := ⟨w,hw⟩
    have h := congrArg (fun w : Pᗮ ↦ (w : Space d)) (V.sum_repr z)
    change (∑ i, V.repr z i • V i : Pᗮ).val=w at h
    rw [Submodule.coe_sum] at h
    rw [← h]
    exact Q.sum_mem fun i _ ↦ Q.smul_mem _ (subset_span (mem_range_self (f := F) (Sum.inr i)))
  have htop : ⊤≤ Q := by rw [← P.isCompl_orthogonal.sup_eq_top]; exact sup_le hpq hq
  let B := OrthonormalBasis.mk hon htop
  have hB : ⇑B=F := OrthonormalBasis.coe_mk _ _
  refine ⟨n,B,s,fun i ↦ congrFun hB (.inl i),?_⟩
  intro i
  rw [congrFun hB (.inr i)]
  exact congrArg (fun w : Pᗮ ↦ (w : Space d)) (H.apply_eigenvectorBasis (n := n) rfl i)

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem cycle_slots (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v v,e⟫_ℝ = ⟪K c e v,v⟫_ℝ := by
  rw [K_selfAdjoint, K_symm c v e, real_inner_comm]

private theorem cubic_even_part (c : (Cubic d)) (e v : (Space d)) (s t : ℝ) :
    let P := fun x : (Space d) ↦ ⟪K c x x,x⟫_ℝ
    P (s • e + t • v) + P (s • e + (-t) • v) =
      2*s^3*P e + 6*s*t^2*⟪K c e v,v⟫_ℝ := by
  dsimp only
  simp only [K_add_left, K_add_right, K_smul_left, K_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    K_symm c v e, cycle_slots c e v]
  ring

theorem maximizing_axis_spectral_bounds {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖=1 → ⟪K c u u,u⟫_ℝ ≤ a) {e v : (Space d)}
    (he : ‖e‖=1) (hv : ‖v‖=1) (hort : ⟪e,v⟫_ℝ =0) (hmax : ⟪K c e e,e⟫_ℝ =a) :
    -a ≤ ⟪K c e v,v⟫_ℝ ∧ ⟪K c e v,v⟫_ℝ ≤ a/2 := by
  let b := ⟪K c e v,v⟫_ℝ
  have hnorm (z : (Space d)) := cubic_diagonal_norm_bound c a ha diag z
  have hlow := real_inner_le_norm (-K c v v) e
  rw [inner_neg_left, norm_neg, he, mul_one, cycle_slots] at hlow
  have hnv : ‖K c v v‖ ≤ a := by simpa [hv] using hnorm v
  refine ⟨by linarith,?_⟩
  let y := fun t : ℝ ↦ (1-t^2) • e + (2*t) • v
  have hlen (t : ℝ) : ‖y t‖ = 1+t^2 := by
    have h := norm_add_sq_real ((1-t^2) • e) ((2*t) • v)
    simp only [real_inner_smul_left, real_inner_smul_right, hort, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he, hv, mul_one, sq_abs] at h
    change ‖(1-t^2) • e+(2*t) • v‖ = 1+t^2
    nlinarith [norm_nonneg (y t), sq_nonneg t, sq_nonneg (t^2)]
  have hside (t : ℝ) : ⟪K c (y t) (y t),y t⟫_ℝ ≤ a*(1+t^2)^3 := by
    calc
      _ ≤ ‖K c (y t) (y t)‖ * ‖y t‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖y t‖^2) * ‖y t‖ := mul_le_mul_of_nonneg_right (hnorm _) (norm_nonneg _)
      _ = _ := by rw [hlen]; ring
  have heven (t : ℝ) : (1-t^2)^3*a + 12*(1-t^2)*t^2*b ≤ a*(1+t^2)^3 := by
    have h := cubic_even_part c e v (1-t^2) (2*t)
    dsimp only at h
    rw [hmax] at h
    have h₂ := hside (-t)
    simp only [y, neg_sq, mul_neg] at h₂
    have h₁ := hside t
    dsimp [y] at h₁
    dsimp [b]
    linarith only [h,h₁,h₂]
  have hdiv (t : ℝ) (ht : 0< t) : 12*(1-t^2)*b ≤ a*(6+2*t^4) := by
    apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_pos ht)
    linarith only [heven t]
  have h₁ : Tendsto (fun t : ℝ ↦ 12*(1-t^2)*b) (𝓝[>] 0) (𝓝 (12*(1-(0:ℝ)^2)*b)) :=
    (show ContinuousAt (fun t : ℝ ↦ 12*(1-t^2)*b) 0 by fun_prop).continuousWithinAt
  have h₂ : Tendsto (fun t : ℝ ↦ a*(6+2*t^4)) (𝓝[>] 0) (𝓝 (a*(6+2*(0:ℝ)^4))) :=
    (show ContinuousAt (fun t : ℝ ↦ a*(6+2*t^4)) 0 by fun_prop).continuousWithinAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hb := le_of_tendsto_of_tendsto h₁ h₂ (hpos.mono fun t ht ↦ hdiv t ht)
  change b ≤ a/2
  linarith only [hb]

end EuclideanMidpointRigidity
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic

variable {d : ℕ}

def term (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out i j k l : (Space d)) : ℝ :=
  2*⟪K c i (K (J j) k l),out⟫_ℝ +5*⟪K (J (K c i j)) k l,out⟫_ℝ -
    4*⟪K (J i) j (K c k l),out⟫_ℝ

private theorem term_diagonal (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out z : (Space d)) :
    term c J out z z z z=⟪obstruction c J z,out⟫_ℝ := by
  simp only [term,obstruction,inner_sub_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left]
  norm_num

private theorem term_add₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o a b j k l : (Space d)) :
    term c J o (a+b) j k l=term c J o a j k l+term c J o b j k l := by
  simp only [term,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i a b k l : (Space d)) :
    term c J o i (a+b) k l=term c J o i a k l+term c J o i b k l := by
  simp only [term,K_add_right,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j a b l : (Space d)) :
    term c J o i j (a+b) l=term c J o i j a l+term c J o i j b l := by
  simp only [term,K_add_right,K_add_left,inner_add_left]; ring

private theorem term_add₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k a b : (Space d)) :
    term c J o i j k (a+b)=term c J o i j k a+term c J o i j k b := by
  simp only [term,K_add_right,inner_add_left]; ring

private theorem term_neg₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o (-i) j k l= -term c J o i j k l := by
  simp only [term,K_neg_left,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i (-j) k l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j (-k) l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,inner_neg_left]; ring

private theorem term_neg₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j k (-l)= -term c J o i j k l := by
  simp only [term,K_neg_right,inner_neg_left]; ring

def row22 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a b b+F a b a b+F a b b a+F b a a b+F b a b a+F b b a a

def row211 {V : Type*} (F : V → V → V → V → ℝ) (a b c : V) :=
  F a a b c+F a a c b+F a b a c+F a c a b+F a b c a+F a c b a+
  F b a a c+F c a a b+F b a c a+F c a b a+F b c a a+F c b a a

theorem row22_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row22 (term c J o) a b=0 := by
  have h (w : (Space d)) : term c J o w w w w=0 := by rw [term_diagonal,hE,inner_zero_left]
  have h₁ := h (a+b)
  have h₂ := h (a+(-b))
  simp only [term_add₁,term_add₂,term_add₃,term_add₄,term_neg₁,term_neg₂,term_neg₃,term_neg₄] at h₁ h₂
  dsimp only [row22]
  linear_combination h₁/2+h₂/2-h a-h b

theorem row211_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b w : (Space d)) :
    row211 (term c J o) a b w=0 := by
  have h₁ := row22_zero hE o a (b+w)
  have h₂ := row22_zero hE o a b
  have h₃ := row22_zero hE o a w
  simp only [row22,term_add₁,term_add₂,term_add₃,term_add₄] at h₁ h₂ h₃
  dsimp only [row211]
  linear_combination h₁-h₂-h₃

def cubicEntry (c : (Cubic d)) (i j k : (Space d)) := ⟪K c i j,k⟫_ℝ
def jetEntry (J : (Space d) →L[ℝ] (Cubic d)) (i j k l : (Space d)) := cubicEntry (J i) j k l

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

theorem cubicEntry_swap₁ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c j i k := by
  simp only [cubicEntry,K_symm c i j]

theorem cubicEntry_swap₂ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c i k j := by
  simp only [cubicEntry,K_selfAdjoint c i j k]
  exact real_inner_comm _ _

theorem jetEntry_swap₁ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l j i k :=
  cubicEntry_swap₁ _ _ _ _

theorem jetEntry_swap₂ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l i k j :=
  cubicEntry_swap₂ _ _ _ _

def row31 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a a b+F a a b a+F a b a a+F b a a a

theorem row31_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row31 (term c J o) a b=0 := by
  have h := row211_zero hE o a a b
  dsimp only [row211,row31] at h ⊢
  linear_combination h/3

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

theorem gradient_zero {p : (Space d)} (hp : p ∈ S.domain) (hmax : ∀ᶠ q in 𝓝 p, S.Maximizes q) : gradient S.a p=0 := by
  obtain ⟨a, hc⟩ := S.fixedHeight
  have agree : S.a =ᶠ[𝓝 p] fun _ ↦ a := by
    filter_upwards [S.isOpen.mem_nhds hp, hmax] with q hq hqmax
    have h := amplitude_eq_of_unit_max (S.unit q hq) (S.positive q hq).le hqmax rfl
    exact h.symm.trans (hc q hq)
  exact agree.gradient_eq.trans (gradient_fun_const p a)

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def displacementLine (p l : (Space d)) (t : ℝ) := p+t • l

@[simp] theorem displacementLine_zero (p l : (Space d)) : displacementLine p l 0=p := by simp [displacementLine]

theorem hasDerivAt_displacementLine (p l : (Space d)) : HasDerivAt (displacementLine p l) l 0 := by
  change HasDerivAt (fun t : ℝ ↦ p+t • l) l 0
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p

theorem differentiableAlongLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Space d) → F} {p : (Space d)} (hf : DifferentiableAt ℝ f p) (l : (Space d)) :
    HasDerivAt (f ∘ displacementLine p l) (fderiv ℝ f p l) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_displacementLine p l) (displacementLine_zero p l).symm

namespace LiftedSection
variable (S : LiftedSection d)

theorem stationary_value {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.a p=0 := by
  rw [← toDual_gradient (f := S.a), S.gradient_zero hp ((show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hp).mono hm), map_zero]

theorem stationary_axial_component {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    ⟪K (fderiv ℝ S.field p l) (S.axis p) (S.axis p),S.axis p⟫_ℝ =0 := by
  rw [← sectionValue_gradient S.isOpen S.smooth S.smoothAxis S.unit hp (S.critical _ hp),inner_gradient_left]
  exact congrArg (fun f : (Space d) →L[ℝ] ℝ ↦ f l) (S.stationary_value hp hm)

theorem stationary_axial_source {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)=0 := by
  let U := K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)
  have h := critical_axis_source (S.positive p hp).ne' (S.critical _ hp) (S.equations.quartic hp)
  change 7*⟪K (fderiv ℝ S.field p U) (S.axis p) (S.axis p),S.axis p⟫_ℝ =13*⟪U,U⟫_ℝ at h
  rw [S.stationary_axial_component hp hm U] at h
  exact inner_self_eq_zero.mp (show ⟪U,U⟫_ℝ =0 by linarith)

theorem straight_axis {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.axis p (S.axis p)=0 := by
  rw [S.lift p hp,liftStep,S.stationary_axial_source hp hm,smul_zero]

theorem axis_derivative_transverse {p : (Space d)} (hp : p ∈ S.domain) (l : (Space d)) :
    ⟪fderiv ℝ S.axis p l,S.axis p⟫_ℝ =0 := by
  let line := displacementLine p l
  have h₀ : line 0=p := displacementLine_zero p l
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p l).continuousAt hn₀
  have he := differentiableAlongLine ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) l
  have hz : HasDerivAt (fun t ↦ ⟪S.axis (line t),S.axis (line t)⟫_ℝ) 0 0 :=
    (hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq <| hn.mono fun t ht ↦ by
      change ⟪S.axis (line t),S.axis (line t)⟫_ℝ =1
      rw [real_inner_self_eq_norm_sq,S.unit (line t) ht,one_pow]
  have h := (he.inner ℝ he).unique hz
  simp only [Function.comp_apply,displacementLine_zero,real_inner_comm (S.axis p)] at h
  rw [real_inner_comm]
  linarith only [h]

theorem axis_riccati {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    fderiv ℝ (fderiv ℝ S.axis) p (S.axis p) l = -fderiv ℝ S.axis p (fderiv ℝ S.axis p l) := by
  let line := displacementLine p l
  have h₀ : line 0=p := displacementLine_zero p l
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p l).continuousAt hn₀
  have he := S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)
  have hA : ContDiffAt ℝ 1 (fderiv ℝ S.axis) p := he.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have dA := differentiableAlongLine (hA.differentiableAt (by norm_num)) l
  have de := differentiableAlongLine (he.differentiableAt (by simp)) l
  have hz : HasDerivAt (fun t ↦ fderiv ℝ S.axis (line t) (S.axis (line t))) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq <| hn.mono fun _ ht ↦ S.straight_axis ht hm
  have h := (dA.clm_apply de).unique hz
  simp only [Function.comp_apply,displacementLine_zero] at h
  rw [(he.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) (S.axis p) l]
  linear_combination (norm := module) h

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

def traceWeight (b : ℝ) := b*(1/2-b)

structure LowPair (b c x y z : ℝ) : Prop where
  normal : (20*c-6*b)*x+(20*b-6*c)*y+(14-4*b-4*c)*z=0
  first : (b+5*c-2)*x+(2*b-4*c+3)*z=0
  second : (5*b+c-2)*y+(-4*b+2*c+3)*z=0

def weightedPairNumerator (b c x y z : ℝ) :=
  (1/2-b-c)*z*((1-2*c)*x+(1-2*b)*y)-(traceWeight b+traceWeight c)*x*y

private theorem weighted_ratio (u v s t z : ℝ) (hD : 50-18*u≠0) (hH : 14-4*u-u^2≠0)
    (hM : 57*u-28≠0) (hZ : (50-18*u)*z=(26-25*u)*s)
    (hS : (50-18*u)*v*t=2*(14-4*u-u^2)*s) (hV : (57*u-28)*v^2=(14-4*u-u^2)*(3*u-2)) :
    (1/2-u)*z*((1-u)*s+v*t)-(u-u^2-v^2)/8*(s^2-t^2) =
      t^2*(3*(3-2*u)*(7-10*u)*(26-25*u)*(84-334*u+415*u^2-102*u^3)/
        (8*(57*u-28)^2*(14-4*u-u^2))) := by
  let D := 50-18*u
  let H := 14-4*u-u^2
  let M := 57*u-28
  let K := 26-25*u
  let Q := fun w : ℝ ↦ w*(1/2-u)*K/(2*H)*((1-u)*D/(2*H)+1) -
    (u-u^2-w)/8*(D^2*w/(4*H^2)-1)
  change D≠0 at hD
  change H≠0 at hH
  change M≠0 at hM
  have hz : z=K*s/D := (eq_div_iff hD).mpr (by simpa [D,K,mul_comm z] using hZ)
  have hs : s=D*v*t/(2*H) := (eq_div_iff (mul_ne_zero (by norm_num) hH)).mpr
    (by simpa only [H,D,mul_comm s] using hS.symm)
  have hv : v^2=H*(3*u-2)/M := (eq_div_iff hM).mpr (by simpa only [M,H,mul_comm (v^2)] using hV)
  calc
    _ = t^2*Q (v^2) := by rw [hz,hs]; dsimp only [Q]; field_simp; ring
    _ = _ := by
      rw [hv]
      change t^2*Q (H*(3*u-2)/M)=t^2*(3*(3-2*u)*(7-10*u)*K*
        (84-334*u+415*u^2-102*u^3)/(8*M^2*H))
      dsimp only [Q]
      field_simp [hH,hM]
      dsimp only [K,D,H,M]
      ring

theorem LowPair.weighted_pos {b c x y z : ℝ} (L : LowPair b c x y z)
    (hb : -1≤ b) (hc : -1≤ c) (hb' : b<1/2) (hc' : c<1/2) (hne : ¬(x=0 ∧ y=0 ∧ z=0)) :
    0< weightedPairNumerator b c x y z := by
  let u := b+c
  let v := b-c
  let s := x+y
  let t := x-y
  have hu₀ : -2≤ u := by dsimp [u]; linarith
  have hu₁ : u<1 := by dsimp [u]; linarith
  have hD : 0<50-18*u := by linarith
  have hH : 0<14-4*u-u^2 := by nlinarith only [mul_nonneg (by linarith : 0≤ u+5) (by linarith : 0≤1-u)]
  have r₁ : 7*u*s-13*v*t+(14-4*u)*z=0 := by dsimp [u,v,s,t]; linear_combination L.normal
  have r₂ : (3*u-2)*s-2*v*t+(6-2*u)*z=0 := by dsimp [u,v,s,t]; linear_combination L.first+L.second
  have r₃ : (3*u-2)*t-2*v*s+6*v*z=0 := by dsimp [u,v,s,t]; linear_combination L.first-L.second
  let D := 50-18*u
  let H := 14-4*u-u^2
  let M := 57*u-28
  let K := 26-25*u
  have hZ : D*z=K*s := by dsimp only [D,K]; linear_combination 13*r₂-2*r₁
  have hS : D*v*t=2*H*s := by
    dsimp only [D,H,K] at *
    linear_combination -(50-18*u)/2*r₂+(3-u)*hZ
  have hT : D*(3*u-2)*t=2*v*M*s := by
    dsimp only [D,M,K] at *
    linear_combination (50-18*u)*r₃-6*v*hZ
  have ht : t≠0 := by
    intro ht
    have hs : s=0 := (mul_eq_zero.mp (show (2*H)*s=0 by rw [← hS,ht,mul_zero])).resolve_left (by positivity)
    have hz : z=0 := (mul_eq_zero.mp (show D*z=0 by rw [hZ,hs,mul_zero])).resolve_left hD.ne'
    apply hne
    dsimp only [s,t] at hs ht
    exact ⟨by linarith,by linarith,hz⟩
  have hV : M*v^2=H*(3*u-2) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (D*t)*(M*v^2-H*(3*u-2))=0 by linear_combination M*v*hS-H*hT)).resolve_left
    exact mul_ne_zero hD.ne' ht
  have hM : M≠0 := by
    intro h₀
    have hz := (mul_eq_zero.mp (show H*(3*u-2)=0 by rw [← hV,h₀,zero_mul])).resolve_left hH.ne'
    dsimp only [M] at h₀
    linarith
  have hstrict : v^2<(1-u)^2 := by
    dsimp only [v,u]
    nlinarith only [mul_pos (by linarith : 0<1-2*b) (by linarith : 0<1-2*c)]
  have hu : u<7/10 := by
    by_contra! hn
    have hgap : M*(v^2-(1-u)^2)=3*u*(3-2*u)*(10*u-7) := by
      dsimp only [M,H] at hV ⊢
      linear_combination hV
    have hn₁ : M*(v^2-(1-u)^2)<0 := mul_neg_of_pos_of_neg (by dsimp [M]; linarith) (sub_neg.mpr hstrict)
    have hn₂ : 0≤3*u*(3-2*u)*(10*u-7) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith only [hgap,hn₁,hn₂]
  have hpoly : 0<84-334*u+415*u^2-102*u^3 := by
    nlinarith only [mul_nonneg (by linarith : 0≤72-102*u) (sq_nonneg u),sq_nonneg (343*u-167)]
  have he : weightedPairNumerator b c x y z =
      (1/2-u)*z*((1-u)*s+v*t)-(u-u^2-v^2)/8*(s^2-t^2) := by
    dsimp [weightedPairNumerator,traceWeight,u,v,s,t]
    ring
  rw [he,weighted_ratio u v s t z hD.ne' hH.ne' hM hZ hS hV]
  have h₁ : 0<3-2*u := by linarith
  have h₂ : 0<7-10*u := by linarith
  have h₃ : 0<26-25*u := by linarith
  have h₄ : 0<(57*u-28)^2 := sq_pos_of_ne_zero hM
  positivity

theorem LowPair.diagonal {b x z : ℝ} (L : LowPair b b x x z) (hb : -1≤ b) (hb' : b≤1/2) :
    x=0 ∧ z=0 := by
  have h : (2*b^2+4*b-7)*x=0 := by
    linear_combination (14-8*b)/4*L.first-(3-2*b)/4*L.normal
  have hn : 2*b^2+4*b-7<0 := by
    nlinarith only [mul_nonneg (by linarith : 0≤ b+1) (by linarith : 0≤1/2-b),hb']
  have hx := (mul_eq_zero.mp h).resolve_left hn.ne
  have hz := L.first
  rw [hx,mul_zero,zero_add] at hz
  exact ⟨hx,(mul_eq_zero.mp hz).resolve_left (by linarith)⟩

theorem LowPair.upper {b x z : ℝ} (L : LowPair b (1/2) x 0 z) (hb : b≤1/2) :
    x=0 ∧ z=0 := by
  have h := L.second
  rw [mul_zero,zero_add] at h
  have hz := (mul_eq_zero.mp h).resolve_left (by linarith)
  have hn := L.normal
  rw [hz,mul_zero,mul_zero,add_zero,add_zero] at hn
  exact ⟨(mul_eq_zero.mp hn).resolve_left (by linarith),hz⟩

theorem LowPair.swap {b c x y z : ℝ} (L : LowPair b c x y z) : LowPair c b y x z where
  normal := by linear_combination L.normal
  first := by linear_combination L.second
  second := by linear_combination L.first

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def axisSlice (p : (Space d)) : (Space d) →L[ℝ] (Space d) := (S.cubic p).val (S.axis p)
def normalizedJet (p : (Space d)) : (Space d) →L[ℝ] Cubic d := (S.a p)⁻¹ • fderiv ℝ S.field p
def sliceRate (p : (Space d)) : (Space d) →L[ℝ] (Space d) := (S.normalizedJet p (S.axis p)).val (S.axis p)

theorem normalizedJet_obstruction {p : (Space d)} (hp : p ∈ S.domain) (w : (Space d)) :
    obstruction (S.cubic p) (S.normalizedJet p) w=0 := by
  rw [cubic,obstruction_smul_coeff]
  suffices obstruction (S.field p) (S.normalizedJet p) w=(S.a p)⁻¹ • obstruction (S.field p) (fderiv ℝ S.field p) w by
    rw [this,S.equations.quartic hp w,smul_zero,smul_zero]
  simp only [obstruction,normalizedJet,smul_apply,K_smul_coeff,K_smul_right]
  module

theorem normalizedJet_axial {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    K (S.normalizedJet p (S.axis p)) (S.axis p) (S.axis p)=0 := by
  simp only [normalizedJet,smul_apply,K_smul_coeff,S.stationary_axial_source hp hm,smul_zero]

theorem normalizedJet_axial_inner {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    ⟪K (S.normalizedJet p l) (S.axis p) (S.axis p),S.axis p⟫_ℝ =0 := by
  simp only [normalizedJet,smul_apply,K_smul_coeff,real_inner_smul_left,S.stationary_axial_component hp hm,mul_zero]

theorem normalized_critical_derivative {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    K (S.normalizedJet p l) (S.axis p) (S.axis p) =
      fderiv ℝ S.axis p l - (2:ℝ) • S.axisSlice p (fderiv ℝ S.axis p l) := by
  have ha : S.a p≠0 := (S.positive _ hp).ne'
  have h := critical_section_differential S.isOpen S.smooth S.smoothAxis S.critical hp l
  change S.a p • _ - (2:ℝ) • _ = _ - (fderiv ℝ S.a p l) • _ at h
  rw [S.stationary_value hp hm,zero_apply,zero_smul,sub_zero] at h
  change K (S.normalizedJet p l) _ _ = _ - (2:ℝ) • K (S.cubic p) _ _
  simp only [normalizedJet,smul_apply,K_smul_coeff,cubic,← h,smul_sub,smul_smul,inv_mul_cancel₀ ha,one_smul]
  rw [mul_comm (S.a p)⁻¹]

theorem normalized_entry_gap {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (l x : (Space d)) {b : ℝ} (hx : S.axisSlice p x=b • x) :
    ⟪K (S.normalizedJet p l) (S.axis p) (S.axis p),x⟫_ℝ =(1-2*b)*⟪x,fderiv ℝ S.axis p l⟫_ℝ := by
  rw [S.normalized_critical_derivative hp hm,inner_sub_left,real_inner_smul_left]
  change ⟪fderiv ℝ S.axis p l,x⟫_ℝ -2*⟪K (S.cubic p) (S.axis p) (fderiv ℝ S.axis p l),x⟫_ℝ =_
  change K (S.cubic p) (S.axis p) x=b • x at hx
  rw [K_selfAdjoint,hx,real_inner_smul_right,real_inner_comm x]
  ring

theorem ruling_low_pair {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (x y : (Space d)) {b c : ℝ} (hx : S.axisSlice p x=b • x) (hy : S.axisSlice p y=c • y) :
    LowPair b c ((1-2*b)*⟪x,fderiv ℝ S.axis p y⟫_ℝ) ((1-2*c)*⟪y,fderiv ℝ S.axis p x⟫_ℝ)
      ⟪x,S.sliceRate p y⟫_ℝ := by
  let J := S.normalizedJet p
  let e := S.axis p
  let D := S.cubic p
  have h₄ : ∀ l, obstruction D J l=0 := S.normalizedJet_obstruction hp
  have ha : K D e e=(1:ℝ) • e := S.normalized_axis hp
  have hg (l : (Space d)) : ⟪K (J l) e e,e⟫_ℝ =⟪(0:(Space d)),l⟫_ℝ := by
    rw [inner_zero_left]; exact S.normalizedJet_axial_inner hp hm l
  have hU : K (J e) e e=0 := S.normalizedJet_axial hp hm
  have he₁ : K D e x=b • x := hx
  have he₂ : K D e y=c • y := hy
  have r₁ := eigenpair_vector_row ha h₄ he₂ he₁
  have r₂ := eigenpair_vector_row ha h₄ he₁ he₂
  have r₃ := eigenpair_normal_row ha h₄ hg he₂ he₁
  have hz₁ : ⟪K (J e) e x,y⟫_ℝ =⟪x,S.sliceRate p y⟫_ℝ := K_selfAdjoint _ _ _ _
  have hz₂ : ⟪K (J e) e y,x⟫_ℝ =⟪x,S.sliceRate p y⟫_ℝ := real_inner_comm _ _
  have hxy : ⟪K (J y) e e,x⟫_ℝ =_ := S.normalized_entry_gap hp hm y x hx
  have hyx : ⟪K (J x) e e,y⟫_ℝ =_ := S.normalized_entry_gap hp hm x y hy
  dsimp only at r₁ r₂ r₃
  simp only [hU,hxy,hyx,hz₁,hz₂,inner_zero_left,mul_zero,add_zero,sub_zero] at r₁ r₂ r₃
  exact ⟨by linear_combination r₃,by linear_combination r₁/2,by linear_combination r₂/2⟩

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

def tracePair (b c v w z : ℝ) :=
  (1/2-b-c)*z*(v+w)-(traceWeight b+traceWeight c)*v*w

theorem LowPair.trace_diagonal {b v z : ℝ}
    (h : LowPair b b ((1-2*b)*v) ((1-2*b)*v) z) (hb : -1≤ b) (hb' : b≤1/2) :
    traceWeight b*v=0 := by
  dsimp [traceWeight]
  linear_combination b/2*(h.diagonal hb hb').1

private theorem upper_trace_pair {b v w z : ℝ}
    (h : LowPair b (1/2) ((1-2*b)*v) ((1-2*(1/2))*w) z) (hb : b≤1/2) :
    tracePair b (1/2) v w z=0 ∧ (1-2*b)*v=0 ∧ z=0 := by
  norm_num at h
  obtain ⟨hx,hz⟩ := h.upper hb
  refine ⟨?_,hx,hz⟩
  dsimp only [tracePair,traceWeight]
  rw [hz]
  linear_combination -b*w/2*hx

theorem LowPair.trace_pair {b c v w z : ℝ}
    (h : LowPair b c ((1-2*b)*v) ((1-2*c)*w) z)
    (hb : -1≤ b) (hc : -1≤ c) (hb' : b≤1/2) (hc' : c≤1/2) :
    0≤ tracePair b c v w z ∧ (tracePair b c v w z=0 → (1-2*b)*v=0 ∧ (1-2*c)*w=0 ∧ z=0) := by
  rcases eq_or_lt_of_le hc' with rfl|hc₀
  · obtain ⟨hp,hx,hz⟩ := upper_trace_pair h hb'
    exact ⟨hp.ge,fun _ ↦ ⟨hx,by norm_num,hz⟩⟩
  rcases eq_or_lt_of_le hb' with rfl|hb₀
  · obtain ⟨hp,hy,hz⟩ := upper_trace_pair h.swap hc'
    have hh : tracePair (1/2) c v w z=tracePair c (1/2) w v z := by unfold tracePair; ring
    exact ⟨(hh.trans hp).ge,fun _ ↦ ⟨by norm_num,hy,hz⟩⟩
  have hg : 0<(1-2*b)*(1-2*c) := mul_pos (by linarith) (by linarith)
  have he : weightedPairNumerator b c ((1-2*b)*v) ((1-2*c)*w) z=
      ((1-2*b)*(1-2*c))*tracePair b c v w z := by unfold weightedPairNumerator tracePair; ring
  by_cases hn : (1-2*b)*v=0 ∧ (1-2*c)*w=0 ∧ z=0
  · have hv := (mul_eq_zero.mp hn.1).resolve_left (by linarith)
    have hw := (mul_eq_zero.mp hn.2.1).resolve_left (by linarith)
    exact ⟨by simp [tracePair,hv,hw],fun _ ↦ hn⟩
  · have hp := h.weighted_pos hb hc hb₀ hc₀ hn
    rw [he] at hp
    have ht := pos_of_mul_pos_right hp hg.le
    exact ⟨ht.le,fun h₀ ↦ (ht.ne' h₀).elim⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ} {ι : Type*} [Fintype ι]

def operatorEntry (F : OrthonormalBasis ι ℝ (Space d)) (A : ((Space d) →L[ℝ] (Space d))) (i j : ι) := ⟪F i,A (F j)⟫_ℝ

def operatorTrace (A : ((Space d) →L[ℝ] (Space d))) := LinearMap.trace ℝ (Space d) A.toLinearMap

def weightedOperator (B : ((Space d) →L[ℝ] (Space d))) : ((Space d) →L[ℝ] (Space d)) := (1/2:ℝ) • B-B.comp B

def weightDerivative (B Z : ((Space d) →L[ℝ] (Space d))) : ((Space d) →L[ℝ] (Space d)) := (1/2:ℝ) • Z-(Z.comp B+B.comp Z)

theorem operatorTrace_in_basis (F : OrthonormalBasis ι ℝ (Space d)) (A : ((Space d) →L[ℝ] (Space d))) :
    operatorTrace A=∑ i, operatorEntry F A i i :=
  LinearMap.trace_eq_sum_inner _ F

theorem operatorEntry_comp (F : OrthonormalBasis ι ℝ (Space d)) (L M : ((Space d) →L[ℝ] (Space d))) (i j : ι) :
    operatorEntry F (L.comp M) i j=∑ k, operatorEntry F L i k*operatorEntry F M k j := by
  change ⟪F i,L (M (F j))⟫_ℝ =_
  conv_lhs => rw [← F.sum_repr' (M (F j)),map_sum,inner_sum]
  simp only [map_smul,real_inner_smul_right,operatorEntry,mul_comm]

theorem operatorEntry_weight_left (F : OrthonormalBasis ι ℝ (Space d)) (B A : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i) (i j : ι) :
    operatorEntry F ((weightedOperator B).comp A) i j=traceWeight (b i)*operatorEntry F A i j := by
  simp only [weightedOperator,operatorEntry,ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,inner_sub_right,real_inner_smul_right,hs,he,map_smul,real_inner_smul_left,traceWeight]
  ring

theorem operatorEntry_weight_rate (F : OrthonormalBasis ι ℝ (Space d)) (B Z : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i) (i j : ι) :
    operatorEntry F (weightDerivative B Z) i j=(1/2-b i-b j)*operatorEntry F Z i j := by
  simp only [weightDerivative,operatorEntry,ContinuousLinearMap.comp_apply,sub_apply,
    add_apply,smul_apply,inner_sub_right,inner_add_right,real_inner_smul_right,
    he,hs,real_inner_smul_left,map_smul]
  ring

theorem hasDerivAt_operatorTrace (F : OrthonormalBasis ι ℝ (Space d)) {A : ℝ → ((Space d) →L[ℝ] (Space d))} {A' : ((Space d) →L[ℝ] (Space d))} {t : ℝ}
    (ha : HasDerivAt A A' t) : HasDerivAt (fun r ↦ operatorTrace (A r)) (operatorTrace A') t := by
  simp only [operatorTrace_in_basis F]
  apply HasDerivAt.fun_sum
  intro i _
  have ha' := ha.clm_apply (hasDerivAt_const t (F i))
  simpa only [operatorEntry,map_zero,add_zero,inner_zero_left,zero_add] using
    (hasDerivAt_const t (F i)).inner ℝ ha'

theorem hasDerivAt_weightedOperator {B : ℝ → ((Space d) →L[ℝ] (Space d))} {Z : ((Space d) →L[ℝ] (Space d))} {t : ℝ} (hb : HasDerivAt B Z t) :
    HasDerivAt (fun r ↦ weightedOperator (B r)) (weightDerivative (B t) Z) t :=
  (hb.fun_const_smul (1/2:ℝ)).fun_sub (hb.clm_comp hb)

theorem weighted_trace_equation (F : OrthonormalBasis ι ℝ (Space d)) (B A Z : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i)
    (hz : ∀ i j, operatorEntry F Z i j=operatorEntry F Z j i)
    (ht : operatorTrace ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A)))=0) :
    ∑ i, ∑ j, tracePair (b i) (b j) (operatorEntry F A i j) (operatorEntry F A j i) (operatorEntry F Z i j)=0 := by
  classical
  let v := operatorEntry F A
  let z := operatorEntry F Z
  let w := fun i j ↦ (1/2-b i-b j)*z i j*v j i-traceWeight (b i)*v i j*v j i
  have hdiag (i : ι) : operatorEntry F ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A))) i i =
      ∑ j, w i j := by
    change ⟪F i,((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A))) (F i)⟫_ℝ =_
    rw [add_apply,inner_add_right]
    change operatorEntry F ((weightDerivative B Z).comp A) i i +
      operatorEntry F ((weightedOperator B).comp (-(A.comp A))) i i=_
    rw [operatorEntry_comp,operatorEntry_weight_left F B _ b hs he]
    have hneg : operatorEntry F (-(A.comp A)) i i = -operatorEntry F (A.comp A) i i := by simp [operatorEntry]
    rw [hneg,operatorEntry_comp,mul_neg,Finset.mul_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [operatorEntry_weight_rate F B Z b hs he]
    dsimp only [v,w,z]
    ring
  rw [operatorTrace_in_basis F] at ht
  simp only [hdiag] at ht
  have hswap : (∑ i, ∑ j, w j i)=0 := by rw [Finset.sum_comm]; exact ht
  have hpair (i j : ι) : tracePair (b i) (b j) (v i j) (v j i) (z i j)=w i j+w j i := by
    have hsym : z j i=z i j := hz j i
    dsimp only [tracePair,w]
    rw [hsym]
    ring
  change (∑ i, ∑ j, tracePair (b i) (b j) (v i j) (v j i) (z i j))=0
  simp only [hpair,Finset.sum_add_distrib,ht,hswap,add_zero]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

structure RulingFrame (S : LiftedSection d) (p : (Space d)) (ι : Type*) [Fintype ι] where
  basis : OrthonormalBasis ι ℝ (Space d)
  axial : ι
  value : ι → ℝ
  axis_eq : basis axial=S.axis p
  eigen : ∀ i, S.axisSlice p (basis i)=value i • basis i
  bounds : ∀ i, i≠axial → -1≤ value i ∧ value i≤1/2

theorem exists_ruling_frame (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain) (hm : S.Maximizes p) :
    ∃ n : ℕ, Nonempty (RulingFrame S p (Unit ⊕ Fin n)) := by
  let f : Unit → (Space d) := fun _ ↦ S.axis p
  let a : Unit → ℝ := fun _ ↦ 1
  have hon : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i; cases j
    simp [f,S.unit p hp]
  have he (i : Unit) : (S.axisSlice p).toLinearMap (f i)=a i • f i := S.normalized_axis hp
  obtain ⟨n,B,s,hi,ho⟩ := extend_orthonormal_eigenvectors (S.axisSlice p).toLinearMap (K_selfAdjoint _ _) f a hon he
  let eig : Unit ⊕ Fin n → ℝ := Sum.elim a s
  have ha := S.positive p hp
  have hmax (w : (Space d)) (hw : ‖w‖=1) : ⟪K (S.cubic p) w w,w⟫_ℝ ≤1 := by
    rw [cubic,K_smul_coeff,real_inner_smul_left]
    calc
      _ ≤ (S.a p)⁻¹*S.a p := mul_le_mul_of_nonneg_left (hm w hw) (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hax : ⟪K (S.cubic p) (S.axis p) (S.axis p),S.axis p⟫_ℝ =1 := by
    rw [S.normalized_axis hp,one_smul,real_inner_self_eq_norm_sq,S.unit p hp,one_pow]
  refine ⟨n,⟨B,.inl (),eig,hi (),?_,?_⟩⟩
  · rintro (i|i)
    · rw [hi]; exact S.normalized_axis hp
    · exact ho i
  · rintro (i|i) hne
    · cases i; exact (hne rfl).elim
    · have hw := B.orthonormal.norm_eq_one (.inr i)
      have horth : ⟪S.axis p,B (.inr i)⟫_ℝ =0 := by
        rw [← show B (.inl ())=S.axis p from hi ()]
        exact B.orthonormal.inner_eq_zero (by simp)
      have h := maximizing_axis_spectral_bounds (by norm_num : (0:ℝ)≤1) hmax (S.unit p hp) hw horth hax
      have heig : K (S.cubic p) (S.axis p) (B (.inr i))=s i • B (.inr i) := ho i
      change -1≤ s i ∧ s i≤1/2
      simpa only [heig,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] using h

namespace RulingFrame
variable {S : LiftedSection d} {p : Space d} {ι : Type*} [Fintype ι] (F : RulingFrame S p ι)

def slope := operatorEntry F.basis (fderiv ℝ S.axis p)
def rate := operatorEntry F.basis (S.sliceRate p)

theorem symm_rate (i j : ι) : F.rate i j=F.rate j i := by
  change ⟪F.basis i,K _ _ (F.basis j)⟫_ℝ =⟪F.basis j,K _ _ (F.basis i)⟫_ℝ
  rw [← K_selfAdjoint,real_inner_comm]

theorem pair_equations (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i j : ι) :
    LowPair (F.value i) (F.value j) ((1-2*F.value i)*F.slope i j) ((1-2*F.value j)*F.slope j i) (F.rate i j) :=
  S.ruling_low_pair hp hm _ _ (F.eigen i) (F.eigen j)

theorem axial_entries (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i : ι) :
    F.slope F.axial i=0 ∧ F.slope i F.axial=0 ∧ F.rate i F.axial=0 := by
  constructor
  · change ⟪F.basis F.axial,fderiv ℝ S.axis p (F.basis i)⟫_ℝ =0
    rw [F.axis_eq,real_inner_comm]; exact S.axis_derivative_transverse hp _
  constructor
  · change ⟪F.basis i,fderiv ℝ S.axis p (F.basis F.axial)⟫_ℝ =0
    rw [F.axis_eq,S.straight_axis hp hm,inner_zero_right]
  · change ⟪F.basis i,K (S.normalizedJet p (S.axis p)) (S.axis p) (F.basis F.axial)⟫_ℝ =0
    rw [F.axis_eq,S.normalizedJet_axial hp hm,inner_zero_right]

theorem weighted_diagonal_zero (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i : ι) :
    traceWeight (F.value i)*F.slope i i=0 := by
  by_cases hi : i=F.axial
  · subst i; rw [(F.axial_entries hp hm F.axial).1,mul_zero]
  · exact (F.pair_equations hp hm i i).trace_diagonal (F.bounds i hi).1 (F.bounds i hi).2

theorem pair_sign (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i j : ι) :
    let t := tracePair (F.value i) (F.value j) (F.slope i j) (F.slope j i) (F.rate i j)
    0≤ t ∧ (t=0 → (1-2*F.value i)*F.slope i j=0 ∧ (1-2*F.value j)*F.slope j i=0 ∧ F.rate i j=0) := by
  dsimp only
  by_cases hi : i=F.axial
  · subst i
    obtain ⟨h₁,h₂,h₃⟩ := F.axial_entries hp hm j
    rw [F.symm_rate F.axial j,h₁,h₂,h₃]
    simp [tracePair]
  by_cases hj : j=F.axial
  · subst j
    obtain ⟨h₁,h₂,h₃⟩ := F.axial_entries hp hm i
    rw [h₁,h₂,h₃]
    simp [tracePair]
  exact (F.pair_equations hp hm i j).trace_pair (F.bounds i hi).1 (F.bounds j hj).1
    (F.bounds i hi).2 (F.bounds j hj).2

end RulingFrame
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_normalized_cubic {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    HasDerivAt (S.cubic ∘ displacementLine p l) (S.normalizedJet p l) 0 := by
  let line := displacementLine p l
  have ha : ContDiffAt ℝ ∞ S.a p := (contDiffOn_sectionValue S.smooth S.smoothAxis).contDiffAt (S.isOpen.mem_nhds hp)
  have dc := differentiableAlongLine ((S.smooth.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) l
  have da := differentiableAlongLine (ha.differentiableAt (by simp)) l
  rw [S.stationary_value hp hm,zero_apply] at da
  have hn : (S.a ∘ displacementLine p l) 0≠0 := by
    rw [Function.comp_apply,displacementLine_zero]; exact (S.positive p hp).ne'
  have di := da.fun_inv hn
  simp only [neg_zero,zero_div] at di
  have h := di.fun_smul dc
  change HasDerivAt (S.cubic ∘ displacementLine p l)
    (((S.a (displacementLine p l 0))⁻¹) • fderiv ℝ S.field p l + (0:ℝ) • S.field (displacementLine p l 0)) 0 at h
  simpa only [displacementLine_zero,zero_smul,add_zero,normalizedJet,smul_apply] using h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_axisSlice {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    HasDerivAt (S.axisSlice ∘ displacementLine p (S.axis p)) (S.sliceRate p) 0 := by
  let e := S.axis p
  let line := displacementLine p e
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have dc := S.hasDerivAt_normalized_cubic hp hm e
  change HasDerivAt (S.cubic ∘ line) (S.normalizedJet p e) 0 at dc
  have hi := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := Cubic d) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d)))
    (x := (S.cubic ∘ line) 0) inc
  have dj : HasDerivAt (inc ∘ (S.cubic ∘ line)) (inc (S.normalizedJet p e)) 0 :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) (F := Cubic d) 0 hi dc
  have de := differentiableAlongLine ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) (S.axis p)
  rw [S.straight_axis hp hm] at de
  have h := dj.clm_apply de
  simp only [Function.comp_apply,line,displacementLine_zero,map_zero,add_zero] at h
  exact h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_axisSlope {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let A := fderiv ℝ S.axis p
    HasDerivAt (fderiv ℝ S.axis ∘ displacementLine p (S.axis p)) (-(A.comp A)) 0 := by
  dsimp only
  have he := S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)
  have hA : ContDiffAt ℝ 1 (fderiv ℝ S.axis) p := he.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have h := differentiableAlongLine (hA.differentiableAt (by norm_num)) (S.axis p)
  have hr : fderiv ℝ (fderiv ℝ S.axis) p (S.axis p)= -((fderiv ℝ S.axis p).comp (fderiv ℝ S.axis p)) := by
    ext l : 1
    exact S.axis_riccati hp hm l
  rwa [hr] at h

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem operator_zero_of_entries (F : OrthonormalBasis ι ℝ (Space d)) {A : ((Space d) →L[ℝ] (Space d))} (h : ∀ i j, operatorEntry F A i j=0) : A=0 := by
  have hj (j : ι) : A (F j)=0 := by
    rw [← F.sum_repr' (A (F j))]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show ⟪F i,A (F j)⟫_ℝ =0 from h i j,zero_smul]
  ext l : 1
  change A l=0
  rw [← F.sum_repr' l,map_sum]
  simp only [map_smul,hj,smul_zero,Finset.sum_const_zero]

namespace LiftedSection
variable (S : LiftedSection d)

theorem weighted_trace_zero {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    operatorTrace ((weightedOperator (S.axisSlice p)).comp (fderiv ℝ S.axis p))=0 := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  rw [operatorTrace_in_basis F.basis]
  apply Finset.sum_eq_zero
  intro i _
  rw [operatorEntry_weight_left F.basis (S.axisSlice p) (fderiv ℝ S.axis p) F.value (fun x y ↦ (K_selfAdjoint _ _ x y).symm) F.eigen]
  exact F.weighted_diagonal_zero hp hm i

theorem weighted_trace_derivative_zero {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let B := S.axisSlice p
    let Z := S.sliceRate p
    let A := fderiv ℝ S.axis p
    operatorTrace ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A)))=0 := by
  let line := displacementLine p (S.axis p)
  let B := S.axisSlice ∘ line
  let A := fderiv ℝ S.axis ∘ line
  have h₀ : line 0=p := displacementLine_zero _ _
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p (S.axis p)).continuousAt hn₀
  have hB : HasDerivAt B (S.sliceRate p) 0 := S.hasDerivAt_axisSlice hp hm
  have hA : HasDerivAt A (-((fderiv ℝ S.axis p).comp (fderiv ℝ S.axis p))) 0 := S.hasDerivAt_axisSlope hp hm
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  have h := hasDerivAt_operatorTrace F.basis ((hasDerivAt_weightedOperator hB).clm_comp hA)
  have hz : HasDerivAt (fun t ↦ operatorTrace ((weightedOperator (B t)).comp (A t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq <| hn.mono fun _ ht ↦ S.weighted_trace_zero ht hm
  simpa only [B,A,Function.comp_apply,h₀] using h.unique hz

theorem ruling_entries_zero {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (F : RulingFrame S p ι) (i j : ι) : (1-2*F.value i)*F.slope i j=0 ∧ F.rate i j=0 := by
  let t := fun i j ↦ tracePair (F.value i) (F.value j) (F.slope i j) (F.slope j i) (F.rate i j)
  have hpos (i j : ι) : 0≤ t i j := (F.pair_sign hp hm i j).1
  have hz : ∑ i, ∑ j, t i j=0 := weighted_trace_equation F.basis _ _ _ F.value
    (fun x y ↦ (K_selfAdjoint _ _ x y).symm) F.eigen F.symm_rate (S.weighted_trace_derivative_zero hp hm)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hpos i j))).mp hz i (Finset.mem_univ i)
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hpos i k)).mp hrow j (Finset.mem_univ j)
  have h := (F.pair_sign hp hm i j).2 hentry
  exact ⟨h.1,h.2.2⟩

theorem weighted_ruling {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    (∀ l, K (fderiv ℝ S.field p l) (S.axis p) (S.axis p)=0) ∧
    (∀ l, S.axisSlice p (fderiv ℝ S.axis p l)=(1/2:ℝ) • fderiv ℝ S.axis p l) ∧
    S.sliceRate p=0 := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  let e := S.axis p
  let L : ((Space d) →L[ℝ] (Space d)) := ((ContinuousLinearMap.apply ℝ (Space d) e).comp
    ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) e).comp (cubicSubspace d).subtypeL)).comp (S.normalizedJet p)
  have hL : L=0 := by
    apply operator_zero_of_entries F.basis
    intro i j
    change ⟪F.basis i,K (S.normalizedJet p (F.basis j)) e e⟫_ℝ =0
    rw [real_inner_comm,S.normalized_entry_gap hp hm _ _ (F.eigen i)]
    exact (S.ruling_entries_zero hp hm F i j).1
  have hjet (l : (Space d)) : K (S.normalizedJet p l) e e=0 := congrArg (fun A : ((Space d) →L[ℝ] (Space d)) ↦ A l) hL
  refine ⟨?_,?_,operator_zero_of_entries F.basis (fun i j ↦ (S.ruling_entries_zero hp hm F i j).2)⟩
  · intro l
    have h := hjet l
    simp only [normalizedJet,smul_apply,K_smul_coeff] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (S.positive _ hp).ne')
  · intro l
    have h := S.normalized_critical_derivative hp hm l
    change K (S.normalizedJet p l) e e=_ at h
    rw [hjet] at h
    linear_combination (norm := module) (1/2:ℝ) • h

end LiftedSection
end EuclideanMidpointRigidity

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
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private theorem constant_on_time_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {δ : ℝ} (hδ : 0<δ) (hd : ∀ t ∈ ball (0:ℝ) δ, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ ball (0:ℝ) δ) : f t=f 0 :=
  isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hd s hs).deriv) ht (mem_ball_self hδ)

namespace LiftedSection
variable (S : LiftedSection d)

theorem contDiffOn_axisSlice : ContDiffOn ℝ ∞ S.axisSlice S.domain := by
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have hc : ContDiffOn ℝ ∞ S.cubic S.domain := (ha.inv (fun x hx ↦ (S.positive x hx).ne')).smul S.smooth
  have hh := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := Cubic d) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) inc
  have hinc : ContDiffOn ℝ ∞ (inc ∘ S.cubic) S.domain := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := Cubic d) (G := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) hh hc
  exact hinc.clm_apply S.smoothAxis

theorem axial_slice_derivative_zero {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.axisSlice p (S.axis p)=0 := by
  have d₁ := differentiableAlongLine ((S.contDiffOn_axisSlice.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) (S.axis p)
  exact (d₁.unique (S.hasDerivAt_axisSlice hp hm)).trans (S.weighted_ruling hp hm).2.2

theorem local_straight_rulings {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    ∃ (U : Set (Space d)) (δ : ℝ), IsOpen U ∧ p ∈ U ∧ 0<δ ∧ ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) δ,
      let z := displacementLine y (S.axis y) t
      z ∈ S.domain ∧ S.axis z=S.axis y ∧ S.axisSlice z=S.axisSlice y ∧ S.a z=S.a y := by
  obtain ⟨V,Φ,hV,hpV,_,hmap,h₀,hd⟩ := smooth_local_flow S.isOpen S.smoothAxis hp
  obtain ⟨M,hM,N,hN,hMN⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hpV)
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨U,δ,hU,hpU,hδ,?_⟩
  intro y hy
  let x := fun t : ℝ ↦ Φ (y,t)
  have hq (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : (y,t) ∈ V := hMN ⟨hUM hy,hδN ht⟩
  have hx (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : x t ∈ S.domain := hmap (hq t ht)
  have dx (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt x (S.axis (x t)) t := hd _ (hq t ht)
  have hx₀ : x 0=y := h₀ y (hq 0 (mem_ball_self hδ))
  have de (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.axis ∘ x) 0 t := by
    have h := ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.straight_axis (hx t ht) hm] at h
  have he (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : S.axis (x t)=S.axis y := by
    simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ de ht
  have dline (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (fun s ↦ x s-s • S.axis y) 0 t := by
    have h := (dx t ht).fun_sub ((hasDerivAt_id t).smul_const (S.axis y))
    simpa only [he t ht,one_smul,sub_self,id_eq] using h
  have dB (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.axisSlice ∘ x) 0 t := by
    have h := ((S.contDiffOn_axisSlice.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.axial_slice_derivative_zero (hx t ht) hm] at h
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have da (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.a ∘ x) 0 t := by
    have h := ((ha.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.stationary_value (hx t ht) hm,zero_apply] at h
  intro t ht
  have h := constant_on_time_ball hδ dline ht
  simp only [hx₀,zero_smul,sub_zero] at h
  have hr : x t=displacementLine y (S.axis y) t := sub_eq_iff_eq_add.mp h
  dsimp only
  rw [← hr]
  exact ⟨hx t ht,he t ht,by simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ dB ht,
    by simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ da ht⟩

end LiftedSection
end EuclideanMidpointRigidity

end
end












section

noncomputable section

namespace EuclideanMidpointRigidity.Endpoint
open Polynomial

def v₁ (f₁ : ℝ) : ℝ[X] := C (f₁/6) * (X^3-X)

def v₂ (η f₁ f₂ : ℝ) : ℝ[X] :=
  C (η*f₁/24 + f₂/12) * (X^4-1) - C (η*f₁/12) * (X^2-1)

def v₃ (η f₁ f₂ f₃ : ℝ) : ℝ[X] :=
  C (η^2*f₁/120 + η*f₂/60 + f₃/20) * (X^5-X) -
    C (η^2*f₁/36) * (X^3-X)

def v₄ (η f₁ f₂ f₃ f₄ : ℝ) : ℝ[X] :=
  C (η^3*f₁/720 + η^2*f₂/360 + η*f₃/120 + f₄/30) * (X^6-1) -
    C (η^3*f₁/144) * (X^4-1) +
    C (7*η^3*f₁/720 - η^2*f₂/120 - η*f₃/40) * (X^2-1)

def fourth (η f₁ f₂ : ℝ) : ℝ :=
  (v₁ f₁).coeff 1 / 2 + (v₂ η f₁ f₂).coeff 0

def sixth (η f₁ f₂ f₃ f₄ : ℝ) : ℝ :=
  -(v₁ f₁).coeff 1 / 12 + (v₁ f₁).coeff 3 / 8 +
    (v₂ η f₁ f₂).coeff 2 / 4 + (v₃ η f₁ f₂ f₃).coeff 1 / 2 +
    (v₄ η f₁ f₂ f₃ f₄).coeff 0

end EuclideanMidpointRigidity.Endpoint
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure ScalarDirichlet (η h : ℝ) (f x v : ℝ → ℝ) : Prop where
  position : ∀ s ∈ Icc (-h) h, HasDerivAt x (v s) s
  velocity : ∀ s ∈ Icc (-h) h, HasDerivAt v (η*v s+f s) s
  left : x (-h)=0
  right : x h=0

theorem ScalarDirichlet.add {η h : ℝ} {f g x y v w : ℝ → ℝ}
    (H : ScalarDirichlet η h f x v) (J : ScalarDirichlet η h g y w) :
    ScalarDirichlet η h (fun s ↦ f s+g s) (fun s ↦ x s+y s) (fun s ↦ v s+w s) where
  position s hs := (H.position s hs).fun_add (J.position s hs)
  velocity s hs := by
    apply ((H.velocity s hs).fun_add (J.velocity s hs)).congr_deriv
    ring
  left := by simp [H.left,J.left]
  right := by simp [H.right,J.right]

def VanishingResponse (η h : ℝ) (f : ℝ → ℝ) : Prop := ∃ x v, ScalarDirichlet η h f x v ∧ x (Real.log (Real.cosh h))=0

end EuclideanMidpointRigidity.Endpoint

end
end



section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

structure PhaseProduct (d : ℕ) where
  spatial : List (Space d)
  left : Option (Space d)
  right : Option (Space d)

namespace PhaseProduct

def value (s : PhaseProduct d) (D : (Space d) → (Cubic d)) (q : ((Space d) × (Space d))) :=
  K (directions D s.spatial q.1) (s.left.getD q.2) (s.right.getD q.2)

def derivative (s : PhaseProduct d) (w : ((Space d) × (Space d))) : List (PhaseProduct d) :=
  [{s with spatial := w.1::s.spatial}]++
  (if s.left.isNone then [{s with left := some w.2}] else [])++
  (if s.right.isNone then [{s with right := some w.2}] else [])

private theorem slot_smooth (o : Option (Space d)) : ContDiff ℝ ∞ (fun q : ((Space d) × (Space d)) ↦ o.getD q.2) := by
  cases o with
  | none => exact contDiff_snd
  | some z => exact contDiff_const

theorem smooth {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W) (s : PhaseProduct d) :
    ContDiffOn ℝ ∞ (s.value D) (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))) := by
  let L : (Cubic d) →L[ℝ] (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d) := (cubicSubspace d).subtypeL
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) L
  have h := ContDiff.comp_contDiffOn («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hc (directions.smooth hW hD s.spatial)
  have hh := h.comp (contDiffOn_fst (s := (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))))) (fun _ hv ↦ hv)
  exact (hh.clm_apply (slot_smooth s.left).contDiffOn).clm_apply (slot_smooth s.right).contDiffOn

end PhaseProduct
end EuclideanMidpointRigidity

end
end




section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

theorem VanishingResponse.congr {η h : ℝ} {f g : ℝ → ℝ}
    (hf : VanishingResponse η h f) (he : EqOn f g (Icc (-h) h)) : VanishingResponse η h g := by
  obtain ⟨x,v,H,hm⟩ := hf
  exact ⟨x,v,⟨H.position,fun s hs ↦ he hs ▸ H.velocity s hs,H.left,H.right⟩,hm⟩

theorem VanishingResponse.add {η h : ℝ} {f g : ℝ → ℝ}
    (hf : VanishingResponse η h f) (hg : VanishingResponse η h g) : VanishingResponse η h (fun s ↦ f s+g s) := by
  obtain ⟨x,v,H,hm⟩ := hf
  obtain ⟨y,w,J,hn⟩ := hg
  exact ⟨_,_,H.add J,by simp only [hm,hn,add_zero]⟩

theorem VanishingResponse.smul {η h : ℝ} {f : ℝ → ℝ} (hf : VanishingResponse η h f) (r : ℝ) :
    VanishingResponse η h (fun s ↦ r*f s) := by
  obtain ⟨x,v,H,hm⟩ := hf
  refine ⟨fun s ↦ r*x s,fun s ↦ r*v s,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun s hs ↦ (H.position s hs).const_mul r
  · intro s hs
    apply ((H.velocity s hs).const_mul r).congr_deriv
    ring
  · simp only [H.left,mul_zero]
  · simp only [H.right,mul_zero]
  · simp only [hm,mul_zero]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure LinePrimitive (η : ℝ) (f : ℝ → ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  position : ∀ s, HasDerivAt value (slope s) s
  velocity : ∀ s, HasDerivAt slope (η*slope s+f s) s

def LinePrimitive.add {η : ℝ} {f g : ℝ → ℝ} (P : LinePrimitive η f) (Q : LinePrimitive η g) :
    LinePrimitive η (fun s ↦ f s+g s) where
  value s := P.value s+Q.value s
  slope s := P.slope s+Q.slope s
  position s := (P.position s).fun_add (Q.position s)
  velocity s := by
    apply ((P.velocity s).fun_add (Q.velocity s)).congr_deriv
    ring

def LinePrimitive.scale {η : ℝ} {f : ℝ → ℝ} (P : LinePrimitive η f) (a : ℝ) :
    LinePrimitive η (fun s ↦ a*f s) where
  value s := a*P.value s
  slope s := a*P.slope s
  position s := (P.position s).const_mul a
  velocity s := by
    apply ((P.velocity s).const_mul a).congr_deriv
    ring

end EuclideanMidpointRigidity.Endpoint

end
end





section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

structure RationalJet where
  value : ℝ → ℝ
  coeff : ℕ → ℚ
  smooth : ContDiff ℝ ∞ value
  correct : ∀ n, iteratedDeriv n value 0=(coeff n:ℝ)

namespace RationalJet

def const (c : ℚ) : RationalJet where
  value _ := c
  coeff n := if n=0 then c else 0
  smooth := contDiff_const
  correct n := by cases n <;> simp [iteratedDeriv_const]

def time : RationalJet where
  value x := x
  coeff n := if n=1 then 1 else 0
  smooth := contDiff_id
  correct n := by rw [iteratedDeriv_fun_id_zero]; split <;> norm_num

def add (f g : RationalJet) : RationalJet where
  value x := f.value x+g.value x
  coeff n := f.coeff n+g.coeff n
  smooth := f.smooth.add g.smooth
  correct n := by
    rw [iteratedDeriv_fun_add (f.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (g.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),f.correct,g.correct]
    push_cast
    rfl

def scale (c : ℚ) (f : RationalJet) : RationalJet where
  value x := c*f.value x
  coeff n := c*f.coeff n
  smooth := contDiff_const.mul f.smooth
  correct n := by rw [iteratedDeriv_const_mul_field]; simp [f.correct]

def sub (f g : RationalJet) : RationalJet where
  value x := f.value x-g.value x
  coeff n := f.coeff n-g.coeff n
  smooth := f.smooth.sub g.smooth
  correct n := by
    rw [iteratedDeriv_fun_sub (f.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (g.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),f.correct,g.correct]
    push_cast
    rfl

end RationalJet
end EuclideanMidpointRigidity.Endpoint

end
end


section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

structure TiltData where
  q : ℝ
  p₁ : ℝ
  p₂ : ℝ
  p₃ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ

namespace TiltData

def eval (D : TiltData) (a b c x y z : ℝ) :=
  D.q*a*b*c+2*(D.p₁*x*b*c+D.p₂*a*y*c+D.p₃*a*b*z)+2*(D.r₁*a*y*z+D.r₂*x*b*z+D.r₃*x*y*c)

end TiltData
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

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

structure AnalyticLineFamily (W : Set Y) (f : Y → ℝ → V) where
  Parameter : Type
  [group : NormedAddCommGroup Parameter]
  [space : NormedSpace ℝ Parameter]
  parameter : Y → Parameter
  smooth : ContDiffOn ℝ ∞ parameter W
  evaluate : Parameter × ℝ → V
  analytic : ContDiff ℝ ω evaluate
  equals : ∀ y ∈ W, ∀ s, f y s=evaluate (parameter y,s)

instance catalog_parameter_group {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedAddCommGroup L.Parameter := L.group
instance catalog_parameter_space {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedSpace ℝ L.Parameter := L.space

namespace AnalyticLineFamily
variable {W : Set Y} {f : Y → ℝ → V} {g : Y → ℝ → Z}

def spatial {p : Y → V} (hp : ContDiffOn ℝ ∞ p W) : AnalyticLineFamily W (fun y _ ↦ p y) where
  Parameter := V
  parameter := p
  smooth := hp
  evaluate := Prod.fst
  analytic := contDiff_fst
  equals _ _ _ := rfl

def time (W : Set Y) : AnalyticLineFamily W (fun _ s ↦ s) where
  Parameter := ℝ
  parameter := fun _ ↦ 0
  smooth := contDiffOn_const
  evaluate := Prod.snd
  analytic := contDiff_snd
  equals _ _ _ := rfl

def const (W : Set Y) (v : V) : AnalyticLineFamily W (fun _ _ ↦ v) := spatial (contDiffOn_const (c := v))

def prod (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y s ↦ (f y s,g y s)) where
  Parameter := F.Parameter × G.Parameter
  parameter := fun y ↦ (F.parameter y,G.parameter y)
  smooth := F.smooth.prodMk G.smooth
  evaluate := fun v ↦ (F.evaluate (v.1.1,v.2),G.evaluate (v.1.2,v.2))
  analytic := (F.analytic.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
    (G.analytic.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  equals y hy s := Prod.ext (F.equals y hy s) (G.equals y hy s)

def map (F : AnalyticLineFamily W f) (a : V → Z) (ha : ContDiff ℝ ω a) :
    AnalyticLineFamily W (fun y s ↦ a (f y s)) where
  Parameter := F.Parameter
  parameter := F.parameter
  smooth := F.smooth
  evaluate := a ∘ F.evaluate
  analytic := ha.comp F.analytic
  equals y hy s := congrArg a (F.equals y hy s)

theorem analytic_time (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) : ContDiff ℝ ω (f y) := by
  rw [show f y=fun s ↦ F.evaluate (F.parameter y,s) from funext (F.equals y hy)]
  exact F.analytic.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_space (F : AnalyticLineFamily W f) (s : ℝ) : ContDiffOn ℝ ∞ (fun y ↦ f y s) W := by
  apply (F.analytic.of_le (show (∞:WithTop ℕ∞)≤ω by simp) |>.contDiffOn.comp (F.smooth.prodMk contDiffOn_const)
    (t := univ) (fun _ _ ↦ mem_univ _)).congr
  exact fun y hy ↦ F.equals y hy s

def spatialDerivative (F : AnalyticLineFamily W f) (hW : IsOpen W) :
    AnalyticLineFamily W (fun y s ↦ fderiv ℝ (fun z ↦ f z s) y) where
  Parameter := F.Parameter × (Y →L[ℝ] F.Parameter)
  parameter := fun y ↦ (F.parameter y,fderiv ℝ F.parameter y)
  smooth := F.smooth.prodMk (F.smooth.fderiv_of_isOpen hW (by simp))
  evaluate := fun q ↦ (fderiv ℝ F.evaluate (q.1.1,q.2)).comp (q.1.2.prod 0)
  analytic := by
    have hd : ContDiff ℝ ω (fderiv ℝ F.evaluate) := F.analytic.fderiv_right (by simp)
    have h₁ : ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ fderiv ℝ F.evaluate (q.1.1,q.2)) :=
      hd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    apply ContDiff.clm_comp h₁
    change ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ q.1.2.prod (0 : Y →L[ℝ] ℝ))
    have he (L : Y →L[ℝ] F.Parameter) : L.prod (0 : Y →L[ℝ] ℝ)=(ContinuousLinearMap.inl ℝ F.Parameter ℝ).comp L := by ext v : 1; rfl
    simp_rw [he]
    exact contDiff_const.clm_comp (contDiff_snd.comp contDiff_fst)
  equals y hy s := by
    let g := fun z ↦ (F.parameter z,s)
    have he : (fun z ↦ f z s)=ᶠ[𝓝 y] F.evaluate ∘ g :=
      (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy).mono (fun z hz ↦ F.equals z hz s)
    have hp := ((F.smooth.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have dg : HasFDerivAt g ((fderiv ℝ F.parameter y).prod 0) y := hp.prodMk (hasFDerivAt_const s y)
    exact he.fderiv_eq.trans (((F.analytic.differentiable (by simp) _).hasFDerivAt.comp y dg).fderiv)

theorem extend_zero (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) {s : ℝ} (he : f y =ᶠ[𝓝 s] (fun _ ↦ 0)) :
    ∀ t, f y t=0 := by
  have eq := (F.analytic_time hy).analyticOnNhd.eq_of_eventuallyEq (contDiff_const (c := (0:V)) (n := ω)).analyticOnNhd he
  exact fun t ↦ congrFun eq t

end AnalyticLineFamily
end EuclideanMidpointRigidity

end
end









section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology Matrix.Norms.Elementwise
namespace EuclideanMidpointRigidity.JacobianPencil
variable {d : ℕ}
def jacobian (u : (Space d) → (Space d)) (p : (Space d)) (t : ℝ) : (Space d) →L[ℝ] (Space d) := ContinuousLinearMap.id ℝ (Space d)+t • fderiv ℝ u p
theorem hasFDerivAt_chart {W : Set (Space d)} (hW : IsOpen W) {u : (Space d) → (Space d)} (hu : ContDiffOn ℝ ∞ u W) {p : (Space d)} (hp : p ∈ W) (t : ℝ) :
    HasFDerivAt (fun y ↦ y+t • u y) (jacobian u p t) p :=
  (hasFDerivAt_id p).add (((hu.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.const_smul t)

end EuclideanMidpointRigidity.JacobianPencil

end
end

section

noncomputable section
open Set
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.AnalyticLineFamily
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {W : Set Y}

def add {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t+g y t) :=
  (F.prod G).map _ (contDiff_fst.add contDiff_snd)

def sub {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t-g y t) :=
  (F.prod G).map _ (contDiff_fst.sub contDiff_snd)

def smul {a : Y → ℝ → ℝ} {f : Y → ℝ → V} (A : AnalyticLineFamily W a) (F : AnalyticLineFamily W f) :
    AnalyticLineFamily W (fun y t ↦ a y t • f y t) :=
  (A.prod F).map _ (contDiff_fst.smul contDiff_snd)

def pow {a : Y → ℝ → ℝ} (A : AnalyticLineFamily W a) (n : ℕ) :
    AnalyticLineFamily W (fun y t ↦ (a y t)^n) := A.map _ (contDiff_id.pow n)

def linear {f : Y → ℝ → V} (F : AnalyticLineFamily W f) (L : V →L[ℝ] Z) :
    AnalyticLineFamily W (fun y t ↦ L (f y t)) := F.map L L.contDiff

def applyCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t (g y t)) := (F.prod G).map _ (contDiff_fst.clm_apply contDiff_snd)

def composeCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → (T →L[ℝ] V)} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).comp (g y t)) := (F.prod G).map _ (contDiff_fst.clm_comp contDiff_snd)

def smulRight {f : Y → ℝ → (V →L[ℝ] ℝ)} {g : Y → ℝ → Z} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).smulRight (g y t)) := (F.prod G).map _ (contDiff_fst.smulRight contDiff_snd)

end EuclideanMidpointRigidity.AnalyticLineFamily

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure LineChart (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  domain : Set E
  isOpen : IsOpen domain
  position : ℝ → E → E
  jacobian : E → ℝ → (E →L[ℝ] E)
  hasJacobian : ∀ p ∈ domain, ∀ t, HasFDerivAt (position t) (jacobian p t) p
  determinant : E → ℝ → ℝ
  detFamily : AnalyticLineFamily domain determinant
  adjugate : E → ℝ → (E →L[ℝ] E)
  adjFamily : AnalyticLineFamily domain adjugate
  adjIdentity : ∀ y ∈ domain, ∀ t v, jacobian y t (adjugate y t v)=determinant y t • v
  field : E → ℝ → V
  fieldFamily : AnalyticLineFamily domain field

structure ClearedExpression (A : LineChart E V) (expr : (E → V) → E → Z) where
  weight : ℕ
  numerator : E → ℝ → Z
  family : AnalyticLineFamily A.domain numerator
  smooth : ∀ {Ω : Set E} {G : E → V}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ (expr G) Ω
  correct : ∀ {Ω : Set E} {G : E → V} {y : E} {t : ℝ}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → y ∈ A.domain →
    A.position t y ∈ Ω → (fun z ↦ A.field z t) =ᶠ[𝓝 y] (G ∘ A.position t) →
    numerator y t=A.determinant y t^weight • expr G (A.position t y)

namespace ClearedExpression
variable {A : LineChart E V} {f g : (E → V) → E → Z} {v : (E → V) → E → T}

def field (A : LineChart E V) : ClearedExpression A (fun G ↦ G) where
  weight := 0
  numerator := A.field
  family := A.fieldFamily
  smooth _ h := h
  correct _ _ _ _ h := by simpa only [pow_zero,one_smul,Function.comp_apply] using h.eq_of_nhds

def const (A : LineChart E V) (z : Z) : ClearedExpression A (fun _ _ ↦ z) where
  weight := 0
  numerator := fun _ _ ↦ z
  family := AnalyticLineFamily.const _ _
  smooth _ _ := contDiffOn_const
  correct _ _ _ _ _ := by simp

def linear (F : ClearedExpression A f) (L : Z →L[ℝ] H) : ClearedExpression A (fun G x ↦ L (f G x)) where
  weight := F.weight
  numerator := fun y t ↦ L (F.numerator y t)
  family := F.family.linear L
  smooth hΩ hG := L.contDiff.comp_contDiffOn (F.smooth hΩ hG)
  correct hΩ hG hy hx he := by rw [F.correct hΩ hG hy hx he,map_smul]

def bilinear (F : ClearedExpression A f) (G : ClearedExpression A v) (L : Z →L[ℝ] T →L[ℝ] H) :
    ClearedExpression A (fun C x ↦ L (f C x) (v C x)) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ L (F.numerator y t) (G.numerator y t)
  family := (F.family.linear L).applyCLM G.family
  smooth hΩ hC := (L.contDiff.comp_contDiffOn (F.smooth hΩ hC)).clm_apply (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    simp only [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,map_smul,smul_apply,smul_smul,pow_add,mul_comm]

def add (F : ClearedExpression A f) (G : ClearedExpression A g) : ClearedExpression A (fun C x ↦ f C x+g C x) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ A.determinant y t^G.weight • F.numerator y t+A.determinant y t^F.weight • G.numerator y t
  family := ((A.detFamily.pow G.weight).smul F.family).add ((A.detFamily.pow F.weight).smul G.family)
  smooth hΩ hC := (F.smooth hΩ hC).add (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    rw [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,pow_add,smul_add,smul_smul,smul_smul,mul_comm (_^G.weight) (_^F.weight)]

def applyCLM {L : (E → V) → E → (T →L[ℝ] H)} (F : ClearedExpression A L) (G : ClearedExpression A v) :
    ClearedExpression A (fun C x ↦ L C x (v C x)) := F.bilinear G (ContinuousLinearMap.id ℝ (T →L[ℝ] H))

def scale (F : ClearedExpression A f) (c : ℝ) : ClearedExpression A (fun C x ↦ c • f C x) :=
  F.linear (c • ContinuousLinearMap.id ℝ Z)

def derivative (F : ClearedExpression A f) : ClearedExpression A (fun G x ↦ fderiv ℝ (f G) x) := by
  let M := fun y t ↦ A.determinant y t^F.weight
  let MF := A.detFamily.pow F.weight
  let dM := fun y t ↦ fderiv ℝ (fun z ↦ M z t) y
  let dN := fun y t ↦ fderiv ℝ (fun z ↦ F.numerator z t) y
  let N := fun y t ↦ (M y t • dN y t-(dM y t).smulRight (F.numerator y t)).comp (A.adjugate y t)
  refine ⟨F.weight+(F.weight+1),N,((MF.smul (F.family.spatialDerivative A.isOpen)).sub
    ((MF.spatialDerivative A.isOpen).smulRight F.family)).composeCLM A.adjFamily,
    fun hΩ hG ↦ (F.smooth hΩ hG).fderiv_of_isOpen hΩ (by simp),?_⟩
  intro Ω G y t hΩ hG hy hx he
  have hj := A.hasJacobian y hy t
  have hnear : (fun z ↦ F.numerator z t) =ᶠ[𝓝 y] (fun z ↦ M z t • f G (A.position t z)) := by
    filter_upwards [A.isOpen.mem_nhds hy,hj.continuousAt (hΩ.mem_nhds hx),eventually_eventually_nhds.mpr he] with z hz hv heq
    exact F.correct hΩ hG hz hv heq
  have hM : HasFDerivAt (fun z ↦ M z t) (dM y t) y := (((MF.smooth_space t).contDiffAt (A.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (f G) (fderiv ℝ (f G) (A.position t y)) (A.position t y) := (((F.smooth hΩ hG).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdn : dN y t=M y t • (fderiv ℝ (f G) (A.position t y)).comp (A.jacobian y t)+(dM y t).smulRight (f G (A.position t y)) :=
    hnear.fderiv_eq.trans ((hM.smul (hf.comp y hj)).fderiv)
  ext b : 1
  change M y t • (dN y t (A.adjugate y t b))-(dM y t (A.adjugate y t b)) • F.numerator y t=_
  rw [hdn,F.correct hΩ hG hy hx he]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,A.adjIdentity y hy,map_smul,smul_add,smul_smul,pow_add,pow_succ,M]
  module

end ClearedExpression
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T]

abbrev Represented (A : LineChart E V) (f : (E → V) → E → Z) := Nonempty (ClearedExpression A f)

namespace Represented
variable {A : LineChart E V} {f g : (E → V) → E → Z}

theorem congr (H : Represented A f) (he : ∀ C x, f C x=g C x) : Represented A g :=
  (show f=g from funext (fun C ↦ funext (he C))) ▸ H

theorem linear (H : Represented A f) (L : Z →L[ℝ] T) : Represented A (fun C x ↦ L (f C x)) :=
  ⟨H.some.linear L⟩

theorem scale (H : Represented A f) (r : ℝ) : Represented A (fun C x ↦ r • f C x) := ⟨H.some.scale r⟩

theorem add (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x+g C x) :=
  ⟨H.some.add J.some⟩

theorem sub (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x-g C x) :=
  (H.add (J.scale (-1))).congr (by intro C x; simp [sub_eq_add_neg])

theorem applyCLM {L : (E → V) → E → (Z →L[ℝ] T)} (H : Represented A L) (J : Represented A f) :
    Represented A (fun C x ↦ L C x (f C x)) := ⟨H.some.applyCLM J.some⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → (E → V) → E → Z) (H : ∀ i, Represented A (f i)) :
    Represented A (fun C x ↦ ∑ i ∈ s, f i C x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Represented A (fun _ _ ↦ (0:Z)) from ⟨ClearedExpression.const A 0⟩)
  | insert i s hi ih =>
    exact ((H i).add ih).congr (fun C x ↦ (Finset.sum_insert (f := fun i ↦ f i C x) hi).symm)

theorem jet (A : LineChart E V) (n : ℕ) : Represented A (fun C x ↦ iteratedFDeriv ℝ n C x) := by
  induction n with
  | zero =>
    exact ⟨(ClearedExpression.field A).linear (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
    exact ⟨ih.some.derivative.linear (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

theorem evaluate {n : ℕ} {m : (E → V) → E → SpatialForm T Z n} (H : Represented A m)
    (v : Fin n → (E → V) → E → T) (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ m C x (fun i ↦ v i C x)) := by
  induction n with
  | zero =>
    apply (H.linear (continuousMultilinearCurryFin0 ℝ T Z).toContinuousLinearEquiv.toContinuousLinearMap).congr
    intro C x
    change m C x 0=_
    rw [show (0 : Fin 0 → T)=(fun i ↦ v i C x) from Subsingleton.elim _ _]
  | succ n ih =>
    let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ T) Z).toContinuousLinearEquiv.toContinuousLinearMap
    have h := (H.linear curry).applyCLM (hv 0)
    apply (ih h (fun i ↦ v i.succ) (fun i ↦ hv i.succ)).congr
    intro C x
    change (m C x).curryLeft (v 0 C x) (fun i ↦ v i.succ C x)=_
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    exact Fin.cons_self_tail (fun i ↦ v i C x)

theorem symmetricJet (A : LineChart E V) {n : ℕ} (v : Fin n → (E → V) → E → E)
    (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ symmetricPart (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)) := by
  let term := fun (σ : Equiv.Perm (Fin n)) (C : E → V) (x : E) ↦ iteratedFDeriv ℝ n C x (fun i ↦ v (σ i) C x)
  have H (σ : Equiv.Perm (Fin n)) : Represented A (term σ) := (jet A n).evaluate _ (fun i ↦ hv (σ i))
  exact ((sum Finset.univ term H).scale (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹).congr
    (fun C x ↦ (symmetricPart_apply (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)).symm)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Jet
namespace Represented
variable {d : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem cubicProduct {A : LineChart (Space d) (Cubic d)} {c : (Space d → Cubic d) → Space d → Cubic d}
    {u v : (Space d → Cubic d) → Space d → Space d}
    (hc : Represented A c) (hu : Represented A u) (hv : Represented A v) :
    Represented A (fun G x ↦ K (c G x) (u G x) (v G x)) := by
  let L : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hl : Represented A (fun G x ↦ L (c G x)) := Represented.linear («E» := Space d) (V := Cubic d) (Z := Cubic d) (T := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (A := A) (f := c) hc L
  have h₂ := Represented.applyCLM hl hu
  exact Represented.applyCLM h₂ hv

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem quartic (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun G x ↦ obstruction (G x) (fderiv ℝ G x) z) := by
  let F := ClearedExpression.field A
  have C : Represented A (fun G ↦ G) := ⟨F⟩
  have J : Represented A (fun G x ↦ fderiv ℝ G x) := ⟨F.derivative⟩
  have Z : Represented A (fun _ _ ↦ z) := ⟨ClearedExpression.const A z⟩
  have b := cubicProduct C Z Z
  have j := J.applyCLM Z
  have l := cubicProduct C Z (cubicProduct j Z Z)
  have m := cubicProduct (J.applyCLM b) Z Z
  have r := cubicProduct j Z b
  apply (((l.scale 2).add (m.scale 5)).sub (r.scale 4)).congr
  intro G x
  simp only [obstruction,← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem realized (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (tree : Tree) :
    Represented A (fun C x ↦ tree.realize (fieldDerivatives C x) z) := by
  induction tree with
  | direction => exact ⟨ClearedExpression.const A z⟩
  | k u v hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 0) A (fun i C x ↦ ([] : List (Space d)).get i)
    intro i
    exact Fin.elim0 i
  | j a u v ha hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 1) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i; assumption
  | hess a b u v ha hb hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 2) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | third a b c u v ha hb hc hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 3) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | fourth a b c e u v ha hb hc he hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 4) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z,e.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem timePolynomial (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (t : ℝ) (P : TimePolynomial) :
    Represented A (fun C x ↦ value P (Tree.realize (fieldDerivatives C x) z) t) := by
  induction P with
  | nil => exact ⟨ClearedExpression.const A 0⟩
  | cons m ms ih => exact ((realized A z m.tree).scale ((m.coeff:ℝ)*t^m.power)).add ih

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem sixth (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun C x ↦ value affineSixth (Tree.realize (fieldDerivatives C x) z) 0+
      value higherSixth (Tree.realize (fieldDerivatives C x) z) 0) :=
  (timePolynomial A z 0 affineSixth).add (timePolynomial A z 0 higherSixth)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_inverse_germs {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) (hinv : (fderiv ℝ f p).IsInvertible) :
    ∃ (V : Set F) (r : F → E), IsOpen V ∧ f p ∈ V ∧ r (f p)=p ∧ ContDiffOn ℝ ∞ r V ∧
      ∀ q ∈ V, r q ∈ W ∧ f (r q)=q ∧ (r ∘ f) =ᶠ[𝓝 (r q)] id := by
  obtain ⟨L,hL⟩ := hinv
  have hc := hf.contDiffAt (hW.mem_nhds hp)
  have hd : HasFDerivAt f (L : E →L[ℝ] F) p := hL ▸ (hc.differentiableAt (by simp)).hasFDerivAt
  let P := hc.toOpenPartialHomeomorph f hd (by simp)
  have hP : p ∈ P.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hi : InjOn f P.source := P.injOn
  obtain ⟨V,r,hV,hpV,hrp,hr,hs⟩ := smooth_spatial_inverse (hW.inter P.open_source) (hf.mono inter_subset_left)
    ⟨hp,hP⟩ ⟨L,hL⟩
  refine ⟨V,r,hV,hpV,hrp,hr,?_⟩
  intro q hq
  obtain ⟨hw,he,_⟩ := hs q hq
  refine ⟨hw.1,he,?_⟩
  have hn : ∀ᶠ y in 𝓝 (r q), f y ∈ V := (hf.contDiffAt (hW.mem_nhds hw.1)).continuousAt (hV.mem_nhds (he.symm ▸ hq))
  filter_upwards [hn,P.open_source.mem_nhds hw.2] with y hv hy
  exact hi (hs _ hv).1.2 hy (hs _ hv).2.1

end EuclideanMidpointRigidity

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

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

theorem annihilates_eigen {p : (Space d)} (hp : p ∈ S.domain) {v : (Space d)} {b : ℝ} (he : K (S.field p) (S.axis p) v=b • v)
    (hn : (2*b+S.a p)*(10*b-2*S.a p)≠0) : fderiv ℝ S.axis p v=0 := by
  have hh := H.horizontal p hp v
  rw [Horizontal.transport_eigen he,map_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hn

theorem square_zero {p : (Space d)} (hp : p ∈ S.domain) (l : (Space d)) : fderiv ℝ S.axis p (fderiv ℝ S.axis p l)=0 := by
  let v := fderiv ℝ S.axis p l
  have he := (S.weighted_ruling hp H.maximizes).2.1 l
  change K ((S.a p)⁻¹ • S.field p) (S.axis p) v=(1/2:ℝ) • v at he
  rw [K_smul_coeff] at he
  have h := congrArg (fun z : (Space d) ↦ S.a p • z) he
  have ha : 0< S.a p := S.positive p hp
  simp only [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] at h
  exact H.annihilates_eigen (v := v) (b := S.a p*(1/2)) hp h (by apply mul_ne_zero <;> nlinarith)

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

def position (S : LiftedSection d) (t : ℝ) (y : (Space d)) := y+t • S.axis y

include H

theorem cancel_shear {y : (Space d)} (hy : y ∈ S.domain) (t : ℝ) (v : (Space d)) :
    ((ContinuousLinearMap.id ℝ (Space d))+t • fderiv ℝ S.axis y) (((ContinuousLinearMap.id ℝ (Space d))-t • fderiv ℝ S.axis y) v)=v := by
  simp only [add_apply,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_sub,map_smul,H.square_zero hy,smul_zero,sub_zero,add_zero,sub_add_cancel,add_sub_cancel_right]

def shearChart : LineChart (Space d) (Cubic d) where
  domain := S.domain
  isOpen := S.isOpen
  position := position S
  jacobian := JacobianPencil.jacobian S.axis
  hasJacobian := fun _ hy ↦ JacobianPencil.hasFDerivAt_chart S.isOpen S.smoothAxis hy
  determinant := fun _ _ ↦ 1
  detFamily := AnalyticLineFamily.const _ 1
  adjugate := fun y t ↦ (ContinuousLinearMap.id ℝ (Space d))-t • fderiv ℝ S.axis y
  adjFamily := (AnalyticLineFamily.const _ (ContinuousLinearMap.id ℝ (Space d))).sub ((AnalyticLineFamily.time _).smul
    (AnalyticLineFamily.spatial (S.smoothAxis.fderiv_of_isOpen S.isOpen (by simp))))
  adjIdentity := fun y hy t v ↦ (H.cancel_shear hy t v).trans (one_smul ℝ v).symm
  field := fun y _ ↦ S.field y
  fieldFamily := AnalyticLineFamily.spatial S.smooth

theorem invariant_strip {p : (Space d)} (hp : p ∈ S.domain) :
    ∃ (U : Set (Space d)) (r : ℝ), IsOpen U ∧ p ∈ U ∧ 0< r ∧ ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r,
      position S t y ∈ S.domain ∧ S.field (position S t y)=S.field y := by
  obtain ⟨U,r,hU,hpU,hr,hline⟩ := S.local_straight_rulings hp H.maximizes
  refine ⟨U,r,hU,hpU,hr,?_⟩
  intro y hy t ht
  let f := fun s ↦ position S s y
  have hg (s : ℝ) (hs : s ∈ ball (0:ℝ) r) := hline y hy s hs
  have hd (s : ℝ) (hs : s ∈ ball (0:ℝ) r) : HasDerivAt (S.field ∘ f) 0 s := by
    have h : HasDerivAt f (S.axis y) s := by
      simpa only [f,position,one_smul,zero_add,id_eq] using (hasDerivAt_const s y).fun_add ((hasDerivAt_id s).smul_const (S.axis y))
    have hmem : f s ∈ S.domain := (hg s hs).1
    have hdir : S.axis (f s)=S.axis y := (hg s hs).2.1
    have hz := H.rawAxial _ hmem
    rw [hdir] at hz
    exact hz ▸ ((S.smooth.contDiffAt (S.isOpen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h
  refine ⟨(hg t ht).1,?_⟩
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) (fun {s} hs ↦ (hd s hs).deriv) ht (mem_ball_self hr)
  simpa only [Function.comp_apply,f,position,zero_smul,add_zero] using he

theorem extend_shear {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ((Space d) → Cubic d) → (Space d) → Z}
    (F : Represented H.shearChart f) (hz : ∀ q ∈ S.domain, f S.field q=0) {p : (Space d)} (hp : p ∈ S.domain)
    {t : ℝ} {V : Set (Space d)} {G : (Space d) → Cubic d} (hV : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hv : position S t p ∈ V) (hg : S.field =ᶠ[𝓝 p] G ∘ position S t) :
    f G (position S t p)=0 := by
  obtain ⟨U,r,hU,hpU,hr,hstrip⟩ := H.invariant_strip hp
  let N := F.some
  have hnear : N.numerator p =ᶠ[𝓝 (0:ℝ)] (fun _ ↦ 0) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with s hs
    have he : S.field =ᶠ[𝓝 p] S.field ∘ position S s :=
      (show ∀ᶠ y in 𝓝 p, y ∈ U from hU.mem_nhds hpU).mono fun y hy ↦ (hstrip y hy s hs).2.symm
    have h := N.correct S.isOpen S.smooth hp (hstrip p hpU s hs).1 he
    change N.numerator p s=(1:ℝ)^N.weight • f S.field (position S s p) at h
    rwa [hz _ (hstrip p hpU s hs).1,smul_zero] at h
  have h := N.family.extend_zero hp hnear t
  rw [N.correct hV hG hp hv hg] at h
  simpa only [shearChart,one_pow,one_smul] using h

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem smooth_shear_paths {W : Set E} {e : E → E} (hW : IsOpen W) (he : ContDiffOn ℝ ∞ e W)
    (hA : ∀ x ∈ W, ∀ z, fderiv ℝ e x (fderiv ℝ e x z)=0) {p : E} (hp : p ∈ W) :
    ∃ (U : Set (ℝ × E)) (g : ℝ × E → E), IsOpen U ∧ (0,0) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ MapsTo g U W ∧
      (∀ ρ, (ρ,0) ∈ U → g (ρ,0)=p) ∧
      ∀ q ∈ U, q.1 • g q+e (g q)=q.1 • p+e p+q.1^2 • q.2 := by
  let A := fderiv ℝ e
  let D := W ×ˢ (univ : Set (ℝ × E))
  let V := fun q : E × (ℝ × E) ↦ (q.2.1 • q.2.2-A q.1 q.2.2,(0 : ℝ × E))
  have hV : ContDiffOn ℝ ∞ V D := by
    have hpr : MapsTo (Prod.fst : E × (ℝ × E) → E) D W := fun _ h ↦ h.1
    have hder : ContDiffOn ℝ ∞ (fun q : E × (ℝ × E) ↦ A q.1) D := (he.fderiv_of_isOpen hW (by simp)).comp contDiffOn_fst hpr
    exact ((contDiffOn_snd.fst.smul contDiffOn_snd.snd).sub (hder.clm_apply contDiffOn_snd.snd)).prodMk contDiffOn_const
  let i := fun q : ℝ × E ↦ (p,q)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  obtain ⟨O,φ,hO,hpO,hφ,hm,h₀,hd⟩ := smooth_local_flow (hW.prod isOpen_univ) hV (show i (0,0) ∈ D from ⟨hp,mem_univ _⟩)
  let j := fun q : (ℝ × E) × ℝ ↦ (i q.1,q.2)
  have hj : ContDiff ℝ ∞ j := (hi.comp contDiff_fst).prodMk contDiff_snd
  have hnb := (hO.preimage hj.continuous).mem_nhds (show ((0,0),(0:ℝ)) ∈ j ⁻¹' O from hpO)
  obtain ⟨M,hM,N,hN,hMN⟩ := mem_nhds_prod_iff.mp hnb
  obtain ⟨U,hUM,hU,h₀U⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let B := ball (0:ℝ) r
  have h₀B : (0:ℝ) ∈ B := mem_ball_self hr
  let γ := fun (q : ℝ × E) (s : ℝ) ↦ φ (i q,s)
  have hg (q : ℝ × E) (hq : q ∈ U) (s : ℝ) (hs : s ∈ B) : (i q,s) ∈ O := hMN (show (q,s) ∈ M ×ˢ N from ⟨hUM hq,hrN hs⟩)
  have hpar (q : ℝ × E) (hq : q ∈ U) (s : ℝ) (hs : s ∈ B) : (γ q s).2=q := by
    have dh (t : ℝ) (ht : t ∈ B) : HasDerivAt (fun t ↦ (γ q t).2) 0 t :=
      ((ContinuousLinearMap.snd ℝ E (ℝ × E)).hasFDerivAt).comp_hasDerivAt t (hd _ (hg q hq t ht))
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht ↦ (dh t ht).differentiableAt.differentiableWithinAt) (fun {t} ht ↦ (dh t ht).deriv) hs h₀B
    exact H.trans (congrArg Prod.snd (h₀ (i q) (hg q hq 0 h₀B)))
  let x := fun (q : ℝ × E) (s : ℝ) ↦ (γ q s).1
  have hx (q : ℝ × E) (hq : q ∈ U) (s : ℝ) (hs : s ∈ B) : x q s ∈ W := (hm (hg q hq s hs)).1
  have dx (q : ℝ × E) (hq : q ∈ U) (s : ℝ) (hs : s ∈ B) :
      HasDerivAt (x q) (q.1 • q.2-A (x q s) q.2) s := by
    have H := (ContinuousLinearMap.fst ℝ E (ℝ × E)).hasFDerivAt.comp_hasDerivAt s (hd _ (hg q hq s hs))
    change HasDerivAt (x q) ((γ q s).2.1 • (γ q s).2.2-A (x q s) (γ q s).2.2) s at H
    rwa [hpar q hq s hs] at H
  have hx₀ (q : ℝ × E) (hq : q ∈ U) : x q 0=p := congrArg Prod.fst (h₀ (i q) (hg q hq 0 h₀B))
  let s := r/2
  have hs₁ : 0< s := half_pos hr
  have hs : s ∈ B := by simpa only [B,mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs₁] using half_lt_self hr
  let L := fun q : ℝ × E ↦ (q.1,s⁻¹ • q.2)
  have hL : ContDiff ℝ ∞ L := contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)
  let G := fun q : ℝ × E ↦ x (L q) s
  have hj' : ContDiff ℝ ∞ (fun q ↦ (i (L q),s)) := (hi.comp hL).prodMk contDiff_const
  refine ⟨L ⁻¹' U,G,hU.preimage hL.continuous,by simpa only [mem_preimage,L,smul_zero] using h₀U,
    (hφ.comp hj'.contDiffOn (fun q hq ↦ hg (L q) hq s hs)).fst,fun q hq ↦ hx (L q) hq s hs,?_,?_⟩
  · intro ρ hρ
    let q := L (ρ,0)
    have hq : q ∈ U := hρ
    have dz (t : ℝ) (ht : t ∈ B) : HasDerivAt (x q) 0 t := by
      have H := dx q hq t ht
      simpa only [q,L,smul_zero,map_zero,sub_self] using H
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht ↦ (dz t ht).differentiableAt.differentiableWithinAt) (fun {t} ht ↦ (dz t ht).deriv) hs h₀B
    exact H.trans (hx₀ q hq)
  · intro z hz
    let q := L z
    let u := fun t ↦ q.1 • x q t+e (x q t)-t • (q.1^2 • q.2)
    have hq : q ∈ U := hz
    have dz (t : ℝ) (ht : t ∈ B) : HasDerivAt u 0 t := by
      have H := dx q hq t ht
      have H' := ((he.contDiffAt (hW.mem_nhds (hx q hq t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t H
      have HH := ((H.const_smul q.1).add H').fun_sub ((hasDerivAt_id t).smul_const (q.1^2 • q.2))
      change HasDerivAt u (q.1 • (q.1 • q.2-A (x q t) q.2)+A (x q t) (q.1 • q.2-A (x q t) q.2)-1 • (q.1^2 • q.2)) t at HH
      simp only [A,map_sub,map_smul,hA _ (hx q hq t ht),sub_zero,smul_sub,smul_smul,one_smul,sq] at HH
      convert HH using 1 <;> module
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht ↦ (dz t ht).differentiableAt.differentiableWithinAt) (fun {t} ht ↦ (dz t ht).deriv) hs h₀B
    change u s=u 0 at H
    simp only [u,hx₀ q hq,zero_smul,sub_zero] at H
    have hsc : s • (q.1^2 • q.2)=z.1^2 • z.2 := by
      change s • (z.1^2 • (s⁻¹ • z.2))=z.1^2 • z.2
      simp only [smul_smul]
      congr 1
      field_simp
    rw [← hsc]
    exact sub_eq_iff_eq_add.mp H

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem eq_at_zero_of_punctured {F : Type} [TopologicalSpace F] [T2Space F] {f g : ℝ → F}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (he : ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → f t=g t) : f 0=g 0 := by
  have H : f =ᶠ[𝓝[≠] (0:ℝ)] g := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact ht hn
  exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds) (hg.tendsto.mono_left nhdsWithin_le_nhds) H

structure ShearInverse (e : E → E) (W : Set E) (p : E) where
  domain : Set (ℝ × E)
  isOpen : IsOpen domain
  origin : (0,0) ∈ domain
  inverse : ℝ × E → E
  smooth : ContDiffOn ℝ ∞ inverse domain
  maps : MapsTo inverse domain W
  center : ∀ r, (r,0) ∈ domain → inverse (r,0)=p
  physical : ∀ q ∈ domain, q.1 • inverse q+e (inverse q)=q.1 • p+e p+q.1^2 • q.2
  spatial : ∀ q ∈ domain, HasFDerivAt (fun z ↦ inverse (q.1,z)) (q.1 • (ContinuousLinearMap.id ℝ E)-fderiv ℝ e (inverse q)) q.2

theorem exists_shear_inverse {W : Set E} {e : E → E} (hW : IsOpen W) (he : ContDiffOn ℝ ∞ e W)
    (hA : ∀ x ∈ W, ∀ z, fderiv ℝ e x (fderiv ℝ e x z)=0) {p : E} (hp : p ∈ W) :
    Nonempty (ShearInverse e W p) := by
  obtain ⟨U,g,hU,h₀,hg,hm,hc,hphysical⟩ := smooth_shear_paths hW he hA hp
  let J := fun q ↦ (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let A := fderiv ℝ e
  have hJ : ContinuousOn J U := (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hJ' (q : ℝ × E) (hq : q ∈ U) : HasFDerivAt (fun z ↦ g (q.1,z)) (J q) q.2 :=
    ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hzero (q : ℝ × E) (hq : q ∈ U) (hn : q.1≠0) : J q=q.1 • (ContinuousLinearMap.id ℝ E)-A (g q) := by
    let f := fun z ↦ g (q.1,z)
    have gj := hJ' q hq
    have ej := ((he.contDiffAt (hW.mem_nhds (hm hq))).differentiableAt (by simp)).hasFDerivAt.comp q.2 gj
    have H := (gj.const_smul q.1).add ej
    have L : HasFDerivAt (fun z ↦ q.1 • p+e p+q.1^2 • z) (q.1^2 • (ContinuousLinearMap.id ℝ E)) q.2 := by
      simpa only [zero_add,Pi.smul_apply,id_eq] using (hasFDerivAt_const (q.1 • p+e p) q.2).fun_add ((hasFDerivAt_id q.2).const_smul (q.1^2))
    have hh : (fun z ↦ q.1 • f z+e (f z)) =ᶠ[𝓝 q.2] (fun z ↦ q.1 • p+e p+q.1^2 • z) :=
      (show ∀ᶠ z in 𝓝 q.2, (q.1,z) ∈ U from (continuous_const.prodMk continuous_id).continuousAt (hU.mem_nhds hq)).mono (fun z hz ↦ hphysical (q.1,z) hz)
    have eqn := H.unique (L.congr_of_eventuallyEq hh)
    ext v : 1
    have hv := DFunLike.congr_fun eqn v
    change q.1 • J q v+A (g q) (J q v)=q.1^2 • v at hv
    have hav := congrArg (A (g q)) hv
    simp only [map_add,map_smul,show A (g q) (A (g q) (J q v))=0 from hA _ (hm hq) _,add_zero] at hav
    have hb := congrArg (fun u : E ↦ q.1 • u) hv
    simp only [smul_add,hav,smul_smul,← sq] at hb
    change J q v=q.1 • v-A (g q) v
    apply (smul_right_injective E (pow_ne_zero 2 hn))
    change q.1^2 • J q v=q.1^2 • (q.1 • v-A (g q) v)
    rw [smul_sub,smul_smul,mul_comm (q.1^2) q.1]
    exact eq_sub_of_add_eq hb
  refine ⟨⟨U,hU,h₀,g,hg,hm,hc,hphysical,?_⟩⟩
  intro q hq
  convert hJ' q hq using 1
  symm
  by_cases hn : q.1=0
  · rcases q with ⟨r,z⟩
    change r=0 at hn
    subst r
    let i := fun r : ℝ ↦ (r,z)
    have hi : Continuous i := continuous_id.prodMk continuous_const
    have hJ₀ : ContinuousAt (J ∘ i) 0 := ContinuousAt.comp (f := i) (x := (0:ℝ)) (hJ.continuousAt (hU.mem_nhds hq)) hi.continuousAt
    have hA₀ : ContinuousAt (fun r : ℝ ↦ r • (ContinuousLinearMap.id ℝ E)-A (g (r,z))) 0 :=
      (continuousAt_id.smul continuousAt_const).sub (((he.continuousOn_fderiv_of_isOpen hW (by simp)).comp hg.continuousOn hm).continuousAt
        (hU.mem_nhds hq) |>.comp (f := i) (x := (0:ℝ)) hi.continuousAt)
    exact eq_at_zero_of_punctured hJ₀ hA₀ ((show ∀ᶠ r in 𝓝 (0:ℝ), (r,z) ∈ U from hi.continuousAt (hU.mem_nhds hq)).mono fun r hr hn ↦ hzero (r,z) hr hn)
  · exact hzero q hq hn

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)
include H

theorem physical_chart {y : (Space d)} (hy : y ∈ S.domain) (t : ℝ) :
    ∃ (V : Set (Space d)) (G : (Space d) → Cubic d), IsOpen V ∧ position S t y ∈ V ∧ ContDiffOn ℝ ∞ G V ∧
      MidpointJetEquations V G ∧ S.field =ᶠ[𝓝 y] G ∘ position S t := by
  let Φ := position S t
  have hΦ : ContDiffOn ℝ ∞ Φ S.domain := contDiffOn_id.add ((contDiffOn_const (c := t)).smul S.smoothAxis)
  let J := H.shearChart.jacobian y t
  have hs : Function.Surjective J := fun v ↦ ⟨H.shearChart.adjugate y t v,H.cancel_shear hy t v⟩
  let L := (LinearEquiv.ofBijective J.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv
  have hi : (fderiv ℝ Φ y).IsInvertible := by
    change (fderiv ℝ (H.shearChart.position t) y).IsInvertible
    rw [(H.shearChart.hasJacobian y hy t).fderiv]
    exact ⟨L,ContinuousLinearMap.ext (fun _ ↦ rfl)⟩
  obtain ⟨V,g,hV,hpV,hgp,hg,hInv⟩ := smooth_inverse_germs S.isOpen hΦ hy hi
  let G := S.field ∘ g
  have hG : ContDiffOn ℝ ∞ G V := S.smooth.comp hg (fun q hq ↦ (hInv q hq).1)
  have hgerm (q : (Space d)) (hq : q ∈ V) : S.field =ᶠ[𝓝 (g q)] G ∘ Φ :=
    ((hInv q hq).2.2).mono fun z hz ↦ congrArg S.field hz.symm
  have hres {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ((Space d) → Cubic d) → (Space d) → Z}
      (F : Represented H.shearChart f) (hz : ∀ q ∈ S.domain, f S.field q=0) (q : (Space d)) (hq : q ∈ V) : f G q=0 := by
    obtain ⟨hb,hi,_⟩ := hInv q hq
    have hV' : Φ (g q) ∈ V := by rwa [hi]
    have h := H.extend_shear F hz hb hV hG hV' (hgerm q hq)
    change f G (Φ (g q))=0 at h
    rwa [hi] at h
  refine ⟨V,G,hV,hpV,hG,⟨fun q hq v ↦ hres (Represented.quartic _ v) (fun x hx ↦ S.equations.quartic hx v) q hq,
    fun q hq v ↦ hres (Represented.sixth _ v) (fun x hx ↦ S.equations.sixth hx v) q hq⟩,?_⟩
  simpa only [hgp] using hgerm (Φ y) hpV

theorem rescaled_chart {p : (Space d)} (R : ShearInverse S.axis S.domain p) {q : ℝ × (Space d)} (hq : q ∈ R.domain) (hn : q.1≠0) :
    ∃ (V : Set (Space d)) (G : (Space d) → Cubic d), IsOpen V ∧ position S q.1⁻¹ p+q.1 • q.2 ∈ V ∧ ContDiffOn ℝ ∞ G V ∧
      MidpointJetEquations V G ∧ (fun z ↦ S.field (R.inverse (q.1,z))) =ᶠ[𝓝 q.2] (fun z ↦ G (position S q.1⁻¹ p+q.1 • z)) := by
  let b := position S q.1⁻¹ p
  have hpos (z : (Space d)) (hz : (q.1,z) ∈ R.domain) : position S q.1⁻¹ (R.inverse (q.1,z))=b+q.1 • z := by
    have h := congrArg (fun v : (Space d) ↦ q.1⁻¹ • v) (R.physical (q.1,z) hz)
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,sq,← mul_assoc] at h
    simpa only [one_mul,b,position] using h
  obtain ⟨V,G,hV,hpV,hG,hQ,he⟩ := H.physical_chart (R.maps hq) q.1⁻¹
  refine ⟨V,G,hV,(hpos q.2 hq) ▸ hpV,hG,hQ,?_⟩
  have hi : ContinuousAt (fun z : (Space d) ↦ (q.1,z)) q.2 := continuousAt_const.prodMk continuousAt_id
  have hs := (R.smooth.contDiffAt (R.isOpen.mem_nhds hq)).continuousAt
  have hi' := ContinuousAt.comp (f := fun z : (Space d) ↦ (q.1,z)) (x := q.2) hs hi
  have hv : ∀ᶠ z in 𝓝 q.2, (q.1,z) ∈ R.domain := hi (R.isOpen.mem_nhds hq)
  filter_upwards [hi'.tendsto.eventually he,hv] with z H' hz
  exact H'.trans (congrArg G (hpos z hz))

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Jet
variable {d : ℕ}
local instance (d : ℕ) : AddMonoid (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid

set_option maxHeartbeats 750000 in
theorem dilation_jets {U : Set (Space d)} {G F : (Space d) → Cubic d} {b z : (Space d)} {r : ℝ} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : b+r • z ∈ U) (hF : F =ᶠ[𝓝 z] (fun w ↦ G (b+r • w))) (n : ℕ) :
    fieldDerivatives F z n=r^n • fieldDerivatives G (b+r • z) n := by
  obtain ⟨g,hg,he⟩ := local_smooth_representative hU hG hp
  have hl : ContinuousAt (fun w : (Space d) ↦ b+r • w) z := by fun_prop
  have hf : F =ᶠ[𝓝 z] (fun w ↦ g (b+r • w)) :=
    hF.trans (he.symm.comp_tendsto hl.tendsto)
  have hd := (hf.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  have hT : ContDiff ℝ n (fun x ↦ g (b+x)) :=
    contDiff_infty.mp (hg.comp (contDiff_const.add contDiff_id)) n
  have hs := congrFun (iteratedFDeriv_comp_const_smul r hT) z
  rw [iteratedFDeriv_comp_add_left] at hs
  exact hd.trans (hs.trans (by rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]; rfl))

set_option maxHeartbeats 750000 in
def Tree.spatialOrder : Tree → ℕ
  | .direction => 0
  | .k u v => u.spatialOrder+v.spatialOrder
  | .j p u v => 1+p.spatialOrder+u.spatialOrder+v.spatialOrder
  | .hess p q u v => 2+p.spatialOrder+q.spatialOrder+u.spatialOrder+v.spatialOrder
  | .third p q s u v => 3+p.spatialOrder+q.spatialOrder+s.spatialOrder+u.spatialOrder+v.spatialOrder
  | .fourth p q s t u v => 4+p.spatialOrder+q.spatialOrder+s.spatialOrder+t.spatialOrder+u.spatialOrder+v.spatialOrder

set_option maxHeartbeats 750000 in
private theorem list_dilate {D' D : Derivatives d} {r : ℝ} (hd : ∀ n, D' n=r^n • D n) (xs : List (Space d)) :
    listForm D' xs=r^xs.length • listForm D xs := by
  simp only [listForm,symmetricPart_apply,hd,smul_apply,← Finset.smul_sum]
  rw [smul_comm]

set_option maxHeartbeats 750000 in
private theorem slot0 (D : Derivatives d) (v : (Space d)) (s : ℝ) (xs : List (Space d)) :
    listForm D ((s • v)::xs)=s • listForm D (v::xs) :=
  listForm_middle_smul D [] xs s v

set_option maxHeartbeats 750000 in
private theorem slot1 (D : Derivatives d) (x0 v : (Space d)) (s : ℝ) (xs : List (Space d)) :
    listForm D (x0::(s • v)::xs)=s • listForm D (x0::v::xs) :=
  listForm_middle_smul D [x0] xs s v

set_option maxHeartbeats 750000 in
private theorem slot2 (D : Derivatives d) (x0 x1 v : (Space d)) (s : ℝ) (xs : List (Space d)) :
    listForm D (x0::x1::(s • v)::xs)=s • listForm D (x0::x1::v::xs) :=
  listForm_middle_smul D [x0,x1] xs s v

set_option maxHeartbeats 750000 in
private theorem slot3 (D : Derivatives d) (x0 x1 x2 v : (Space d)) (s : ℝ) (xs : List (Space d)) :
    listForm D (x0::x1::x2::(s • v)::xs)=s • listForm D (x0::x1::x2::v::xs) :=
  listForm_middle_smul D [x0,x1,x2] xs s v

set_option maxHeartbeats 750000 in
theorem Tree.realize_dilation {D' D : Derivatives d} {r : ℝ} (hd : ∀ n, D' n=r^n • D n) (h : (Space d)) (t : Tree) :
    t.realize D' h=r^t.spatialOrder • t.realize D h := by
  induction t <;> simp only [Tree.realize,Tree.spatialOrder, *, list_dilate hd,slot0,slot1,slot2,slot3,
    List.length_nil,List.length_cons,K_smul_coeff,K_smul_left,K_smul_right,smul_smul,pow_add,pow_zero,one_smul]
    <;> first | rfl | (congr 1 <;> ring)

set_option maxHeartbeats 750000 in
theorem value_dilation {D' D : Derivatives d} {r : ℝ} (hd : ∀ n, D' n=r^n • D n) (h : (Space d)) (P : TimePolynomial)
    (k : ℕ) (hk : ∀ m ∈ P, m.tree.spatialOrder=k) :
    value P (Tree.realize D' h) 0=r^k • value P (Tree.realize D h) 0 := by
  induction P with
  | nil => simp [value]
  | cons m ms ih =>
    change m.value _ 0+value ms _ 0=r^k • (m.value _ 0+value ms _ 0)
    rw [ih (fun n hn ↦ hk n (List.mem_cons_of_mem _ hn)),smul_add]
    congr 1
    simp only [Term.value,Tree.realize_dilation hd h m.tree,hk m List.mem_cons_self]
    rw [smul_comm]

set_option maxHeartbeats 750000 in
theorem affineSixth_spatialOrder : ∀ m ∈ affineSixth, m.tree.spatialOrder=1 := by decide
set_option maxHeartbeats 750000 in
theorem higherSixth_spatialOrder : ∀ m ∈ higherSixth, m.tree.spatialOrder=3 := by decide

end EuclideanMidpointRigidity.Jet

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Jet
variable {d : ℕ}
local instance (d : ℕ) : AddMonoid (Cubic d) :=
  (cubicNormedAddCommGroup d).toAddCommGroup.toAddCommMonoid.toAddMonoid

theorem obstruction_dilation {U : Set (Space d)} {G F : (Space d) → (Cubic d)} {b z : (Space d)} {r : ℝ} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : b+r • z ∈ U) (hF : F =ᶠ[𝓝 z] (fun w ↦ G (b+r • w))) (v : (Space d)) :
    obstruction (F z) (fderiv ℝ F z) v=r • obstruction (G (b+r • z)) (fderiv ℝ G (b+r • z)) v := by
  have hd : HasFDerivAt (fun y : (Space d) ↦ b+r • y) (r • ContinuousLinearMap.id ℝ (Space d)) z := by
    simpa only [Pi.smul_apply,id_eq,zero_add] using (hasFDerivAt_const b z).fun_add ((hasFDerivAt_id z).const_smul r)
  have hg := ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp z hd
  have hf : fderiv ℝ F z=r • fderiv ℝ G (b+r • z) := by
    rw [(hg.congr_of_eventuallyEq hF).fderiv]
    ext w : 1
    simp
  rw [hF.eq_of_nhds,hf]
  simp only [obstruction,smul_apply,K_smul_coeff,K_smul_right]
  module

namespace HorizontalPatch
def sampled (S : LiftedSection d) {p : (Space d)} (R : ShearInverse S.axis S.domain p) (q : ℝ × (Space d)) := S.field (R.inverse q)

theorem smooth_sampled {S : LiftedSection d} {p : Space d} (R : ShearInverse S.axis S.domain p) : ContDiffOn ℝ ∞ (sampled S R) R.domain := S.smooth.comp R.smooth R.maps

def sixthPart (F : ℝ × (Space d) → (Cubic d)) (P : TimePolynomial) (q : ℝ × (Space d)) (v : (Space d)) :=
  value P (Tree.realize (fieldDerivatives (fun z ↦ F (q.1,z)) q.2) v) 0

def quarticPart (F : ℝ × (Space d) → (Cubic d)) (q : ℝ × (Space d)) (v : (Space d)) :=
  obstruction (F q) (fderiv ℝ (fun z ↦ F (q.1,z)) q.2) v

theorem sampled_equations {S : LiftedSection d} (H : HorizontalPatch S) {p : Space d} (R : ShearInverse S.axis S.domain p) {q : ℝ × (Space d)} (hq : q ∈ R.domain) (hn : q.1≠0) (v : (Space d)) :
    quarticPart (sampled S R) q v=0 ∧
    sixthPart (sampled S R) higherSixth q v+q.1^2 • sixthPart (sampled S R) affineSixth q v=0 := by
  obtain ⟨U,G,hU,hy,hG,hQ,hF⟩ := H.rescaled_chart R hq hn
  let y := position S q.1⁻¹ p+q.1 • q.2
  have hd := dilation_jets hU hG hy hF
  have ha := value_dilation hd v affineSixth 1 affineSixth_spatialOrder
  have hh := value_dilation hd v higherSixth 3 higherSixth_spatialOrder
  let f := Tree.realize (fieldDerivatives G y) v
  have h := hQ.sixth hy v
  change value affineSixth f 0+value higherSixth f 0=0 at h
  constructor
  · have h₄ := obstruction_dilation hU hG hy hF v
    rw [hQ.quartic hy v,smul_zero] at h₄
    exact h₄
  · change sixthPart (sampled S R) higherSixth q v=q.1^3 • value higherSixth f 0 at hh
    change sixthPart (sampled S R) affineSixth q v=q.1^1 • value affineSixth f 0 at ha
    rw [hh,ha,pow_one,smul_smul,← pow_succ,← smul_add,add_comm,h,smul_zero]

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Jet
variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem smooth_family_spatial_jets {U : Set (ℝ × (Space d))} {F : ℝ × (Space d) → (Cubic d)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (n : ℕ) :
    ContinuousOn (fun q : ℝ × (Space d) ↦ fieldDerivatives (fun z ↦ F (q.1,z)) q.2 n) U := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Space d)
  let M : SpatialForm (ℝ × (Space d)) (Cubic d) n →L[ℝ] SpatialForm (Space d) (Cubic d) n := ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ L)
  have hc : ContinuousOn (fun q ↦ M (iteratedFDeriv ℝ n F q)) U :=
    M.continuous.comp_continuousOn (ContinuousOn.continuousOn_iteratedFDeriv hF hU (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))
  apply hc.congr
  intro q hq
  obtain ⟨g,hg,he⟩ := local_smooth_representative hU hF hq
  let b : ℝ × (Space d) := (q.1,0)
  have hi : ContinuousAt (fun z : (Space d) ↦ (q.1,z)) q.2 := continuousAt_const.prodMk continuousAt_id
  have hh : (fun z ↦ g (q.1,z)) =ᶠ[𝓝 q.2] (fun z ↦ F (q.1,z)) := he.comp_tendsto hi.tendsto
  change iteratedFDeriv ℝ n (fun z ↦ F (q.1,z)) q.2=M (iteratedFDeriv ℝ n F q)
  rw [← (hh.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,← (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  have hb (z : (Space d)) : b+L z=(q.1,z) := by ext <;> simp [b,L]
  have heq : (fun z ↦ g (q.1,z))=(fun x ↦ g (b+x)) ∘ L := funext fun z ↦ congrArg g (hb z).symm
  have hshift : ContDiff ℝ ∞ (fun x ↦ g (b+x)) := hg.comp (contDiff_const.add contDiff_id)
  rw [heq,L.iteratedFDeriv_comp_right hshift _ (i := n) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n),iteratedFDeriv_comp_add_left,hb]
  rfl

set_option maxHeartbeats 800000 in
theorem continuous_realizations {Y : Type} [TopologicalSpace Y] {W : Set Y} {D : Y → Derivatives d}
    (hD : ∀ n, ContinuousOn (fun y ↦ D y n) W) (v : (Space d)) (t : Tree) : ContinuousOn (fun y ↦ t.realize (D y) v) W := by
  have hK {a : Y → (Cubic d)} {b c : Y → (Space d)} (ha : ContinuousOn a W) (hb : ContinuousOn b W) (hc : ContinuousOn c W) :
      ContinuousOn (fun y ↦ K (a y) (b y) (c y)) W := by
    let I : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
    exact ((I.continuous.comp_continuousOn ha).clm_apply hb).clm_apply hc
  have hlist {n : ℕ} (f : Fin n → Y → (Space d)) (hf : ∀ i, ContinuousOn (f i) W) :
      ContinuousOn (fun y ↦ symmetricPart (D y n) (fun i ↦ f i y)) W := by
    simp only [symmetricPart_apply]
    apply (continuousOn_const (c := (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹)).smul
    apply continuousOn_finsetSum
    intro σ _
    apply (hD n).eval
    exact continuousOn_pi.mpr fun i ↦ hf (σ i)
  induction t with
  | direction => exact continuousOn_const
  | k a b ha hb =>
    apply hK _ ha hb
    exact hlist (n := 0) (fun i _ ↦ ([] : List (Space d)).get i) (fun i ↦ Fin.elim0 i)
  | j p a b hp ha hb =>
    apply hK _ ha hb
    apply hlist (n := 1) (fun i y ↦ [p.realize (D y) v].get i)
    intro i; fin_cases i; assumption
  | hess p q a b hp hq ha hb =>
    apply hK _ ha hb
    apply hlist (n := 2) (fun i y ↦ [p.realize (D y) v,q.realize (D y) v].get i)
    intro i; fin_cases i <;> assumption
  | third p q s a b hp hq hs ha hb =>
    apply hK _ ha hb
    apply hlist (n := 3) (fun i y ↦ [p.realize (D y) v,q.realize (D y) v,s.realize (D y) v].get i)
    intro i; fin_cases i <;> assumption
  | fourth p q s t a b hp hq hs ht ha hb =>
    apply hK _ ha hb
    apply hlist (n := 4) (fun i y ↦ [p.realize (D y) v,q.realize (D y) v,s.realize (D y) v,t.realize (D y) v].get i)
    intro i; fin_cases i <;> assumption

set_option maxHeartbeats 800000 in
theorem smooth_family_spatial_value {U : Set (ℝ × (Space d))} {F : ℝ × (Space d) → (Cubic d)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (P : TimePolynomial) (v : (Space d)) : ContinuousOn (fun q : ℝ × (Space d) ↦ value P (Tree.realize (fieldDerivatives (fun z ↦ F (q.1,z)) q.2) v) 0) U := by
  induction P with
  | nil => exact continuousOn_const
  | cons m ms ih => exact ((continuousOn_const (c := (m.coeff:ℝ)*(0:ℝ)^m.power)).smul (continuous_realizations (smooth_family_spatial_jets hU hF) v m.tree)).add ih

end EuclideanMidpointRigidity.Jet

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
open Jet
variable {d : ℕ}

theorem continuous_quarticPart {U : Set (ℝ × (Space d))} {F : ℝ × (Space d) → (Cubic d)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (v : (Space d)) :
    ContinuousOn (fun q ↦ quarticPart F q v) U := by
  let J := fun q ↦ (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))
  have hJ : ContinuousOn J U := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hK {c : ℝ × (Space d) → (Cubic d)} {x y : ℝ × (Space d) → (Space d)} (hc : ContinuousOn c U) (hx : ContinuousOn x U) (hy : ContinuousOn y U) :
      ContinuousOn (fun q ↦ K (c q) (x q) (y q)) U := by
    let L : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
    exact ((L.continuous.comp_continuousOn hc).clm_apply hx).clm_apply hy
  have hv : ContinuousOn (fun _ : ℝ × (Space d) ↦ v) U := continuousOn_const
  have hb := hK hF.continuousOn hv hv
  have h₁ := hK hF.continuousOn hv (hK (hJ.clm_apply hv) hv hv)
  have h₂ := hK (hJ.clm_apply hb) hv hv
  have h₃ := hK (hJ.clm_apply hv) hv hb
  have hsp (q : ℝ × (Space d)) (hq : q ∈ U) : fderiv ℝ (fun z ↦ F (q.1,z)) q.2=J q :=
    (((hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  apply ((((continuousOn_const (c := (2:ℝ))).smul h₁).add ((continuousOn_const (c := (5:ℝ))).smul h₂)).sub ((continuousOn_const (c := (4:ℝ))).smul h₃)).congr
  intro q hq
  simp only [quarticPart,hsp q hq,obstruction,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

theorem limit_equations {S : LiftedSection d} (H : HorizontalPatch S) {p : Space d} (R : ShearInverse S.axis S.domain p) {z : (Space d)} (hz : (0,z) ∈ R.domain) (v : (Space d)) :
    quarticPart (sampled S R) (0,z) v=0 ∧ sixthPart (sampled S R) higherSixth (0,z) v=0 := by
  let i := fun r : ℝ ↦ (r,z)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hver : ∀ᶠ r in 𝓝 (0:ℝ), i r ∈ R.domain := hi.continuousAt (R.isOpen.mem_nhds hz)
  let F := sampled S R
  have hF : ContDiffOn ℝ ∞ F R.domain := smooth_sampled R
  have h₄ : ContinuousAt (fun r ↦ quarticPart F (i r) v) 0 := ContinuousAt.comp (f := i) (x := (0:ℝ))
    ((continuous_quarticPart R.isOpen hF v).continuousAt (R.isOpen.mem_nhds hz)) hi.continuousAt
  have h₆ (P : TimePolynomial) : ContinuousAt (fun r ↦ sixthPart F P (i r) v) 0 :=
    ContinuousAt.comp (f := i) (x := (0:ℝ)) ((smooth_family_spatial_value R.isOpen hF P v).continuousAt (R.isOpen.mem_nhds hz)) hi.continuousAt
  constructor
  · exact eq_at_zero_of_punctured h₄ continuousAt_const (hver.mono fun r hr hn ↦ (H.sampled_equations R hr hn v).1)
  · have hc : ContinuousAt (fun r ↦ sixthPart F higherSixth (i r) v+r^2 • sixthPart F affineSixth (i r) v) 0 :=
      (h₆ higherSixth).add ((continuousAt_id.pow 2).smul (h₆ affineSixth))
    have h := eq_at_zero_of_punctured hc (continuousAt_const (y := (0:(Space d)))) (hver.mono fun r hr hn ↦ (H.sampled_equations R hr hn v).2)
    simpa only [zero_pow (by decide : 2≠0),zero_smul,add_zero] using h

theorem fixed_limit_axis {S : LiftedSection d} (H : HorizontalPatch S) {p : Space d} (R : ShearInverse S.axis S.domain p) {r : ℝ} (hr : 0< r) (hB : ∀ z ∈ ball (0:(Space d)) r, (0,z) ∈ R.domain) {z : (Space d)} (hz : z ∈ ball (0:(Space d)) r) :
    S.axis (R.inverse (0,z))=S.axis p := by
  have hder (y : (Space d)) (hy : y ∈ ball (0:(Space d)) r) : HasFDerivAt (𝕜 := ℝ) (fun w ↦ S.axis (R.inverse (0,w))) 0 y := by
    have hh := ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds (R.maps (hB y hy)))).differentiableAt (by simp)).hasFDerivAt.comp y (R.spatial (0,y) (hB y hy))
    let A := fderiv ℝ S.axis (R.inverse (0,y))
    change HasFDerivAt (𝕜 := ℝ) (fun w ↦ S.axis (R.inverse (0,w))) (A.comp ((0:ℝ) • ContinuousLinearMap.id ℝ (Space d)-A)) y at hh
    have hz : A.comp ((0:ℝ) • ContinuousLinearMap.id ℝ (Space d)-A)=0 := by
      ext v : 1
      change A ((0:ℝ) • v-A v)=0
      rw [zero_smul,zero_sub,map_neg,show A (A v)=0 from H.square_zero (R.maps (hB y hy)) v,neg_zero]
    rwa [hz] at hh
  have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun y hy ↦ (hder y hy).differentiableAt.differentiableWithinAt) (fun {y} hy ↦ (hder y hy).fderiv) hz (mem_ball_self hr)
  rwa [R.center 0 R.origin] at h

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial
namespace EuclideanMidpointRigidity

def PolynomialGerm (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], f =ᶠ[𝓝 0] P.eval

namespace PolynomialGerm

theorem congr {f g : ℝ → ℝ} (hf : PolynomialGerm f) (he : g =ᶠ[𝓝 0] f) : PolynomialGerm g := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P,he.trans hP⟩

theorem quadratic (a b c : ℝ) : PolynomialGerm (fun t ↦ a+t*b+t^2*c) := by
  refine ⟨C a+X*C b+X^2*C c,Eventually.of_forall fun t ↦ ?_⟩
  simp; ring

theorem sub {f g : ℝ → ℝ} (hf : PolynomialGerm f) (hg : PolynomialGerm g) : PolynomialGerm (fun t ↦ f t-g t) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  refine ⟨P-Q,?_⟩
  filter_upwards [hP,hQ] with t hp hq
  simp [hp,hq]

theorem add {f g : ℝ → ℝ} (hf : PolynomialGerm f) (hg : PolynomialGerm g) : PolynomialGerm (fun t ↦ f t+g t) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  refine ⟨P+Q,?_⟩
  filter_upwards [hP,hQ] with t hp hq
  simp [hp,hq]

theorem scale {f : ℝ → ℝ} (hf : PolynomialGerm f) (c : ℝ) : PolynomialGerm (fun t ↦ c*f t) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨C c*P,hP.mono fun t ht ↦ ?_⟩
  simp [ht]

theorem eval_constant_of_bounded (P : ℝ[X]) (M : ℝ) (hb : ∀ t, |P.eval t|≤ M) (t : ℝ) : P.eval t=P.eval 0 := by
  have h : P.natDegree≤0 := by
    by_contra! h
    have hd := natDegree_pos_iff_degree_pos.mp h
    rcases le_total 0 P.leadingCoeff with hp|hn
    · obtain ⟨x,hx⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg hd hp).eventually_gt_atTop M).exists
      exact (not_lt_of_ge ((le_abs_self _).trans (hb x))) hx
    · obtain ⟨x,hx⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos hd hn).eventually_lt_atBot (-M)).exists
      linarith [neg_le_abs (P.eval x),hb x]
  rw [eq_C_of_natDegree_le_zero h,eval_C,eval_C]

theorem constant_of_square_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, PolynomialGerm (f i))
    (c : ℝ) (hc : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (f i t)^2=c) (i : ι) :
    f i =ᶠ[𝓝 0] (fun _ ↦ f i 0) := by
  classical
  choose P hP using hf
  let Q := ∑ j, (P j)^2
  have he (t : ℝ) : Q.eval t=∑ j, ((P j).eval t)^2 := by simp [Q,Polynomial.eval_finsetSum]
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, f j t=(P j).eval t := eventually_all.mpr hP
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), Q.eval t=(C c).eval t := by
    filter_upwards [hc,hp] with t ht h
    simpa only [he,eval_C,← h] using ht
  have hQ := Q.eq_of_infinite_eval_eq (C c) (infinite_of_mem_nhds 0 hn)
  have hsum (t : ℝ) : ∑ j, ((P j).eval t)^2=c := by rw [← he,hQ,eval_C]
  have hbound (t : ℝ) : |(P i).eval t|≤|c|+1 := by
    have hh : ((P i).eval t)^2≤ c := (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((P j).eval t)) (Finset.mem_univ i)).trans_eq (hsum t)
    have hc' := le_abs_self c
    by_cases h : 0≤(P i).eval t
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg ((P i).eval t-1/2)]
    · rw [abs_of_neg (lt_of_not_ge h)]; nlinarith [sq_nonneg ((P i).eval t+1/2)]
  exact (hP i).mono fun t ht ↦ ht.trans ((eval_constant_of_bounded (P i) _ hbound t).trans (hP i).eq_of_nhds.symm)

end PolynomialGerm
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

def squareValue (B : ((Space d) →L[ℝ] (Space d))) (w : (Space d)) := ⟪B w,w⟫_ℝ

theorem killing_chord {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W) (hv : Convex ℝ W) (hB : DifferentiableOn ℝ B W)
    (hK : ∀ x ∈ W, ∀ w, squareValue (fderiv ℝ B x w) w=0) {x y : (Space d)} (hx : x ∈ W) (hy : y ∈ W) :
    squareValue (B y) (y-x)=squareValue (B x) (y-x) := by
  let w := y-x
  let L := fun t : ℝ ↦ x+t • w
  let f := fun t : ℝ ↦ squareValue (B (L t)) w
  have hL (t : ℝ) : HasDerivAt L w t := by
    simpa only [L,zero_add,one_smul,id_eq] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const w)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ W := by
    have h := hv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    dsimp only [L,w]
    module
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have h := ((hB.differentiableAt (hW.mem_nhds (hm t ht))).hasFDerivAt.comp_hasDerivAt t (hL t)).clm_apply (hasDerivAt_const t w)
    have h' := h.inner ℝ (hasDerivAt_const t w)
    have hz : ⟪(fderiv ℝ B (L t) w) w,w⟫_ℝ =0 := hK _ (hm t ht) w
    simpa only [f,squareValue,Function.comp_apply,map_zero,add_zero,zero_add,inner_zero_right,hz] using h'
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ)<1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s ⟨hs.1.le,hs.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hd t ⟨ht.1.le,ht.2.le⟩).deriv,sub_zero,div_one] at he
  have hh : f 1=f 0 := sub_eq_zero.mp he.symm
  simpa only [f,L,w,one_smul,zero_smul,add_zero,add_sub_cancel] using hh

private theorem quadratic_line (A : ((Space d) →L[ℝ] (Space d))) (b v : (Space d)) :
    PolynomialGerm (fun t : ℝ ↦ squareValue A (b+t • v)) := by
  apply (PolynomialGerm.quadratic (squareValue A b) (⟪A b,v⟫_ℝ +⟪A v,b⟫_ℝ) (squareValue A v)).congr
  apply Eventually.of_forall; intro t
  simp only [squareValue,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem polynomial_direction {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W)
    (hc : ∀ x ∈ W, ∀ y ∈ W, squareValue (B y) (y-x)=squareValue (B x) (y-x))
    {p : (Space d)} (hp : p ∈ W) (v w : (Space d)) : PolynomialGerm (fun t : ℝ ↦ squareValue (B (p+t • v)) w) := by
  have hnear (b : (Space d)) : ∀ᶠ t in 𝓝 (0:ℝ), p+t • b ∈ W := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    (hW.mem_nhds (by simpa using hp : p+(0:ℝ) • b ∈ W))
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), p-t • w ∈ W := by
    simpa only [smul_neg,← sub_eq_add_neg] using hnear (-w)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0< t := self_mem_nhdsWithin
  obtain ⟨s,hs,ha,hb⟩ := (hpos.and (((hnear w).and hm).filter_mono nhdsWithin_le_nhds)).exists
  let Q := fun (x : (Space d)) (t : ℝ) ↦ squareValue (B x) ((p-x)+t • v)
  have hQ (x : (Space d)) : PolynomialGerm (Q x) := quadratic_line _ _ _
  let a := p+s • w
  let b := p-s • w
  apply ((((hQ a).add (hQ b)).sub ((hQ p).scale 2)).scale (2*s^2)⁻¹).congr
  filter_upwards [hnear v] with t ht
  let y := p+t • v
  have h (x : (Space d)) (hx : x ∈ W) : Q x t=squareValue (B y) (y-x) := by
    have e : p-x+t • v=y-x := by dsimp only [y]; abel
    exact (congrArg (squareValue (B x)) e).trans (hc x hx y ht).symm
  have hya : y-a=t • v-s • w := by dsimp only [y,a]; abel
  have hyb : y-b=t • v+s • w := by dsimp only [y,b]; abel
  have hyp : y-p=t • v := by dsimp only [y]; abel
  change squareValue (B y) w=(2*s^2)⁻¹*((Q a t+Q b t)-2*Q p t)
  rw [h a ha,h b hb,h p hp,hya,hyb,hyp]
  simp only [squareValue,map_sub,map_add,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  field_simp [hs.ne']
  ring

theorem polynomial_entry {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W)
    (hc : ∀ x ∈ W, ∀ y ∈ W, squareValue (B y) (y-x)=squareValue (B x) (y-x))
    (hB : ∀ x ∈ W, ∀ v w, ⟪B x v,w⟫_ℝ =⟪v,B x w⟫_ℝ) {p : (Space d)} (hp : p ∈ W) (v a b : (Space d)) :
    PolynomialGerm (fun t : ℝ ↦ ⟪B (p+t • v) a,b⟫_ℝ) := by
  have H := polynomial_direction hW hc hp v
  apply ((((H (a+b)).sub (H a)).sub (H b)).scale (1/2)).congr
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), p+t • v ∈ W := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    (hW.mem_nhds (by simpa using hp : p+(0:ℝ) • v ∈ W))
  filter_upwards [ht] with t ht
  simp only [squareValue,map_add,inner_add_left,inner_add_right,hB _ ht b a,real_inner_comm b (B (p+t • v) a)]
  ring

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def entry (J : (Space d) →L[ℝ] (Cubic d)) (u l x y : (Space d)) := ⟪K (J l) u x,y⟫_ℝ

theorem entry_swap (J : (Space d) →L[ℝ] (Cubic d)) (u l x y : (Space d)) : entry J u l x y=entry J u l y x :=
  jetEntry_swap₂ J l u x y

theorem inner_slot (c : (Cubic d)) (x y z : (Space d)) : ⟪K c x y,z⟫_ℝ =⟪K c z x,y⟫_ℝ :=
  (cubicEntry_swap₂ c x y z).trans (cubicEntry_swap₁ c x z y)

theorem scalar_rows {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u)
    (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    let B := K c u
    let A := entry J u
    2*A v v v-4*A v v (B v)+10*A (B v) v v=0 ∧
      -4*A v v v-4*A v v (B v)+20*A (B v) v v=0 := by
  let B := K c u
  let A := entry J u
  have hK (x y : (Space d)) : K (0:(Cubic d)) x y=0 := rfl
  have hR (l x y : (Space d)) : ⟪K (J l) x y,u⟫_ℝ =A l x y := inner_slot _ _ _ _
  have hA (l x : (Space d)) : A l u x=0 := by simp only [A,entry,hJ,inner_zero_left]
  have hv (w : (Space d)) : ⟪K c v w,u⟫_ℝ =⟪w,B v⟫_ℝ := by rw [K_selfAdjoint,K_symm c v u]
  have he (w : (Space d)) : ⟪K c u w,u⟫_ℝ =⟪w,u⟫_ℝ := by rw [K_selfAdjoint,hu]
  have hw (w : (Space d)) : ⟪K c u w,v⟫_ℝ =⟪w,B v⟫_ℝ := K_selfAdjoint _ _ _ _
  have htor (l x : (Space d)) : ⟪K (J l) u x,B v⟫_ℝ =A l x (B v) := rfl
  have htv (l x : (Space d)) : ⟪K (J l) u x,v⟫_ℝ =A l x v := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  have ha := row31_zero hE u v u
  have hb := row22_zero hE v u v
  simp only [row31,row22,term,K_symm c v u,hu,hU,hK,hJ,h₀,hv,he,hw,hR,htor,htv,hA,
    K_symm (J v) v u,inner_zero_left,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at ha hb
  change 2*A v v v-4*A v v (B v)+10*A (B v) v v=0 ∧ -4*A v v v-4*A v v (B v)+20*A (B v) v v=0
  dsimp only [A,B,entry] at ha hb ⊢
  have hz (l : (Space d)) : ⟪K (J l) u v,u⟫_ℝ =0 := by rw [K_selfAdjoint,hJ,inner_zero_right]
  have hswap : ⟪K (J v) u (K c u v),v⟫_ℝ =⟪K (J v) u v,K c u v⟫_ℝ := jetEntry_swap₂ J v u _ _
  simp only [hz,K_symm (J (K c u v)) v u,hswap,mul_zero] at ha hb
  constructor <;> linarith only [ha,hb]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev RealTrilinear (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ

namespace RealTrilinear

def six (A : RealTrilinear E) (x y z : E) :=
  A x y z+A x z y+A y x z+A y z x+A z x y+A z y x

def symmetrize (A : RealTrilinear E) : RealTrilinear E where
  toFun x := LinearMap.mk₂ ℝ (six A x)
    (by intros; simp only [six,map_add,LinearMap.add_apply,add_apply]; ring)
    (by intros; simp only [six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [six,map_add,LinearMap.add_apply,add_apply]; ring)
    (by intros; simp only [six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]; ring)
  map_add' x y := by ext v w; simp only [LinearMap.mk₂_apply,six,map_add,LinearMap.add_apply,add_apply]; ring
  map_smul' r x := by ext v w; simp only [LinearMap.mk₂_apply,six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private def defect (A : RealTrilinear E) (B : E →ₗ[ℝ] E) (v : E) :=
  5*(A (B v) v v+A v (B v) v+A v v (B v))-23*A v v v

set_option maxHeartbeats 1600000 in
theorem six_zero {A : RealTrilinear E} {B : E →ₗ[ℝ] E}
    (h : ∀ v, 5*(A (B v) v v+A v (B v) v+A v v (B v))=23*A v v v)
    {x y z : E} {a b c : ℝ} (hx : B x=a • x) (hy : B y=b • y) (hz : B z=c • z)
    (hbound : a+b+c≤3) : six A x y z=0 := by
  let f := defect A B
  have hzero (v : E) : f v=0 := sub_eq_zero.mpr (h v)
  have hpolar : (5*(a+b+c)-23)*six A x y z=
      f (x+y+z)-f (x+y)-f (x+z)-f (y+z)+f x+f y+f z := by
    simp only [f,defect,six,map_add,LinearMap.add_apply,add_apply,hx,hy,hz,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]
    ring
  simp only [hzero,sub_self,add_zero] at hpolar
  exact (mul_eq_zero.mp hpolar).resolve_left (by linarith)

theorem diagonal_zero {ι : Type*} (B : Module.Basis ι ℝ E) (L : E →ₗ[ℝ] E) (b : ι → ℝ)
    (he : ∀ i, L (B i)=b i • B i) (hb : ∀ i, b i≤1) (A : RealTrilinear E)
    (h : ∀ v, 5*(A (L v) v v+A v (L v) v+A v v (L v))=23*A v v v) (v : E) : A v v v=0 := by
  have hz : symmetrize A=0 := by
    apply B.ext; intro i
    apply B.ext; intro j
    apply B.ext; intro k
    change six A (B i) (B j) (B k)=0
    exact six_zero h (he i) (he j) (he k) (by linarith [hb i,hb j,hb k])
  have hh : six A v v v=0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hz v) v) v
  dsimp only [six] at hh
  linarith

end RealTrilinear
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def entryForm (J : (Space d) →L[ℝ] (Cubic d)) (u : (Space d)) : RealTrilinear (Space d) where
  toFun l := LinearMap.mk₂ ℝ (entry J u l)
    (by intros; simp [entry,K_add_right,inner_add_left])
    (by intros; simp [entry,K_smul_right,real_inner_smul_left])
    (by intros; simp [entry,inner_add_right])
    (by intros; simp [entry,real_inner_smul_right])
  map_add' x y := by
    ext v w
    change entry J u (x+y) v w = entry J u x v w + entry J u y v w
    simp only [entry,map_add,K_add_coeff,inner_add_left]
  map_smul' r x := by
    ext v w
    change entry J u (r • x) v w = r * entry J u x v w
    simp only [entry,map_smul,K_smul_coeff,real_inner_smul_left]

structure SliceFrame (c : (Cubic d)) (u : (Space d)) where
  n : ℕ
  basis : OrthonormalBasis (Unit ⊕ Fin n) ℝ (Space d)
  eigenvalue : Unit ⊕ Fin n → ℝ
  eigen : ∀ i, K c u (basis i)=eigenvalue i • basis i
  bound : ∀ i, eigenvalue i≤1

theorem diagonal_identities {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    entry J u v v v=0 ∧ entry J u (K c u v) v v=0 := by
  let B := (c.val u).toLinearMap
  let A := entryForm J u
  have h (w : (Space d)) : 5*(A (B w) w w+A w (B w) w+A w w (B w))=23*A w w w := by
    change 5*(entry J u (K c u w) w w+entry J u w (K c u w) w+entry J u w w (K c u w))=23*entry J u w w w
    rw [entry_swap J u w (K c u w) w]
    obtain ⟨h₁,h₂⟩ := scalar_rows hE hu hJ hU w
    linarith only [h₁,h₂]
  have hp : entry J u v v v=0 := RealTrilinear.diagonal_zero F.basis.toBasis B F.eigenvalue F.eigen F.bound A h v
  obtain ⟨h₁,h₂⟩ := scalar_rows hE hu hJ hU v
  exact ⟨hp,by linarith only [h₁,h₂,hp]⟩

private theorem repeated_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u x y : (Space d)} {b s : ℝ}
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0)
    (hx : K c u x=b • x) (hy : K c u y=s • y) :
    (4*s+12*b-4)*entry J u x x y=0 := by
  have h := row22_zero hE y u x
  have hK (v w : (Space d)) : K (0:(Cubic d)) v w=0 := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  have he (w : (Space d)) : ⟪K c u w,y⟫_ℝ =s*⟪w,y⟫_ℝ := by rw [K_selfAdjoint,hy,real_inner_smul_right]
  simp only [row22,term,K_symm c x u,hu,hJ,hU,hK,h₀,he,hx,map_smul,K_smul_coeff,K_smul_right,K_symm (J x) x u,
    inner_zero_left,real_inner_smul_left,mul_zero,add_zero,zero_add,sub_zero] at h
  dsimp only [entry]
  linarith only [h]

theorem weighted_diagonal {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0)
    {x y : (Space d)} {b s : ℝ} (hx : K c u x=b • x) (hy : K c u y=s • y) :
    (1/2-2*b)*entry J u y x x=0 := by
  let A := entryForm J u
  let B := (c.val u).toLinearMap
  have h₁ (v : (Space d)) : A v v v=0 := (diagonal_identities F hE hu hJ hU v).1
  have h₂ (v : (Space d)) : A (B v) v v=0 := (diagonal_identities F hE hu hJ hU v).2
  have he₁ : B x=b • x := hx
  have he₂ : B y=s • y := hy
  have hswap : A x y x=A x x y := entry_swap J u x y x
  have ht : 2*A x x y+A y x x=0 := by
    have hp := h₁ (x+y)
    have hm := h₁ (x-y)
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h₁,hswap] at hp hm
    linarith only [hp,hm]
  have hs : 2*b*A x x y+s*A y x x=0 := by
    have hp := h₂ (x+y)
    have hm := h₂ (x-y)
    simp only [map_add,map_sub,he₁,he₂,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h₁,hswap] at hp hm
    linarith only [hp,hm]
  have hdiff : (s-b)*A y x x=0 := by linear_combination hs-b*ht
  by_cases he : s=b
  · subst s
    have hr : (4*b+12*b-4)*A x x y=0 := repeated_row hE hu hJ hU hx hy
    change (1/2-2*b)*A y x x=0
    linear_combination (1/2-2*b)*ht+hr/4
  · change (1/2-2*b)*A y x x=0
    rw [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr he),mul_zero]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def sliceMap (u : (Space d)) : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d)) := (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) u).comp (cubicSubspace d).subtypeL

theorem trace_rate_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    operatorTrace (weightDerivative (sliceMap u c) (sliceMap u (J v)))=0 := by
  rw [operatorTrace_in_basis F.basis]
  apply Finset.sum_eq_zero
  intro i _
  have he : ∀ j, sliceMap u c (F.basis j)=F.eigenvalue j • F.basis j := F.eigen
  have hs : ∀ x y, ⟪x,sliceMap u c y⟫_ℝ =⟪sliceMap u c x,y⟫_ℝ := fun x y ↦ (K_selfAdjoint c u x y).symm
  rw [operatorEntry_weight_rate F.basis (sliceMap u c) (sliceMap u (J v)) F.eigenvalue hs he]
  let x := F.basis i
  let b := F.eigenvalue i
  change (1/2-b-b)*⟪x,K (J v) u x⟫_ℝ =0
  let M := ((1/2-2*b) : ℝ) • ((innerSL ℝ x).comp (((ContinuousLinearMap.apply ℝ (Space d) x).comp (sliceMap u)).comp J))
  have hm (j) : M (F.basis j)=0 := by
    change (1/2-2*b)*⟪x,K (J (F.basis j)) u x⟫_ℝ =0
    rw [show ⟪x,K (J (F.basis j)) u x⟫_ℝ =⟪K (J (F.basis j)) u x,x⟫_ℝ from real_inner_comm _ _]
    exact weighted_diagonal F hE hu hJ hU (F.eigen i) (F.eigen j)
  rw [show 1/2-b-b=1/2-2*b by ring]
  change M v=0
  rw [← F.basis.sum_repr v,map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul,hm,smul_zero]

theorem shifted_trace (B : ((Space d) →L[ℝ] (Space d))) :
    operatorTrace ((B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)).comp (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)))=
      operatorTrace ((1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d))-operatorTrace (weightedOperator B) := by
  have he : (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)).comp (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d))=
      (1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d)-weightedOperator B := by
    ext w : 1
    simp only [weightedOperator,ContinuousLinearMap.comp_apply,smul_apply,sub_apply,ContinuousLinearMap.id_apply,map_sub,map_smul]
    module
  rw [he]
  exact map_sub (LinearMap.trace ℝ (Space d)) _ _

theorem square_sum_trace {ι : Type*} [Fintype ι] (F : OrthonormalBasis ι ℝ (Space d)) (L : ((Space d) →L[ℝ] (Space d)))
    (hs : ∀ v w, ⟪L v,w⟫_ℝ =⟪v,L w⟫_ℝ) :
    (∑ i : ι × ι, (operatorEntry F L i.1 i.2)^2)=operatorTrace (L.comp L) := by
  have he (i j : ι) : operatorEntry F L j i=operatorEntry F L i j := by
    change ⟪F j,L (F i)⟫_ℝ =⟪F i,L (F j)⟫_ℝ
    rw [← hs,real_inner_comm]
  rw [operatorTrace_in_basis F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [operatorEntry_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j i,sq]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

theorem killing_trace_rigidity {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W) (hB : DifferentiableOn ℝ B W)
    (hs : ∀ x ∈ W, ∀ a b, ⟪B x a,b⟫_ℝ =⟪a,B x b⟫_ℝ)
    (hk : ∀ x ∈ W, ∀ v, squareValue (fderiv ℝ B x v) v=0)
    (htr : ∀ x ∈ W, ∀ v, operatorTrace (weightDerivative (B x) (fderiv ℝ B x v))=0)
    {p : (Space d)} (hp : p ∈ W) : fderiv ℝ B p=0 := by
  let D : ((Space d) →L[ℝ] (Space d)) := (1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)
  let L := fun x ↦ B x-D
  have dL (x : (Space d)) (hx : x ∈ W) : HasFDerivAt L (fderiv ℝ B x) x := (hB.differentiableAt (hW.mem_nhds hx)).hasFDerivAt.sub_const D
  have hL (x : (Space d)) (hx : x ∈ W) (a b : (Space d)) : ⟪L x a,b⟫_ℝ =⟪a,L x b⟫_ℝ := by
    simp only [L,D,sub_apply,smul_apply,ContinuousLinearMap.id_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs x hx]
  obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let V := ball p δ
  have hpV : p ∈ V := mem_ball_self hδ
  have hc (x : (Space d)) (hx : x ∈ V) (y : (Space d)) (hy : y ∈ V) : squareValue (L y) (y-x)=squareValue (L x) (y-x) :=
    killing_chord isOpen_ball (convex_ball _ _) (fun q hq ↦ (dL q (hδW hq)).differentiableAt.differentiableWithinAt)
      (fun q hq v ↦ by rw [(dL q (hδW hq)).fderiv]; exact hk q (hδW hq) v) hx hy
  let F := EuclideanSpace.basisFun (Fin d) ℝ
  ext v : 1
  let ℓ := fun t : ℝ ↦ p+t • v
  have dl (t : ℝ) : HasDerivAt ℓ v t := by
    simpa only [ℓ,zero_add,one_smul,id_eq] using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const v)
  have hl₀ : ℓ 0=p := by simp [ℓ]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ℓ t ∈ V := (dl 0).continuousAt (isOpen_ball.mem_nhds (hl₀.symm ▸ hpV))
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hnear
  have hrW (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : ℓ t ∈ W := hδW (hrV ht)
  let T := fun t ↦ operatorTrace (weightedOperator (B (ℓ t)))
  have hdt (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : HasDerivAt T 0 t := by
    have h := (hB.differentiableAt (hW.mem_nhds (hrW t ht))).hasFDerivAt.comp_hasDerivAt t (dl t)
    have H := hasDerivAt_operatorTrace F (hasDerivAt_weightedOperator h)
    change HasDerivAt T (operatorTrace (weightDerivative (B (ℓ t)) (fderiv ℝ B (ℓ t) v))) t at H
    rwa [htr _ (hrW t ht) v] at H
  have hT (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : T t=T 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun s hs ↦ (hdt s hs).differentiableAt.differentiableWithinAt) (fun {s} hs ↦ (hdt s hs).deriv) ht (mem_ball_self hr)
  let f := fun (i : Fin d × Fin d) (t : ℝ) ↦ operatorEntry F (L (ℓ t)) i.1 i.2
  have hf (i : Fin d × Fin d) : PolynomialGerm (f i) :=
    (polynomial_entry isOpen_ball hc (fun x hx ↦ hL x (hδW hx)) hpV v (F i.2) (F i.1)).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hc' : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (f i t)^2=operatorTrace ((1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d))-T 0 := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
    change (∑ i : Fin d × Fin d, (operatorEntry F (L (ℓ t)) i.1 i.2)^2)=_
    rw [square_sum_trace F _ (hL _ (hrW t ht)),shifted_trace]
    exact congrArg (_-·) (hT t ht)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, f i t=f i 0 := eventually_all.mpr fun i ↦ PolynomialGerm.constant_of_square_sum f hf _ hc' i
  have hconst : (L ∘ ℓ) =ᶠ[𝓝 (0:ℝ)] (fun _ ↦ L p) := by
    filter_upwards [he] with t ht
    apply sub_eq_zero.mp
    apply operator_zero_of_entries F
    intro i j
    have h := ht (i,j)
    change operatorEntry F (L (ℓ t)) i j=operatorEntry F (L (ℓ 0)) i j at h
    rw [hl₀] at h
    simpa only [operatorEntry,sub_apply,inner_sub_right,sub_eq_zero,Function.comp_apply] using h
  have h' : HasDerivAt (L ∘ ℓ) (fderiv ℝ B p v) 0 := by
    have H := (dL (ℓ 0) (hl₀.symm ▸ hp)).comp_hasDerivAt (0:ℝ) (dl 0)
    simpa only [hl₀] using H
  exact h'.unique ((hasDerivAt_const 0 (L p)).congr_of_eventuallyEq hconst)

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

theorem constant_slice {W : Set (Space d)} {C : (Space d) → (Cubic d)} {u : (Space d)} (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W)
    (hQ : QuarticOn W C) (he : ∀ x ∈ W, K (C x) u u=u)
    (hU : ∀ x ∈ W, fderiv ℝ C x u=0) (hF : ∀ x ∈ W, Nonempty (SliceFrame (C x) u))
    {p : (Space d)} (hp : p ∈ W) (v w : (Space d)) : K (fderiv ℝ C p v) u w=0 := by
  let B := fun x ↦ sliceMap u (C x)
  have dB (x : (Space d)) (hx : x ∈ W) : HasFDerivAt B ((sliceMap u).comp (fderiv ℝ C x)) x :=
    (sliceMap u).hasFDerivAt.comp x ((hC.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hJ (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : K (fderiv ℝ C x l) u u=0 := by
    let L := (ContinuousLinearMap.apply ℝ (Space d) u).comp (sliceMap u)
    have h : HasFDerivAt (L ∘ C) (L.comp (fderiv ℝ C x)) x :=
      L.hasFDerivAt.comp x ((hC.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hh : L ∘ C =ᶠ[𝓝 x] (fun _ ↦ u) := (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx).mono fun y hy ↦ he y hy
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const u x).congr_of_eventuallyEq hh)) l
  have hk (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : squareValue (fderiv ℝ B x l) l=0 := by
    rw [(dB x hx).fderiv]
    exact (diagonal_identities (hF x hx).some (hQ hx) (he x hx) (hJ x hx) (hU x hx) l).1
  have htr (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : operatorTrace (weightDerivative (B x) (fderiv ℝ B x l))=0 := by
    rw [(dB x hx).fderiv]
    exact trace_rate_zero (hF x hx).some (hQ hx) (he x hx) (hJ x hx) (hU x hx) l
  have hz := killing_trace_rigidity hW (fun x hx ↦ (dB x hx).differentiableAt.differentiableWithinAt)
    (fun x _ a b ↦ K_selfAdjoint (C x) u a b) hk htr hp
  rw [(dB p hp).fderiv] at hz
  exact DFunLike.congr_fun (DFunLike.congr_fun hz v) w

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

theorem idempotent_slice (p w : (Space d)) : K (S.field p) (S.idempotent p) w=S.axisSlice p w := by
  change K (S.field p) ((S.a p)⁻¹ • S.axis p) w=K ((S.a p)⁻¹ • S.field p) (S.axis p) w
  rw [K_smul_left,K_smul_coeff]

theorem idempotent_square {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.field p) (S.idempotent p) (S.idempotent p)=S.idempotent p := by
  rw [S.idempotent_slice,idempotent,map_smul]
  change (S.a p)⁻¹ • K (S.cubic p) (S.axis p) (S.axis p)=(S.a p)⁻¹ • S.axis p
  rw [S.normalized_axis hp,one_smul]

theorem idempotent_frame {p : (Space d)} (hp : p ∈ S.domain) (hm : S.Maximizes p) :
    Nonempty (FixedAxis.SliceFrame (S.field p) (S.idempotent p)) := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp hm
  refine ⟨n,F.basis,F.value,fun i ↦ (S.idempotent_slice p _).trans (F.eigen i),?_⟩
  intro i
  by_cases hi : i=F.axial
  · subst i
    have h := (F.eigen F.axial).symm
    rw [F.axis_eq] at h
    change F.value F.axial • S.axis p=K (S.cubic p) (S.axis p) (S.axis p) at h
    rw [S.normalized_axis hp] at h
    have hz : (F.value F.axial-1) • S.axis p=0 := by rw [sub_smul,h,sub_self]
    have hn : S.axis p≠0 := norm_ne_zero_iff.mp (by rw [S.unit p hp]; norm_num)
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)).le
  · linarith [(F.bounds i hi).2]

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.FixedAxis
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def mixedWeight (a b c d x y z : ℝ) :=
  (4*d+20*a-8*b-8*c)*x+(4*d+20*b-8*c-8*a)*y+(4*d+20*c-8*a-8*b)*z

set_option maxHeartbeats 1600000 in
theorem polar_weight (A : RealTrilinear E) (B : E →ₗ[ℝ] E) (d : ℝ)
    (hs : ∀ l i j, A l i j=A l j i)
    (h : ∀ v, 2*d*A v v v+10*A (B v) v v-8*A v v (B v)=0)
    {x y z : E} {a b c : ℝ} (hx : B x=a • x) (hy : B y=b • y) (hz : B z=c • z) :
    mixedWeight a b c d (A x y z) (A y x z) (A z x y)=0 := by
  let f := fun v ↦ 2*d*A v v v+10*A (B v) v v-8*A v v (B v)
  have he : mixedWeight a b c d (A x y z) (A y x z) (A z x y)=
      f (x+y+z)-f (x+y)-f (x+z)-f (y+z)+f x+f y+f z := by
    simp only [f,mixedWeight,map_add,LinearMap.add_apply,add_apply,hx,hy,hz,
      map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul,hs]
    ring
  simpa only [f,h,sub_self,add_zero] using he

private theorem single_weight {a b c d x y z w : ℝ}
    (h : mixedWeight a b c d x y z=0) (hW : a*x+b*y+c*z+d*w=0)
    (hL : a+b+c+d=0) (hz : d=0 → w=0) :
    10*w=if d=0 then 0 else 3*(x+y+z+w) := by
  split_ifs with hd
  · rw [hz hd,mul_zero]
  · have eqn : d*(10*w-3*(x+y+z+w))=0 := by
      dsimp only [mixedWeight] at h
      linear_combination (-h+28*hW-8*(x+y+z)*hL)/4
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left hd)

theorem four_weights {a b c d x y z w : ℝ}
    (h₁ : mixedWeight a b c d x y z=0) (h₂ : mixedWeight b c d a y z w=0)
    (h₃ : mixedWeight c d a b z w x=0) (h₄ : mixedWeight d a b c w x y=0)
    (hW : a*x+b*y+c*z+d*w=0)
    (hx : a=0 → x=0) (hy : b=0 → y=0) (hz : c=0 → z=0) (hw : d=0 → w=0) :
    x+y+z+w=0 := by
  by_contra hs
  have hprod : (a+b+c+d)*(x+y+z+w)=0 := by
    dsimp only [mixedWeight] at h₁ h₂ h₃ h₄
    linear_combination 6*hW-(h₁+h₂+h₃+h₄)/12
  have hL := (mul_eq_zero.mp hprod).resolve_right hs
  have e₁ := single_weight h₁ hW hL hw
  have e₂ := single_weight h₂ (by linarith only [hW]) (by linarith only [hL]) hx
  have e₃ := single_weight h₃ (by linarith only [hW]) (by linarith only [hL]) hy
  have e₄ := single_weight h₄ (by linarith only [hW]) (by linarith only [hL]) hz
  apply hs
  split_ifs at e₁ e₂ e₃ e₄ <;> linarith only [e₁,e₂,e₃,e₄]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem factor_rows {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y o : (Space d)) :
    let B := K c u
    ⟪K (J y) y y,B y⟫_ℝ =0 ∧
    2*⟪K (J y) y y,B o⟫_ℝ +10*jetEntry J (B y) y y o-8*jetEntry J y y (B y) o=0 := by
  have hlast (l x z : (Space d)) : ⟪K (J l) x z,u⟫_ℝ =0 := by rw [inner_slot,hJ,inner_zero_left]
  have hK (x z : (Space d)) : K (0:(Cubic d)) x z=0 := rfl
  have hzero (x : (Space d)) : K c x 0=0 := map_zero _
  have hscalar := congrArg (fun z : (Space d) ↦ ⟪z,u⟫_ℝ) (hQ y)
  simp only [obstruction,inner_add_left,inner_sub_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,
    inner_zero_left,hlast,K_selfAdjoint c y _ u,K_symm c y u] at hscalar
  have hv := row31_zero hQ o y u
  simp only [row31,term,hu,hK,K_symm (J _) y u,hJ,hzero,K_symm c y u,K_selfAdjoint c u _ o,
    inner_zero_left,mul_zero,zero_add,add_zero,sub_zero] at hv
  dsimp only [jetEntry,cubicEntry]
  constructor
  · norm_num at hscalar
    linarith only [hscalar]
  · linarith only [hv]

theorem weighted_killing {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y : (Space d)) :
    directionProfile y (J (K c u y))=0 := by
  obtain ⟨h₁,h₂⟩ := factor_rows hQ hu hJ y y
  rw [jetEntry_swap₂ J y y (K c u y) y] at h₂
  dsimp only [jetEntry,cubicEntry] at h₂
  rw [directionProfile_apply]
  linarith only [h₁,h₂]

theorem weighted_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u o : (Space d)} {b : ℝ}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (ho : K c u o=b • o) (y : (Space d)) :
    let A := entryForm J o
    let B := K c u
    2*b*A y y y+10*A (B y) y y-8*A y y (B y)=0 := by
  have hh := (factor_rows hQ hu hJ y o).2
  rw [ho,real_inner_smul_right,inner_slot,jetEntry_swap₂ J (K c u y) y y o,
    jetEntry_swap₁ J (K c u y) y o y,jetEntry_swap₂ J y y (K c u y) o,jetEntry_swap₁ J y y o (K c u y)] at hh
  change 2*b*entry J o y y y+10*entry J o (K c u y) y y-8*entry J o y y (K c u y)=0
  dsimp only [entry,jetEntry,cubicEntry] at hh ⊢
  linarith only [hh]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem polarize_killing_jet {J : (Space d) →L[ℝ] (Cubic d)} (he : ∀ v, directionProfile v (J v)=0) (h l : (Space d)) :
    directionProfile h (J l)+3*⟪l,K (J h) h h⟫_ℝ =0 := by
  let v := fun t : ℝ ↦ h+t • l
  have hv : HasDerivAt v l 0 := by simpa only [v,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add h
  have h₀ : v 0=h := by simp [v]
  have hd := Horizontal.hasDerivAt_profile (J.hasFDerivAt.comp_hasDerivAt 0 hv) hv
  have hz : HasDerivAt (fun t ↦ directionProfile (v t) (J (v t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ he (v t))
  simpa only [Function.comp_apply,h₀] using hd.unique hz

theorem killing_cubic_rigidity {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hC : ContDiffOn ℝ 2 C W)
    (hQ : QuarticOn W C) (hK : ∀ x ∈ W, ∀ h, directionProfile h (fderiv ℝ C x h)=0) {p : (Space d)} (hp : p ∈ W) :
    fderiv ℝ C p=0 := by
  let J := fderiv ℝ C
  let H := fderiv ℝ J p
  have hc := hC.contDiffAt (hW.mem_nhds hp)
  have hj : DifferentiableAt ℝ J p := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd (l h : (Space d)) : directionProfile h (H l h)=0 := by
    let L := (directionProfile h).comp (ContinuousLinearMap.apply ℝ (Cubic d) h)
    have hf : HasFDerivAt (L ∘ J) (L.comp H) p := L.hasFDerivAt.comp p hj.hasFDerivAt
    have he : (L ∘ J) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
      (show ∀ᶠ x in 𝓝 p, x ∈ W from hW.mem_nhds hp).mono fun x hx ↦ hK x hx h
    have hz := hf.unique ((hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq he)
    exact DFunLike.congr_fun hz l
  have hus (h : (Space d)) : K (J p h) h h=0 := by
    let q := K (C p) h h
    let u := K (J p h) h h
    have hH : H h q=H q h := (hc.isSymmSndFDerivAt (by norm_num)) h q
    have h₂ : directionProfile h (H h q)=0 := hH ▸ hd q h
    have dH := polarize_killing_jet (hd h) h q
    have dJ := polarize_killing_jet (hK p hp) h u
    have he := congrArg (fun z : (Space d) ↦ ⟪z,h⟫_ℝ) (prolongation_of_quartic hW hC hQ hp h h)
    simp only [inner_add_left,inner_zero_left,contract_obstruction] at he
    rw [← directionProfile_apply,← directionProfile_apply] at he
    change 5*directionProfile h (H h q)-2*⟪q,K (H h h) h h⟫_ℝ +
      (5*directionProfile h (J p u)-2*⟪u,u⟫_ℝ)=0 at he
    change directionProfile h (J p u)+3*⟪u,u⟫_ℝ =0 at dJ
    have hz : ⟪u,u⟫_ℝ =0 := by linarith only [h₂,dH,dJ,he]
    exact inner_self_eq_zero.mp hz
  ext l : 1
  apply (amplitude_eq_zero_iff _).mp
  obtain ⟨h,_,he,_⟩ := exists_maximizing_direction (J p l)
  rw [he]
  have hh := polarize_killing_jet (hK p hp) h l
  change directionProfile h (J p l)+3*⟪l,K (J p h) h h⟫_ℝ =0 at hh
  simpa only [hus,inner_zero_right,mul_zero,add_zero] using hh

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

def symJet (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :=
  jetEntry J w x y z+jetEntry J x w y z+jetEntry J y w x z+jetEntry J z w x y

private theorem rotate (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) : symJet J w x y z=symJet J x y z w := by
  simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem add_first (J : (Space d) →L[ℝ] (Cubic d)) (a b x y z : (Space d)) :
    symJet J (a+b) x y z=symJet J a x y z+symJet J b x y z := by
  simp only [symJet,jetEntry,cubicEntry,map_add,K_add_coeff,K_add_left,inner_add_left]; ring

private theorem smul_first (J : (Space d) →L[ℝ] (Cubic d)) (r : ℝ) (a x y z : (Space d)) :
    symJet J (r • a) x y z=r*symJet J a x y z := by
  simp only [symJet,jetEntry,cubicEntry,map_smul,K_smul_coeff,K_smul_left,real_inner_smul_left]; ring

private theorem add_second (J : (Space d) →L[ℝ] (Cubic d)) (w a b y z : (Space d)) :
    symJet J w (a+b) y z=symJet J w a y z+symJet J w b y z := by
  rw [rotate,add_first,← rotate J w a y z,← rotate J w b y z]

private theorem add_third (J : (Space d) →L[ℝ] (Cubic d)) (w x a b z : (Space d)) :
    symJet J w x (a+b) z=symJet J w x a z+symJet J w x b z := by
  rw [rotate,add_second,← rotate J w x a z,← rotate J w x b z]

private theorem add_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y a b : (Space d)) :
    symJet J w x y (a+b)=symJet J w x y a+symJet J w x y b := by
  rw [rotate,add_third,← rotate J w x y a,← rotate J w x y b]

private theorem swap_middle (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w y x z := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem swap_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w x z y := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

theorem symJet_of_killing {J : (Space d) →L[ℝ] (Cubic d)} (h : ∀ v, directionProfile v (J v)=0) (w x y z : (Space d)) :
    symJet J w x y z=0 := by
  have diag (v : (Space d)) : symJet J w v v v=0 := by
    have hh := polarize_killing_jet h v w
    have hslot : ⟪w,K (J v) v v⟫_ℝ =jetEntry J v w v v := by
      exact (real_inner_comm _ _).trans ((jetEntry_swap₂ J v v v w).trans (jetEntry_swap₁ J v v w v))
    rw [directionProfile_apply,hslot] at hh
    dsimp only [symJet,jetEntry,cubicEntry] at hh ⊢
    linarith only [hh]
  have e := diag (x+y+z)
  have exy := diag (x+y)
  have exz := diag (x+z)
  have eyz := diag (y+z)
  simp only [add_second,add_third,add_last,swap_middle,swap_last] at e exy exz eyz ⊢
  linarith only [e,exy,exz,eyz,diag x,diag y,diag z]

theorem killing_of_symJet_basis {ι : Type*} (B : Module.Basis ι ℝ (Space d)) {J : (Space d) →L[ℝ] (Cubic d)}
    (h : ∀ i j k l, symJet J (B i) (B j) (B k) (B l)=0) (v : (Space d)) :
    directionProfile v (J v)=0 := by
  have extend (x y z : (Space d)) (hh : ∀ i, symJet J (B i) x y z=0) (w : (Space d)) : symJet J w x y z=0 := by
    let L : (Space d) →ₗ[ℝ] ℝ := ⟨⟨fun q ↦ symJet J q x y z,fun a b ↦ add_first _ _ _ _ _ _⟩,fun r a ↦ smul_first _ _ _ _ _ _⟩
    have hL : L=0 := B.ext hh
    exact DFunLike.congr_fun hL w
  have mixed (w x y z : (Space d)) : symJet J w x y z=0 := by
    apply extend
    intro i
    rw [rotate]
    apply extend
    intro j
    rw [rotate]
    apply extend
    intro k
    rw [rotate]
    exact extend _ _ _ (fun l ↦ h l i j k) _
  have hz := mixed v v v v
  rw [directionProfile_apply]
  dsimp only [symJet,jetEntry,cubicEntry] at hz
  linarith only [hz]

end EuclideanMidpointRigidity.Quartic

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem eigen_mixed {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u x y z w : (Space d)} {a b s t : ℝ}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) (hw : K c u w=t • w) :
    mixedWeight a b s t (jetEntry J x y z w) (jetEntry J y x z w) (jetEntry J z x y w)=0 := by
  have h := polar_weight (entryForm J w) (c.val u).toLinearMap t (entry_swap J w)
    (weighted_row hQ hu hJ hw) hx hy hz
  change mixedWeight a b s t (jetEntry J x w y z) (jetEntry J y w x z) (jetEntry J z w x y)=0 at h
  simpa only [jetEntry_swap₁,jetEntry_swap₂] using h

theorem killing_of_slice_kernel {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (hk : ∀ l, K c u l=0 → J l=0) (v : (Space d)) : directionProfile v (J v)=0 := by
  apply killing_of_symJet_basis F.basis.toBasis _ v
  intro i j k l
  let x := F.basis i
  let y := F.basis j
  let z := F.basis k
  let w := F.basis l
  let a := F.eigenvalue i
  let b := F.eigenvalue j
  let s := F.eigenvalue k
  let t := F.eigenvalue l
  have hx : K c u x=a • x := F.eigen i
  have hy : K c u y=b • y := F.eigen j
  have hz : K c u z=s • z := F.eigen k
  have hw : K c u w=t • w := F.eigen l
  have he := symJet_of_killing (J := J.comp (c.val u)) (weighted_killing hQ hu hJ) x y z w
  have eigen_zero {q : ℝ} {n : (Space d)} (hn : K c u n=q • n) (hq : q=0) (i j k : (Space d)) :
      jetEntry J n i j k=0 := by
    have h₀ := hk n (by simpa only [hq,zero_smul] using hn)
    simp [jetEntry,cubicEntry,h₀,K]
  change jetEntry J x y z w+jetEntry J y x z w+jetEntry J z x y w+jetEntry J w x y z=0
  apply four_weights (a := a) (b := b) (c := s) (d := t)
  · exact eigen_mixed hQ hu hJ hx hy hz hw
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hy hz hw hx
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hz hw hx hy
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hw hx hy hz
  · change jetEntry J (K c u x) y z w+jetEntry J (K c u y) x z w+
      jetEntry J (K c u z) x y w+jetEntry J (K c u w) x y z=0 at he
    rw [hx,hy,hz,hw] at he
    simpa only [jetEntry,cubicEntry,map_smul,K_smul_coeff,real_inner_smul_left] using he
  · exact fun h ↦ eigen_zero hx h _ _ _
  · exact fun h ↦ eigen_zero hy h _ _ _
  · exact fun h ↦ eigen_zero hz h _ _ _
  · exact fun h ↦ eigen_zero hw h _ _ _

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
variable {d : ℕ}

private theorem fixed_idempotent {S : LiftedSection d} (H : HorizontalPatch S) {p : Space d}
    (R : ShearInverse S.axis S.domain p) {r : ℝ} (hr : 0< r) (hB : ∀ z ∈ ball (0:(Space d)) r, (0,z) ∈ R.domain)
    {z : (Space d)} (hz : z ∈ ball (0:(Space d)) r) : S.idempotent (R.inverse (0,z))=S.idempotent p := by
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have hd (y : (Space d)) (hy : y ∈ ball (0:(Space d)) r) : HasFDerivAt (𝕜 := ℝ) (fun v ↦ S.a (R.inverse (0,v))) 0 y := by
    have h := ((ha.contDiffAt (S.isOpen.mem_nhds (R.maps (hB y hy)))).differentiableAt (by simp)).hasFDerivAt.comp y (R.spatial (0,y) (hB y hy))
    rw [S.stationary_value (R.maps (hB y hy)) H.maximizes,ContinuousLinearMap.zero_comp] at h
    exact h
  have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt) (fun {y} hy ↦ (hd y hy).fderiv) hz (mem_ball_self hr)
  rw [R.center 0 R.origin] at h
  simp only [LiftedSection.idempotent,h,H.fixed_limit_axis R hr hB hz]

theorem inactive_slope {S : LiftedSection d} (H : HorizontalPatch S) {p : (Space d)} (hp : p ∈ S.domain) (v : (Space d)) :
    fderiv ℝ S.field p (fderiv ℝ S.axis p v)=0 := by
  obtain ⟨R⟩ := exists_shear_inverse S.isOpen S.smoothAxis (fun q h ↦ H.square_zero h) hp
  let i := fun z : (Space d) ↦ ((0:ℝ),z)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hi.continuous.continuousAt (R.isOpen.mem_nhds R.origin) : i ⁻¹' R.domain ∈ 𝓝 0)
  let W := ball (0:(Space d)) r
  let f := fun z : (Space d) ↦ R.inverse (0,z)
  let F := S.field ∘ f
  let u := S.idempotent p
  have hmem (z : (Space d)) (hz : z ∈ W) : f z ∈ S.domain := R.maps (hB hz)
  have hid (z : (Space d)) (hz : z ∈ W) : S.idempotent (f z)=u := H.fixed_idempotent R hr (fun _ hy ↦ hB hy) hz
  have hF : ContDiffOn ℝ ∞ F W := S.smooth.comp (R.smooth.comp hi.contDiffOn hB) hmem
  have hQ : QuarticOn W F := fun z hz w ↦ (H.limit_equations R (hB hz) w).1
  have hdiff (z : (Space d)) (hz : z ∈ W) (w : (Space d)) :
      fderiv ℝ F z w= -fderiv ℝ S.field (f z) (fderiv ℝ S.axis (f z) w) := by
    have hh := ((S.smooth.contDiffAt (S.isOpen.mem_nhds (hmem z hz))).differentiableAt (by simp)).hasFDerivAt.comp z (R.spatial (0,z) (hB hz))
    rw [show fderiv ℝ F z=_ from hh.fderiv]
    change fderiv ℝ S.field (f z) ((0:ℝ) • w-fderiv ℝ S.axis (f z) w)=_
    rw [zero_smul,zero_sub,map_neg]
  have hframe (z : (Space d)) (hz : z ∈ W) : Nonempty (FixedAxis.SliceFrame (F z) u) := by
    rw [← hid z hz]
    exact S.idempotent_frame (hmem z hz) (H.maximizes _ (hmem z hz))
  have he (z : (Space d)) (hz : z ∈ W) : K (F z) u u=u := by
    rw [← hid z hz]; exact S.idempotent_square (hmem z hz)
  have hU (z : (Space d)) (hz : z ∈ W) : fderiv ℝ F z u=0 := by
    rw [hdiff z hz,← hid z hz,LiftedSection.idempotent,map_smul,S.straight_axis (hmem z hz) H.maximizes,smul_zero,map_zero,neg_zero]
  have hk (z : (Space d)) (hz : z ∈ W) (l : (Space d)) (hl : K (F z) u l=0) : fderiv ℝ F z l=0 := by
    rw [← hid z hz,LiftedSection.idempotent,K_smul_left] at hl
    have ha : 0< S.a (f z) := S.positive (f z) (hmem z hz)
    have hl' : K (S.field (f z)) (S.axis (f z)) l=(0:ℝ) • l := by
      rw [zero_smul]; exact (smul_eq_zero.mp hl).resolve_left (inv_ne_zero ha.ne')
    rw [hdiff z hz,H.annihilates_eigen (hmem z hz) hl' (by apply mul_ne_zero <;> nlinarith),map_zero,neg_zero]
  have hK (z : (Space d)) (hz : z ∈ W) : ∀ w, directionProfile w (fderiv ℝ F z w)=0 :=
    FixedAxis.killing_of_slice_kernel (hframe z hz).some (hQ hz) (hU z hz)
      (FixedAxis.constant_slice isOpen_ball hF hQ he hU hframe hz) (hk z hz)
  have h₀ : (0:(Space d)) ∈ W := mem_ball_self hr
  have hJ := killing_cubic_rigidity isOpen_ball (hF.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) hQ hK h₀
  have h := hdiff 0 h₀ v
  rw [hJ,zero_apply,show f 0=p from R.center 0 R.origin] at h
  exact neg_eq_zero.mp h.symm

end EuclideanMidpointRigidity.HorizontalPatch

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

private theorem axialRows_iff {d : ℕ}
    (X : List (Space d) → ConnectionTensor d) (h : Space d) :
    (
      let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
      let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
      let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
      let sum (r:List (ℚ × Space d)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
      ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
        (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
        (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
        (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
        (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0) ↔ sixthValue (fun s v w ↦ X s v w) h = 0 := Iff.rfl

private theorem axialRows_from_parts {d : ℕ} (h : Space d)
    (X : List (Space d) → ConnectionTensor d) (K : ConnectionTensor d)
    (J : Space d → ConnectionTensor d)
    (H : Space d → Space d → ConnectionTensor d)
    (T : Space d → Space d → Space d → ConnectionTensor d)
    (k l m n : Space d) (L : Space d →L[ℝ] Space d) (U V t v w : Space d)
    (sum : List (ℚ × Space d) → Space d)
    (hK : K = X []) (hJ : J = fun z ↦ X [z])
    (hH : H = fun z y ↦ X [z,y]) (hT : T = fun z y x ↦ X [z,y,x])
    (hk : k = K h h) (hl : l = K h k) (hm : m = K h l)
    (hn : n = K k k) (hL : L = K h)
    (hU : U = J h k h) (hV : V = J k h h) (ht : t = J h h h)
    (hv : v = H h h h h) (hw : w = T h h h h h)
    (hSum : sum = fun r ↦ (r.map fun i ↦ (i.1 : ℝ) • i.2).sum)
    (hz : sixthValue (fun ds u v ↦ X ds u v) h = 0) :
      ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
        (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
        (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
        (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
        (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0 := by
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
  exact (axialRows_iff X h).mpr hz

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
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic K amplitude directionProfile_apply sectionValue liftStep LiftedSection HorizontalPatch MidpointJetEquations)
private theorem linear_readout_calculus {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (read : F → G) (hadd : ∀ x y, read (x+y) = read x + read y)
    (hsmul : ∀ (a : ℝ) x, read (a • x) = a • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) {Ω : Set V} {C : V → F} (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ read (C q)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : V, read (fderiv ℝ C y v) = fderiv ℝ (fun q ↦ read (C q)) y v := by
  let A : F →ₗ[ℝ] G := { toFun := read, map_add' := hadd, map_smul' := hsmul }
  let L := A.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)
  refine ⟨L.contDiff.comp_contDiffOn smooth, ?_⟩
  intro y near v
  have hy := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (L.hasFDerivAt.comp y hy).fderiv.symm v

theorem cubic_readout {n d : ℕ} {Ω : Set (Space n)} {C : Space n → Cubic d}
    (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : Space n,
      ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) =
        fderiv ℝ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) y v :=
  @linear_readout_calculus (Space n) (Cubic d) (ConnectionTensor d) _ _
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) Ω C smooth




theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) → MidpointInvariant Ω B → _
  intro d Ω B regular midpoint V e a openV nonemptyV subV smoothE positive height axis low
  obtain ⟨openΩ,smooth,symmetric⟩ := regular
  obtain ⟨C,smoothC,agree⟩ := MidpointCatalogBridge.smooth_lift
    (EuclideanMidpointRigidity.cubicSubspace d) smooth
    (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (symmetric q hq))
  have canonical := MidpointCatalogBridge.canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have coeff (q : Space d) (hq : q ∈ Ω) (v : Space d) :
      (fderiv ℝ C q v : Cubic d).val = fderiv ℝ B q v := by
    have same : (fun x ↦ ((C x : Cubic d) : ConnectionTensor d)) =ᶠ[𝓝 q] B :=
      (show ∀ᶠ x in 𝓝 q, x ∈ Ω from openΩ.mem_nhds hq).mono fun x hx ↦ agree x hx
    exact ((cubic_readout smoothC).2 q (openΩ.mem_nhds hq) v).trans
      (DFunLike.congr_fun (same.fderiv_eq (𝕜 := ℝ)) v)
  have jets := EuclideanMidpointRigidity.MidpointJetEquations.of_midpoint openΩ smoothC canonical
  have ampC (q : Space d) (hq : q ∈ V) : amplitude (C q) = a := by
    simpa only [amplitude, directionProfile_apply, K, agree q (subV hq)] using height q hq
  have crit (q : Space d) (hq : q ∈ V) : K (C q) (e q) (e q) = a • e q := by
    simpa only [K, agree q (subV hq)] using (axis q hq).2.1
  have val (q : Space d) (hq : q ∈ V) : sectionValue C e q = a := by
    simp only [sectionValue, crit q hq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (axis q hq).1, one_pow, mul_one]
  have zero_iff (q : Space d) (hq : q ∈ V) (v : Space d) :
      fderiv ℝ C q v = 0 ↔ fderiv ℝ B q v = 0 := by
    constructor
    · intro h
      exact (coeff q (subV hq) v).symm.trans (congrArg (fun c : Cubic d ↦ c.val) h)
    · intro h
      exact Subtype.ext ((coeff q (subV hq) v).trans h)
  let S : LiftedSection d := {
    domain := V, field := C, axis := e, isOpen := openV, smooth := smoothC.mono subV,
    smoothAxis := smoothE, equations := jets.mono subV, unit := fun q hq ↦ (axis q hq).1,
    critical := fun q hq ↦ (val q hq).symm ▸ crit q hq,
    positive := fun q hq ↦ (val q hq).symm ▸ positive,
    lift := by
      intro q hq
      simpa only [liftStep, val q hq, K, coeff q (subV hq)] using (axis q hq).2.2.1,
    fixedHeight := ⟨a,ampC⟩ }
  have patch : HorizontalPatch S := {
    maximizes := by
      intro q hq z hz
      change inner ℝ (K (C q) z z) z ≤ sectionValue C e q
      simpa only [K, agree q (subV hq), val q hq] using (axis q hq).2.2.2.1 z hz,
    charts := fun q hq ↦ EuclideanMidpointRigidity.oriented_endpoint_chart
      openΩ smoothC canonical (subV hq),
    horizontal := by
      intro q hq l
      have ten (z : OMA.S_arxiv_2609_07551.Space d) : (10 : ℝ) • z = (10 : ℕ) • z := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 10 z)
      have twoSmul (z : OMA.S_arxiv_2609_07551.Space d) : (2 : ℝ) • z = (2 : ℕ) • z := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 2 z)
      change fderiv ℝ e q (EuclideanMidpointRigidity.Horizontal.transport (C q) (e q) (sectionValue C e q) l) = 0
      simpa only [EuclideanMidpointRigidity.Horizontal.transport, EuclideanMidpointRigidity.Horizontal.tenShift,
        EuclideanMidpointRigidity.Horizontal.doubleShift, val q hq, K, agree q (subV hq), ten, twoSmul]
        using (axis q hq).2.2.2.2 l,
    rawAxial := fun q hq ↦ (zero_iff q hq (e q)).2 (low q hq) }
  let L := MidpointCatalogJets.tensorMap d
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
          ((EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L (fun _ _ _ ↦ rfl)
            C p h (smoothC.contDiffAt (openΩ.mem_nhds hp))).symm.trans (jets.sixth hp h))
      intro X K J H T k l m n Lraw U V t v w sum
      have hx : X = MidpointCatalogJets.symmetricJet B p := rfl
      have hz : MidpointCatalogJets.sixthValue (fun ds u v ↦ X ds u v) h = 0 :=
        (congrArg (fun Y : List (OMA.S_arxiv_2609_07551.Space d) →
              OMA.S_arxiv_2609_07551.ConnectionTensor d ↦
            MidpointCatalogJets.sixthValue (fun ds u v ↦ Y ds u v) h = 0) hx).mpr catalogSixth
      exact MidpointCatalogJets.axialRows_from_parts h X K J H T k l m n Lraw U V t v w sum
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
  · intro v q hq
    exact (zero_iff q hq _).1 (patch.inactive_slope hq v)

end
