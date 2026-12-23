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
  firstJet : ∀ v q, q ∈ S.domain → fderiv ℝ S.field q (fderiv ℝ S.axis q v) = 0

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

def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem value_scale (s : ℚ) (p : TimePolynomial) (f : Tree → V) (t : ℝ) :
    value (scale s p) f t = (s:ℝ) • value p f t := by
  induction p with
  | nil => simp [scale,value]
  | cons m ms ih =>
    change ({m with coeff := s*m.coeff}:Term).value f t + value (scale s ms) f t =
      (s:ℝ) • (m.value f t + value ms f t)
    simp [Term.value, ih, smul_add, smul_smul, mul_assoc]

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

namespace EuclideanMidpointRigidity.Jet

def positiveOrders (m : ℕ) := (List.range m).map (·+1)

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def amplitudeSum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (m : ℕ) (ε : ℝ) (X : ℕ → V) : V :=
  ((positiveOrders m).map (fun i ↦ ε^i • X i)).sum

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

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

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}

def velocityCoefficient (paths : List TimePolynomial) (f : Tree → (Space d)) (t : ℝ) (j : ℕ) : (Space d) :=
  value (differentiate (paths[j]?.getD [])) f t

def velocity (σ : ℚ) (f : Tree → (Space d)) (ε t : ℝ) : (Space d) :=
  amplitudeSum 6 ε (velocityCoefficient (signedPaths σ) f t)

end EuclideanMidpointRigidity.Jet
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

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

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

theorem append (f : E → F) (xs ys : List E) : directions f (xs++ys)=directions (directions f ys) xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.cons_append,directions,ih]

theorem congr_germ {p : E} {f g : E → F} (h : f =ᶠ[𝓝 p] g) (xs : List E) :
    directions f xs =ᶠ[𝓝 p] directions g xs := by
  induction xs with
  | nil => exact h
  | cons w ws ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ he ↦ DFunLike.congr_fun he w

theorem smooth {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (xs : List E) :
    ContDiffOn ℝ ∞ (directions f xs) W := by
  induction xs with
  | nil => exact hf
  | cons w ws ih => exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem linear_map {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (L : F →L[ℝ] G) (xs : List E) : EqOn (directions (L ∘ f) xs) (L ∘ directions f xs) W := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    have hd := L.hasFDerivAt.comp p (((smooth hW hf ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn).trans hd.fderiv) w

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

theorem perm {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {xs ys : List E} (h : xs.Perm ys) : EqOn (directions f xs) (directions f ys) W := by
  induction h with
  | nil => exact fun _ _ ↦ rfl
  | cons w h ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn) w
  | swap a b xs =>
    intro p hp
    let g := directions f xs
    let H := fderiv ℝ (fderiv ℝ g) p
    have hg : ContDiffAt ℝ ∞ g p := (smooth hW hf xs).contDiffAt (hW.mem_nhds hp)
    have he (v w : E) : directional (directional g v) w p=H w v := by
      let L := ContinuousLinearMap.apply ℝ F v
      have hF := L.hasFDerivAt.comp p ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun hF.fderiv w
    change directional (directional g a) b p=directional (directional g b) a p
    rw [he,he]; exact (hg.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) b a
  | trans h₁ h₂ ih₁ ih₂ => exact fun x hx ↦ (ih₁ hx).trans (ih₂ hx)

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
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.directions
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem directional_apply {A : E → F →L[ℝ] G} {v : E → F} {p : E}
    (hA : DifferentiableAt ℝ A p) (hv : DifferentiableAt ℝ v p) (w : E) :
    directional (fun x ↦ A x (v x)) w p=directional A w p (v p)+A p (directional v w p) := by
  simp only [directional,fderiv_clm_apply hA hv,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

theorem leading_apply {W : Set E} (hW : IsOpen W) {p : E} (hp : p ∈ W)
    (xs : List E) {A : E → F →L[ℝ] G} {v : E → F} (hA : ContDiffOn ℝ ∞ A W) (hv : ContDiffOn ℝ ∞ v W)
    (hzero : ∀ ys : List E, ys.length< xs.length → directions A ys p=0) :
    directions (fun x ↦ A x (v x)) xs p=directions A xs p (v p) := by
  induction xs using List.reverseRecOn generalizing A v with
  | nil => rfl
  | append_singleton xs w ih =>
    let A' := directional A w
    let v' := directional v w
    have hsA : ContDiffOn ℝ ∞ A' W := smooth hW hA [w]
    have hsv : ContDiffOn ℝ ∞ v' W := smooth hW hv [w]
    have he : directional (fun x ↦ A x (v x)) w =ᶠ[𝓝 p] (fun x ↦ A' x (v x)+A x (v' x)) :=
      (show ∀ᶠ x in 𝓝 p, x ∈ W from hW.mem_nhds hp).mono fun x hx ↦
        directional_apply ((hA.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
          ((hv.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) w
    have hA' (ys : List E) (hy : ys.length< xs.length) : directions A' ys p=0 := by
      change directions (directions A [w]) ys p=0
      rw [← append]
      exact hzero _ (by simpa using hy)
    have hlow (ys : List E) (hy : ys.length≤ xs.length) : directions A ys p=0 :=
      hzero ys (by simpa using Nat.lt_succ_of_le hy)
    rw [append,append]
    change directions (directional (fun x ↦ A x (v x)) w) xs p=directions A' xs p (v p)
    rw [(congr_germ he xs).eq_of_nhds,add hW (hsA.clm_apply hv) (hA.clm_apply hsv) xs hp]
    dsimp only
    rw [ih hsA hv hA',ih hA hsv (fun ys hy ↦ hlow ys hy.le),hlow xs le_rfl,zero_apply,add_zero]

end EuclideanMidpointRigidity.directions

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

def chordDensity (h t : ℝ) := Real.exp (-h)+t*(Real.exp h-Real.exp (-h))
def chordParameter (h t : ℝ) := Real.log (chordDensity h t)
def chordSpeed (h t : ℝ) := (Real.exp h-Real.exp (-h))/chordDensity h t

theorem chordDensity_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.exp (-h)≤ chordDensity h t ∧ chordDensity h t≤ Real.exp h := by
  have he : Real.exp (-h)≤ Real.exp h := Real.exp_le_exp.mpr (by linarith)
  dsimp only [chordDensity]
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr he)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr he)]

theorem chordParameter_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    -h≤ chordParameter h t ∧ chordParameter h t≤ h := by
  obtain ⟨hl,hu⟩ := chordDensity_bounds hh ht
  have hp := (Real.exp_pos (-h)).trans_le hl
  exact ⟨by simpa only [Real.log_exp,chordParameter] using Real.log_le_log (Real.exp_pos _) hl,
    by simpa only [Real.log_exp,chordParameter] using Real.log_le_log hp hu⟩

@[simp] theorem chordParameter_zero (h : ℝ) : chordParameter h 0= -h := by simp [chordParameter,chordDensity]
@[simp] theorem chordParameter_one (h : ℝ) : chordParameter h 1=h := by simp [chordParameter,chordDensity]
theorem chordParameter_half (h : ℝ) : chordParameter h (1/2)=Real.log (Real.cosh h) := by
  unfold chordParameter chordDensity; rw [Real.cosh_eq]; congr 1; ring

theorem hasDerivAt_chordDensity (h t : ℝ) : HasDerivAt (chordDensity h) (Real.exp h-Real.exp (-h)) t := by
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-h)+t*(Real.exp h-Real.exp (-h))) _ t
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (Real.exp h-Real.exp (-h))).const_add (Real.exp (-h))

theorem hasDerivAt_chordParameter {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chordParameter h) (chordSpeed h t) t := by
  have hp := (Real.exp_pos (-h)).trans_le (chordDensity_bounds hh ht).1
  exact (hasDerivAt_chordDensity h t).log hp.ne'

theorem hasDerivAt_chordSpeed {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chordSpeed h) (-(chordSpeed h t)^2) t := by
  have hp := (Real.exp_pos (-h)).trans_le (chordDensity_bounds hh ht).1
  have hd := (hasDerivAt_const t (Real.exp h-Real.exp (-h))).fun_div (hasDerivAt_chordDensity h t) hp.ne'
  change HasDerivAt (fun s ↦ (Real.exp h-Real.exp (-h))/chordDensity h s) _ t
  convert hd using 1 <;> first | rfl | (simp only [chordSpeed,zero_mul,zero_sub,div_pow]; ring)

theorem chordSpeed_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    0≤ chordSpeed h t ∧ chordSpeed h t≤ Real.exp (2*h)-1 := by
  obtain ⟨hl,_⟩ := chordDensity_bounds hh ht
  have he := Real.exp_le_exp.mpr (show -h≤ h by linarith)
  have hp := (Real.exp_pos (-h)).trans_le hl
  refine ⟨div_nonneg (sub_nonneg.mpr he) hp.le,?_⟩
  change _/chordDensity h t≤_
  calc
    _ ≤ (Real.exp h-Real.exp (-h))/Real.exp (-h) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr he) (Real.exp_pos _) hl
    _ = Real.exp (2*h)-1 := by
      rw [show 2*h=h-(-h) by ring,Real.exp_sub]
      field_simp

end EuclideanMidpointRigidity.Endpoint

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
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def firstProduct (C : (Space d) → (Cubic d)) (x l u v : (Space d)) : (Space d) := K (fderiv ℝ C x l) u v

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
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

structure AxialChord (Ω : Set (Space d)) (C : (Space d) → Cubic d) (σ : ℝ) (p u : (Space d)) (h : ℝ) (B : ((Space d) →L[ℝ] (Space d))) : Prop where
  positive : 0< h
  inside : ∀ s ∈ Icc (-h) h, p+s • u ∈ Ω
  direction : B u=u
  slice : ∀ s ∈ Icc (-h) h, ∀ v, σ • K (C (p+s • u)) u v=B v
  stationary : ∀ s ∈ Icc (-h) h, ∀ l, K (fderiv ℝ C (p+s • u) l) u u=0

def axialPosition (p u : (Space d)) (h t : ℝ) := p+chordParameter h t • u
def axialVelocity (u : (Space d)) (h t : ℝ) := chordSpeed h t • u

namespace AxialChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ : ℝ} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} (J : AxialChord Ω C σ p u h B)
include J

theorem geodesic : IsGeodesicSegment C σ (axialPosition p u h) (axialVelocity u h) := by
  constructor
  · intro t ht
    exact ((hasDerivAt_chordParameter J.positive.le ht).smul_const u).const_add p
  · intro t ht
    have he := (J.slice _ (chordParameter_bounds J.positive.le ht) u).trans J.direction
    have hd := (hasDerivAt_chordSpeed J.positive.le ht).smul_const u
    change HasDerivAt (fun s ↦ chordSpeed h s • u) (-σ • K (C (p+chordParameter h t • u)) (chordSpeed h t • u) (chordSpeed h t • u)) t
    apply hd.congr_deriv
    symm
    simp only [K_smul_left,K_smul_right,smul_smul]
    change _=(-(chordSpeed h t)^2) • u
    conv_rhs => rw [← he]
    module

theorem short {r : ℝ} (hx : h*‖u‖< r) (hv : (Real.exp (2*h)-1)*‖u‖< r) :
    IsShortGeodesic C σ p r (p+(-h) • u) (p+h • u) (axialPosition p u h) (axialVelocity u h) := by
  refine ⟨J.geodesic,by simp [axialPosition],by simp [axialPosition],?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := chordParameter_bounds J.positive.le ht
  obtain ⟨h₃,h₄⟩ := chordSpeed_bounds J.positive.le ht
  constructor
  · simpa only [axialPosition,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] using
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h₁,h₂⟩) (norm_nonneg u)).trans_lt hx
  · simpa only [axialVelocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₃] using
      (mul_le_mul_of_nonneg_right h₄ (norm_nonneg u)).trans_lt hv

end AxialChord

namespace LiftedSection
variable (S : LiftedSection d)

theorem small_axial_chords {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    ∃ R>0, ∀ h ∈ Ioo (0:ℝ) R, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      AxialChord S.domain S.field σ p ((σ*(S.a p)⁻¹) • S.axis p) h (S.axisSlice p) := by
  obtain ⟨U,δ,_,hpU,hδ,hr⟩ := S.local_straight_rulings hp hm
  have ha : 0< S.a p := S.positive p hp
  refine ⟨δ*S.a p,mul_pos hδ ha,?_⟩
  intro h hh σ hσ
  let c := σ*(S.a p)⁻¹
  have hc : |c|=(S.a p)⁻¹ := by
    rcases hσ with h₁|h₁ <;> rw [show c=σ*(S.a p)⁻¹ from rfl,h₁] <;> simp [abs_of_pos ha]
  have hline (s : ℝ) (hs : s ∈ Icc (-h) h) :=
    hr p hpU (s*c) (show s*c ∈ ball (0:ℝ) δ by
      rw [mem_ball,Real.dist_0_eq_abs,abs_mul,hc,← div_eq_mul_inv]
      exact (div_lt_iff₀ ha).mpr ((abs_le.mpr hs).trans_lt hh.2))
  let y := fun s : ℝ ↦ p+s • (c • S.axis p)
  have hyd (s : ℝ) : displacementLine p (S.axis p) (s*c)=y s := by simp only [displacementLine,y,smul_smul]
  have hrule (s : ℝ) (hs : s ∈ Icc (-h) h) : y s ∈ S.domain ∧ S.axis (y s)=S.axis p ∧
      S.axisSlice (y s)=S.axisSlice p ∧ S.a (y s)=S.a p := by simpa only [hyd] using hline s hs
  refine ⟨hh.1,fun s hs ↦ (hrule s hs).1,?_,?_,?_⟩
  · rw [map_smul]
    exact congrArg (fun z : (Space d) ↦ (σ*(S.a p)⁻¹) • z) (by simpa only [one_smul] using S.normalized_axis hp :
      K (S.cubic p) (S.axis p) (S.axis p)=S.axis p)
  · intro s hs v
    obtain ⟨_,he,hB,ha'⟩ := hrule s hs
    have hsquare : σ*c=(S.a p)⁻¹ := by rcases hσ with h₁|h₁ <;> simp [c,h₁]
    change σ • K (S.field (y s)) (c • S.axis p) v=S.axisSlice p v
    rw [K_smul_left,smul_smul,hsquare,← hB]
    change _=K (S.cubic (y s)) (S.axis (y s)) v
    rw [cubic,K_smul_coeff,he,ha']
  · intro s hs l
    obtain ⟨hy,he,_,_⟩ := hrule s hs
    change K (fderiv ℝ S.field (y s) l) (c • S.axis p) (c • S.axis p)=0
    rw [K_smul_left,K_smul_right,← he,(S.weighted_ruling hy hm).1 l,smul_zero,smul_zero]

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathForceDerivative (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) : (C(I,E)) →L[ℝ] (C(I,F)) :=
  pathApply ((⟨fderiv ℝ (f : E → F),hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F)).comp y)

theorem hasFDerivAt_pathForce (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) :
    HasFDerivAt f.comp (pathForceDerivative f hf y) y := postcomp_hasFDerivAt (hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) y

theorem dirichletInput_derivative (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) :
    fderiv ℝ (dirichletInput G f) y = ContinuousLinearMap.id ℝ (C(I,E))-G.comp (pathForceDerivative f hf y) := by
  exact ((hasFDerivAt_id y).fun_sub (G.hasFDerivAt.comp y (hasFDerivAt_pathForce f hf y))).fderiv

theorem linearized_green_unique (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) {y : (C(I,E))}
    (hreg : (fderiv ℝ (dirichletInput G f) y).IsInvertible) {a u v : (C(I,E))}
    (hu : u=a+G (pathForceDerivative f hf y u)) (hv : v=a+G (pathForceDerivative f hf y v)) : u=v := by
  obtain ⟨e,he⟩ := hreg
  apply e.injective
  change (e : (C(I,E)) →L[ℝ] (C(I,E))) u=(e : (C(I,E)) →L[ℝ] (C(I,E))) v
  rw [he,dirichletInput_derivative G f hf,sub_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact (sub_eq_iff_eq_add.mpr hu).trans (sub_eq_iff_eq_add.mpr hv).symm

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def variation (q u : ((Space d) × (Space d))) : (PhaseCurve d) := fderiv ℝ F.phase q u
def linearForce (q : ((Space d) × (Space d))) : (PhaseCurve d) →L[ℝ] (AccelerationCurve d) := pathForceDerivative F.force F.smoothForce (F.phase q)

theorem smooth_variation {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) : ContDiffAt ℝ ∞ (fun x ↦ F.variation x u) q :=
  ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem variation_equation {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) :
    F.variation q u=affinePhaseMap u+greenOperator (F.linearForce q (F.variation q u)) := by
  have dy := ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have df := (hasFDerivAt_pathForce F.force F.smoothForce (F.phase q)).comp q dy
  have rhs := (affinePhaseMap (d := d)).hasFDerivAt (x := q) |>.fun_add (greenOperator.hasFDerivAt.comp q df)
  have hn : ∀ᶠ a in 𝓝 q, a ∈ F.domain := F.isOpen.mem_nhds hq
  have h := dy.unique (rhs.congr_of_eventuallyEq (hn.mono fun a ha ↦ F.equation a ha))
  exact congrArg (fun L : ((Space d) × (Space d)) →L[ℝ] (PhaseCurve d) ↦ L u) h

theorem variation_unique {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) {z : (PhaseCurve d)}
    (hz : z=affinePhaseMap u+greenOperator (F.linearForce q z)) : z=F.variation q u :=
  linearized_green_unique greenOperator F.force F.smoothForce (F.regular q hq) hz (F.variation_equation hq u)

end EuclideanMidpointRigidity.SmoothEndpointFamily

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def midpointEvaluation : (PhaseCurve d) →L[ℝ] (Space d) := (ContinuousLinearMap.fst ℝ (Space d) (Space d)).comp (ContinuousMap.evalCLM ℝ middleParameter)

namespace OrientedEndpointChart
variable {C : Space d → Cubic d} {p : Space d} (D : OrientedEndpointChart C p)

theorem variation_law {q : ((Space d) × (Space d))} (hq : q ∈ D.domain) (u : ((Space d) × (Space d))) :
    midpointEvaluation (D.plus.variation q u)+midpointEvaluation (D.minus.variation q.swap u.swap)=u.1+u.2 := by
  let S : ((Space d) × (Space d)) →L[ℝ] ((Space d) × (Space d)) := (ContinuousLinearMap.snd ℝ (Space d) (Space d)).prod (ContinuousLinearMap.fst ℝ (Space d) (Space d))
  let L : ((Space d) × (Space d)) →L[ℝ] (Space d) := ContinuousLinearMap.fst ℝ (Space d) (Space d)+ContinuousLinearMap.snd ℝ (Space d) (Space d)
  have df := ((D.plus.smooth.contDiffAt (D.plus.isOpen.mem_nhds (D.plusDomain _ hq))).differentiableAt (by simp)).hasFDerivAt
  have dg := ((D.minus.smooth.contDiffAt (D.minus.isOpen.mem_nhds (D.minusDomain _ hq))).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (midpointEvaluation (d := d)).hasFDerivAt.comp q df
  have h₂ := (midpointEvaluation (d := d)).hasFDerivAt.comp q ((dg.comp q S.hasFDerivAt))
  have he : ∀ᶠ a in 𝓝 q, L a=midpointEvaluation (D.plus.phase a)+midpointEvaluation (D.minus.phase (S a)) :=
    (show ∀ᶠ a in 𝓝 q, a ∈ D.domain from D.isOpen.mem_nhds hq).mono fun a ha ↦ (D.law a ha).symm
  have h := (h₁.fun_add h₂).congr_of_eventuallyEq he
  exact congrArg (fun A : ((Space d) × (Space d)) →L[ℝ] (Space d) ↦ A u) (h.unique L.hasFDerivAt)

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def firstForceJet (C : (Space d) → Cubic d) (σ : ℝ) (z u : ((Space d) × (Space d))) : (Space d) :=
  -σ • (firstProduct C z.1 u.1 z.2 z.2+(2:ℝ) • K (C z.1) z.2 u.2)

theorem contDiffAt_geodesicForce {C : (Space d) → Cubic d} {z : ((Space d) × (Space d))} (hC : ContDiffAt ℝ ∞ C z.1) (σ : ℝ) :
    ContDiffAt ℝ ∞ (geodesicForce C σ) z := by
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := Cubic d) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have h : ContDiffAt ℝ ∞ (fun q : ((Space d) × (Space d)) ↦ inc (C q.1)) z := (hi.contDiffAt.comp z.1 hC).comp z contDiffAt_fst
  exact ((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).const_smul (-σ)

theorem fderiv_geodesicForce_apply {C : (Space d) → Cubic d} (σ : ℝ) (z u : ((Space d) × (Space d))) (hC : ContDiffAt ℝ ∞ C z.1) :
    fderiv ℝ (geodesicForce C σ) z u=firstForceJet C σ z u := by
  let x := fun t : ℝ ↦ z.1+t • u.1
  let v := fun t : ℝ ↦ z.2+t • u.2
  let line := fun t ↦ (x t,v t)
  have hx : HasDerivAt x u.1 0 := by simpa [x] using ((hasDerivAt_id (0:ℝ)).smul_const u.1).const_add z.1
  have hv : HasDerivAt v u.2 0 := by simpa [v] using ((hasDerivAt_id (0:ℝ)).smul_const u.2).const_add z.2
  have hl : HasDerivAt line u 0 := hx.prodMk hv
  have h₀ : line 0=z := by simp [line,x,v]
  have hx₀ : x 0=z.1 := by simp [x]
  have hv₀ : v 0=z.2 := by simp [v]
  have dc := (hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx₀.symm
  have df := ((contDiffAt_geodesicForce hC σ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h₀.symm
  have h := df.unique ((hasDerivAt_K dc hv hv).fun_const_smul (-σ))
  simp only [Function.comp_apply,hx₀,hv₀,K_symm (C z.1) u.2 z.2] at h
  rw [h]
  unfold firstForceJet firstProduct
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem green_phase_eq {y : (PhaseCurve d)} {a : (AccelerationCurve d)} {L R : (Space d)} (hy : y=affinePhase L R+greenOperator a) (t : UnitInterval) :
    (bvpPosition L R a t,bvpVelocity L R a t)=y t := by
  simpa only [bvpPosition,bvpVelocity,ContinuousMap.add_apply,affinePhase,ContinuousMap.coe_mk,
    Prod.mk_add_mk,greenOperator_apply] using (congrArg (fun z : (PhaseCurve d) ↦ z t) hy).symm

theorem green_phase_of_derivatives {y : (PhaseCurve d)} {a : (AccelerationCurve d)} {L R : (Space d)} {x v : ℝ → (Space d)}
    (hphase : ∀ t : UnitInterval, y t=(x t,v t))
    (hx : ∀ t ∈ UnitInterval, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ UnitInterval, HasDerivAt v (pathExtend a t) t) (h₀ : x 0=L) (h₁ : x 1=R) :
    y=affinePhase L R+greenOperator a := by
  let X := fun t ↦ x t-bvpPosition L R a t
  let V := fun t ↦ v t-bvpVelocity L R a t
  have dX (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt X (V t) t :=
    (hx t ht).fun_sub (hasDerivAt_bvpPosition L R a t)
  have dV (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt V 0 t := by
    simpa only [V,sub_self] using (hv t ht).fun_sub (hasDerivAt_bvpVelocity L R a t)
  have hX₀ : X 0=0 := by simp [X,h₀]
  have hX₁ : X 1=0 := by simp [X,h₁]
  ext t : 1
  rw [hphase]
  apply Prod.ext
  · change x t=bvpPosition L R a t
    exact sub_eq_zero.mp (dirichlet_unique X V dX dV hX₀ hX₁ t t.property)
  · change v t=bvpVelocity L R a t
    have hb := dirichlet_velocity_bound X V (fun _ ↦ 0) 0 dX dV (by simp) hX₀ hX₁ t t.property
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure ChordProfile (κ : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  first : ∀ s, HasDerivAt value (slope s) s
  second : ∀ s, HasDerivAt slope (κ*slope s) s

theorem ChordProfile.time_derivatives {κ h : ℝ} (J : ChordProfile κ) (hh : 0≤ h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s ↦ J.value (chordParameter h s)) (chordSpeed h t*J.slope (chordParameter h t)) t ∧
    HasDerivAt (fun s ↦ chordSpeed h s*J.slope (chordParameter h s))
      ((κ-1)*(chordSpeed h t)^2*J.slope (chordParameter h t)) t := by
  have hd := hasDerivAt_chordParameter hh ht
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def,mul_comm] using (J.first _).comp t hd
  · have h₂ := (hasDerivAt_chordSpeed hh ht).fun_mul ((J.second _).comp t hd)
    simp only [Function.comp_apply] at h₂
    convert h₂ using 1 <;> first | rfl | ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def chordEnds (p u : (Space d)) (h : ℝ) : ((Space d) × (Space d)) := (p+(-h) • u,p+h • u)

structure RealizedChord (Ω : Set (Space d)) (C : (Space d) → Cubic d) (σ : ℝ) (p u : (Space d)) (h : ℝ) (B : ((Space d) →L[ℝ] (Space d))) {r : ℝ}
    (F : SmoothEndpointFamily C σ p r) : Prop extends AxialChord Ω C σ p u h B where
  mem : chordEnds p u h ∈ F.domain
  path_eq : ∀ t : UnitInterval, F.phase (chordEnds p u h) t=(axialPosition p u h t,axialVelocity u h t)

namespace RealizedChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d}
  {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
include J

theorem force_on_chord (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (Y : (PhaseCurve d)) (t : UnitInterval) :
    F.linearForce (chordEnds p u h) Y t=(-(2*chordSpeed h t)) • B (Y t).2 := by
  let z := p+chordParameter h t • u
  have hs := chordParameter_bounds J.positive.le t.property
  have hc : ContDiffAt ℝ ∞ C z := hC.contDiffAt (hΩ.mem_nhds (J.inside _ hs))
  change fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d)) (F.phase (chordEnds p u h) t) (Y t)=_
  rw [(F.forceGerm _ J.mem t).fderiv_eq,J.path_eq t,fderiv_geodesicForce_apply σ _ _ hc]
  have h₀ : K (fderiv ℝ C z (Y t).1) u u=0 := J.stationary _ hs _
  have hB : σ • K (C z) u (Y t).2=B (Y t).2 := J.slice _ hs _
  change -σ • (K (fderiv ℝ C z (Y t).1) (chordSpeed h t • u) (chordSpeed h t • u)+
    (2:ℝ) • K (C z) (chordSpeed h t • u) (Y t).2)=_
  simp only [K_smul_left,K_smul_right,h₀,smul_zero,zero_add,← hB]
  module

theorem profile (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (w : (Space d)) {b : ℝ} (heig : B w=b • w)
    (T : ChordProfile (1-2*b)) (t : UnitInterval) :
    F.variation (chordEnds p u h) (T.value (-h) • w,T.value h • w) t =
      (T.value (chordParameter h t) • w,(chordSpeed h t*T.slope (chordParameter h t)) • w) := by
  let x := fun s ↦ T.value (chordParameter h s) • w
  let v := fun s ↦ (chordSpeed h s*T.slope (chordParameter h s)) • w
  let a := fun s ↦ (((1-2*b)-1)*(chordSpeed h s)^2*T.slope (chordParameter h s)) • w
  have dx (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivAt x (v s) s :=
    ((T.time_derivatives J.positive.le hs).1).smul_const w
  have dv (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivAt v (a s) s :=
    ((T.time_derivatives J.positive.le hs).2).smul_const w
  let Y : (PhaseCurve d) := ⟨fun s ↦ (x s,v s),
    (continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn dx)).prodMk
      (continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn dv))⟩
  let A := F.linearForce (chordEnds p u h) Y
  have ha (s : ℝ) (hs : s ∈ UnitInterval) : pathExtend A s=a s := by
    rw [pathExtend_mem A s hs]
    change F.linearForce (chordEnds p u h) Y ⟨s,hs⟩=a s
    rw [J.force_on_chord hΩ hC]
    change (-(2*chordSpeed h s)) • B ((chordSpeed h s*T.slope (chordParameter h s)) • w)=a s
    rw [map_smul,heig]
    dsimp only [a]
    module
  have hY := green_phase_of_derivatives (a := A) (y := Y) (x := x) (v := v) (fun _ ↦ rfl)
    dx (fun s hs ↦ ha s hs ▸ dv s hs) (show x 0=T.value (-h) • w by simp [x]) (show x 1=T.value h • w by simp [x])
  have hy := F.variation_unique J.mem (T.value (-h) • w,T.value h • w) hY
  exact congrArg (fun y : (PhaseCurve d) ↦ y t) hy.symm

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

theorem directions.leading_apply_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E} (hW : IsOpen W) {p : E} (hp : p ∈ W) (xs : List E) {A : E → F →L[ℝ] G} {v : E → F}
    (hA : ContDiffOn ℝ ∞ A W) (hv : ContDiffOn ℝ ∞ v W)
    (hz : ∀ ys : List E, ys.length< xs.length → directions v ys p=0) :
    directions (fun y ↦ A y (v y)) xs p=A p (directions v xs p) := by
  let L : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := F) (F := (F →L[ℝ] G) →L[ℝ] G) L
  have hL := ContDiff.comp_contDiffOn («E» := E) (F := F) (G := (F →L[ℝ] G) →L[ℝ] G) hc hv
  have ev (ys : List E) : directions (L ∘ v) ys p=L (directions v ys p) :=
    directions.linear_map («E» := E) (F := F) (G := (F →L[ℝ] G) →L[ℝ] G) hW hv L ys hp
  have h := directions.leading_apply hW hp xs hL hA (fun ys hy ↦ by rw [ev,hz ys hy,map_zero])
  rw [ev] at h
  exact h

namespace SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def translationPhase (b : (Space d)) : (PhaseCurve d) := ContinuousMap.const UnitInterval (b,0)
def translatedVariation (b : (Space d)) (q : ((Space d) × (Space d))) := F.variation q (b,b)-translationPhase b
def translatedSource (b : (Space d)) (q : ((Space d) × (Space d))) := F.linearForce q (translationPhase b)

theorem smooth_linearForce : ContDiffOn ℝ ∞ F.linearForce F.domain := by
  let D : C(((Space d) × (Space d)),((Space d) × (Space d)) →L[ℝ] (Space d)) := ⟨fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d)),F.smoothForce.continuous_fderiv (by decide)⟩
  let A : C(UnitInterval,((Space d) × (Space d)) →L[ℝ] (Space d)) →L[ℝ] ((PhaseCurve d) →L[ℝ] (AccelerationCurve d)) := pathApply
  have ha := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := C(UnitInterval,((Space d) × (Space d)) →L[ℝ] (Space d))) (F := (PhaseCurve d) →L[ℝ] (AccelerationCurve d)) A
  have hd : ContDiff ℝ ∞ (D : ((Space d) × (Space d)) → ((Space d) × (Space d)) →L[ℝ] (Space d)) := F.smoothForce.fderiv_right (by simp)
  exact ha.comp_contDiffOn ((postcomp_contDiff D hd).comp_contDiffOn F.smooth)

theorem smooth_translated (b : (Space d)) : ContDiffOn ℝ ∞ (F.translatedVariation b) F.domain := by
  have hv : ContDiffOn ℝ ∞ (fun q ↦ F.variation q (b,b)) F.domain := fun q hq ↦ (F.smooth_variation hq (b,b)).contDiffWithinAt
  exact hv.sub contDiffOn_const

theorem translated_equation (b : (Space d)) {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) :
    F.translatedVariation b q=greenOperator (F.translatedSource b q+F.linearForce q (F.translatedVariation b q)) := by
  have he := F.variation_equation hq (b,b)
  rw [affinePhaseMap_apply,affinePhase_diagonal] at he
  change F.variation q (b,b)-translationPhase b=greenOperator (F.linearForce q (translationPhase b)+
    F.linearForce q (F.variation q (b,b)-translationPhase b))
  rw [map_sub,add_sub_cancel]
  change F.variation q (b,b)-ContinuousMap.const UnitInterval (b,0)=_
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

theorem translated_word (b : (Space d)) {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (xs : List ((Space d) × (Space d)))
    (hz : ∀ ys : List ((Space d) × (Space d)), ys.length< xs.length → directions (F.translatedVariation b) ys q=0) :
    directions (F.translatedVariation b) xs q=greenOperator
      (directions (F.translatedSource b) xs q+F.linearForce q (directions (F.translatedVariation b) xs q)) := by
  let V := F.translatedVariation b
  let N := F.translatedSource b
  let M := F.linearForce
  have hN : ContDiffOn ℝ ∞ N F.domain := F.smooth_linearForce.clm_apply contDiffOn_const
  have hMV : ContDiffOn ℝ ∞ (fun x ↦ M x (V x)) F.domain := F.smooth_linearForce.clm_apply (F.smooth_translated b)
  have he : V =ᶠ[𝓝 q] greenOperator ∘ (fun x ↦ N x+M x (V x)) :=
    (show ∀ᶠ x in 𝓝 q, x ∈ F.domain from F.isOpen.mem_nhds hq).mono fun _ hx ↦ F.translated_equation b hx
  have hh := (directions.congr_germ he xs).eq_of_nhds
  rw [directions.linear_map F.isOpen (hN.add hMV) greenOperator xs hq] at hh
  dsimp only [Function.comp_apply] at hh
  rw [directions.add F.isOpen hN hMV xs hq] at hh
  dsimp only at hh
  rw [directions.leading_apply_right F.isOpen hq xs F.smooth_linearForce (F.smooth_translated b) hz] at hh
  exact hh

theorem translated_flat (b : (Space d)) {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (n : ℕ)
    (hz : ∀ ys : List ((Space d) × (Space d)), ys.length< n → directions (F.translatedSource b) ys q=0) :
    ∀ xs : List ((Space d) × (Space d)), xs.length< n → directions (F.translatedVariation b) xs q=0 := by
  have h (k : ℕ) : ∀ xs : List ((Space d) × (Space d)), xs.length=k → k< n → directions (F.translatedVariation b) xs q=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro xs hx hk
      have he := F.translated_word b hq xs (fun ys hy ↦ ih ys.length (hy.trans_eq hx) ys rfl (hy.trans (hx ▸ hk)))
      rw [hz xs (hx ▸ hk),zero_add] at he
      apply linearized_green_unique (I := UnitInterval) («E» := ((Space d) × (Space d))) (F := (Space d)) greenOperator F.force F.smoothForce (F.regular q hq) (a := (0:(PhaseCurve d)))
      · rw [zero_add]; exact he
      · rw [map_zero,map_zero,add_zero]
  exact fun xs hn ↦ h _ xs rfl hn

end SmoothEndpointFamily
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

theorem directions.map_inputs {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {g : F → G} (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    (L : E →L[ℝ] F) (hm : MapsTo L U V) (xs : List E) :
    EqOn (directions (g ∘ L) xs) (directions g (xs.map L) ∘ L) U := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro x hx
    have he : directions (g ∘ L) ws =ᶠ[𝓝 x] (directions g (ws.map L) ∘ L) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun _ hy ↦ ih hy
    have h := (((directions.smooth hV hg (ws.map L)).contDiffAt (hV.mem_nhds (hm hx))).differentiableAt (by simp)).hasFDerivAt.comp x L.hasFDerivAt
    exact DFunLike.congr_fun (he.fderiv_eq.trans h.fderiv) w

namespace OrientedEndpointChart
variable {d : ℕ} {C : Space d → Cubic d} {p : Space d} (D : OrientedEndpointChart C p)

theorem translated_law {q : ((Space d) × (Space d))} (hq : q ∈ D.domain) (b : (Space d)) (xs : List ((Space d) × (Space d))) :
    midpointEvaluation (directions (D.plus.translatedVariation b) xs q)+
      midpointEvaluation (directions (D.minus.translatedVariation b) (xs.map Prod.swap) q.swap)=0 := by
  let S : ((Space d) × (Space d)) →L[ℝ] ((Space d) × (Space d)) := (ContinuousLinearMap.snd ℝ (Space d) (Space d)).prod (ContinuousLinearMap.fst ℝ (Space d) (Space d))
  let L := midpointEvaluation (d := d)
  let Y := D.plus.translatedVariation b
  let Z := D.minus.translatedVariation b
  have hm : MapsTo S D.domain D.minus.domain := fun x hx ↦ D.minusDomain x hx
  have hY : ContDiffOn ℝ ∞ Y D.domain := (D.plus.smooth_translated b).mono (fun x h ↦ D.plusDomain x h)
  have hZ : ContDiffOn ℝ ∞ (Z ∘ S) D.domain := (D.minus.smooth_translated b).comp S.contDiff.contDiffOn hm
  have hzero : L ∘ (fun x ↦ Y x+Z (S x)) =ᶠ[𝓝 q] (fun _ ↦ 0) := by
    filter_upwards [D.isOpen.mem_nhds hq] with x hx
    have h := D.variation_law hx (b,b)
    change midpointEvaluation (D.plus.variation x (b,b))+midpointEvaluation (D.minus.variation x.swap (b,b))=b+b at h
    change L ((D.plus.variation x (b,b)-SmoothEndpointFamily.translationPhase b)+(D.minus.variation x.swap (b,b)-SmoothEndpointFamily.translationPhase b))=0
    rw [map_add,map_sub,map_sub,show L (SmoothEndpointFamily.translationPhase b)=b from rfl]
    change (L (D.plus.variation x (b,b))-b)+(L (D.minus.variation x.swap (b,b))-b)=0
    linear_combination (norm := abel) h
  have hh := (directions.congr_germ hzero xs).eq_of_nhds
  have hsum : ContDiffOn ℝ ∞ (fun x ↦ Y x+Z (S x)) D.domain := hY.add hZ
  rw [directions.zero,directions.linear_map D.isOpen hsum L xs hq] at hh
  change L (directions (fun x ↦ Y x+(Z ∘ S) x) xs q)=0 at hh
  rw [directions.add D.isOpen hY hZ xs hq] at hh
  change L (directions Y xs q+directions (Z ∘ S) xs q)=0 at hh
  rw [directions.map_inputs D.isOpen D.minus.isOpen (D.minus.smooth_translated b) S hm xs hq,map_add] at hh
  exact hh

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

def chordTime (h s : ℝ) := (Real.exp s-Real.exp (-h))/(Real.exp h-Real.exp (-h))
def chordTimeSpeed (h s : ℝ) := Real.exp s/(Real.exp h-Real.exp (-h))

theorem chordDifference_pos {h : ℝ} (hh : 0< h) : 0< Real.exp h-Real.exp (-h) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem chordTime_mem {s h : ℝ} (hh : 0< h) (hs : s ∈ Icc (-h) h) : chordTime h s ∈ Icc (0:ℝ) 1 := by
  have hd := chordDifference_pos hh
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hs.1)) hd.le,?_⟩
  exact (div_le_one hd).mpr (sub_le_sub_right (Real.exp_le_exp.mpr hs.2) _)

@[simp] theorem chordTime_left (h : ℝ) : chordTime h (-h)=0 := by simp [chordTime]
@[simp] theorem chordTime_right {h : ℝ} (hh : 0< h) : chordTime h h=1 := div_self (chordDifference_pos hh).ne'

theorem hasDerivAt_chordTime (h s : ℝ) : HasDerivAt (chordTime h) (chordTimeSpeed h s) s :=
  ((Real.hasDerivAt_exp s).sub_const (Real.exp (-h))).div_const _
theorem hasDerivAt_chordTimeSpeed (h s : ℝ) : HasDerivAt (chordTimeSpeed h) (chordTimeSpeed h s) s :=
  (Real.hasDerivAt_exp s).div_const _

theorem chordDensity_at_time {h : ℝ} (hh : 0< h) (s : ℝ) : chordDensity h (chordTime h s)=Real.exp s := by
  unfold chordDensity chordTime
  rw [div_mul_cancel₀ _ (chordDifference_pos hh).ne']
  ring

theorem chordParameter_at_time {h : ℝ} (hh : 0< h) (s : ℝ) : chordParameter h (chordTime h s)=s := by
  rw [chordParameter,chordDensity_at_time hh,Real.log_exp]

theorem chordSpeed_timeSpeed {h : ℝ} (hh : 0< h) (s : ℝ) :
    chordSpeed h (chordTime h s)*chordTimeSpeed h s=1 := by
  rw [chordSpeed,chordTimeSpeed,chordDensity_at_time hh]
  field_simp [(chordDifference_pos hh).ne',(Real.exp_pos s).ne']

theorem chordTime_midpoint {h : ℝ} (hh : 0< h) : chordTime h (Real.log (Real.cosh h))=1/2 := by
  rw [chordTime,Real.exp_log (Real.cosh_pos _),Real.cosh_eq]
  field_simp [(chordDifference_pos hh).ne']
  ring

end EuclideanMidpointRigidity.Endpoint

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

theorem coefficient_equations (η f₁ f₂ f₃ f₄ : ℝ) :
    (v₁ f₁).derivative.derivative = C f₁ * X ∧
    (v₂ η f₁ f₂).derivative.derivative = C η * (v₁ f₁).derivative + C f₂ * X^2 ∧
    (v₃ η f₁ f₂ f₃).derivative.derivative =
      C η * (v₂ η f₁ f₂).derivative + C f₃ * X^3 ∧
    (v₄ η f₁ f₂ f₃ f₄).derivative.derivative =
      C η * (v₃ η f₁ f₂ f₃).derivative + C f₄ * X^4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;>
    simp only [coeff_derivative, v₁, v₂, v₃, v₄, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_one] <;>
    (by_cases h : n < 6
     · interval_cases n <;> norm_num <;> ring
     · split_ifs <;> first | omega | simp_all)

theorem coefficient_endpoints (η f₁ f₂ f₃ f₄ x : ℝ) (hx : x = -1 ∨ x = 1) :
    (v₁ f₁).eval x = 0 ∧ (v₂ η f₁ f₂).eval x = 0 ∧
    (v₃ η f₁ f₂ f₃).eval x = 0 ∧ (v₄ η f₁ f₂ f₃ f₄).eval x = 0 := by
  rcases hx with rfl | rfl <;> norm_num [v₁, v₂, v₃, v₄]

def fourth (η f₁ f₂ : ℝ) : ℝ :=
  (v₁ f₁).coeff 1 / 2 + (v₂ η f₁ f₂).coeff 0

def sixth (η f₁ f₂ f₃ f₄ : ℝ) : ℝ :=
  -(v₁ f₁).coeff 1 / 12 + (v₁ f₁).coeff 3 / 8 +
    (v₂ η f₁ f₂).coeff 2 / 4 + (v₃ η f₁ f₂ f₃).coeff 1 / 2 +
    (v₄ η f₁ f₂ f₃ f₄).coeff 0

theorem fourth_eq (η f₁ f₂ : ℝ) :
    fourth η f₁ f₂ = (f₁*(η-2) - 2*f₂)/24 := by
  norm_num [fourth, v₁, v₂, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  ring

theorem sixth_eq (η f₁ f₂ f₃ f₄ : ℝ) :
    sixth η f₁ f₂ f₃ f₄ =
      ((-3*η^3+7*η^2-15*η+25)*f₁ + (4*η^2-6*η)*f₂ +
        (12*η-18)*f₃ - 24*f₄)/720 := by
  simp only [sixth, v₁, v₂, v₃, v₄, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num
  ring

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

theorem scalar_response_in_line_coordinate {h b : ℝ} (hh : 0< h) {f x v : ℝ → ℝ}
    (dx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (v t) t)
    (dv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v
      ((chordSpeed h t)^2*f (chordParameter h t)-2*b*chordSpeed h t*v t) t)
    (h₀ : x 0=0) (h₁ : x 1=0) :
    ∃ X V, ScalarDirichlet (1-2*b) h f X V ∧ X (Real.log (Real.cosh h))=x (1/2) := by
  let X := x ∘ chordTime h
  let V := fun s ↦ chordTimeSpeed h s*v (chordTime h s)
  refine ⟨X,V,⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hs
    simpa only [X,V,mul_comm] using (dx _ (chordTime_mem hh hs)).comp s (hasDerivAt_chordTime h s)
  · intro s hs
    let c := chordSpeed h (chordTime h s)
    let d := chordTimeSpeed h s
    let g := v (chordTime h s)
    have hcd : c*d=1 := chordSpeed_timeSpeed hh s
    have h := (hasDerivAt_chordTimeSpeed h s).fun_mul ((dv _ (chordTime_mem hh hs)).comp s (hasDerivAt_chordTime h s))
    rw [chordParameter_at_time hh] at h
    change HasDerivAt V (d*g+d*((c^2*f s-2*b*c*g)*d)) s at h
    have he : d*g+d*((c^2*f s-2*b*c*g)*d)=(1-2*b)*V s+f s := by
      change _=(1-2*b)*(d*g)+f s
      calc
        _ = (1-2*b*(c*d))*(d*g)+(c*d)^2*f s := by ring
        _ = _ := by rw [hcd]; ring
    rwa [he] at h
  · simpa only [X,Function.comp_apply,chordTime_left] using h₀
  · simpa only [X,Function.comp_apply,chordTime_right hh] using h₁
  · exact congrArg x (chordTime_midpoint hh)

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

namespace RealizedChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d}
  {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
include J

theorem symmetric_slice (o v : (Space d)) : ⟪o,B v⟫_ℝ =⟪B o,v⟫_ℝ := by
  have ht : 0 ∈ Icc (-h) h := ⟨neg_nonpos.mpr J.positive.le,J.positive.le⟩
  rw [← J.slice 0 ht v,← J.slice 0 ht o,real_inner_smul_right,real_inner_smul_left,K_selfAdjoint]

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.directions
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem leading_comp {U : Set E} {V : Set F} {f : E → F} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U V) {p : E} (hp : p ∈ U)
    (xs : List E) {g : F → G} (hg : ContDiffOn ℝ ∞ g V)
    (hz : ∀ ys : List F, ys.length< xs.length → directions g ys (f p)=0) :
    directions (g ∘ f) xs p=directions g (xs.map (fderiv ℝ f p)) (f p) := by
  let L := fderiv ℝ f p
  have h (n : ℕ) : ∀ (xs : List E), xs.length=n → ∀ (g : F → G), ContDiffOn ℝ ∞ g V →
      (∀ ys : List F, ys.length< n → directions g ys (f p)=0) →
      directions (g ∘ f) xs p=directions g (xs.map L) (f p) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro xs hlen g hg hz
      cases xs using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs w =>
        have hlen' : xs.length+1=n := by simpa using hlen
        let A := fderiv ℝ g ∘ f
        let v := directional f w
        have hA : ContDiffOn ℝ ∞ A U := (hg.fderiv_of_isOpen hV (by simp)).comp hf hm
        have hv : ContDiffOn ℝ ∞ v U := smooth hU hf [w]
        have he : directional (g ∘ f) w =ᶠ[𝓝 p] (fun x ↦ A x (v x)) :=
          (show ∀ᶠ x in 𝓝 p, x ∈ U from hU.mem_nhds hp).mono fun x hx ↦
            DFunLike.congr_fun (((hg.contDiffAt (hV.mem_nhds (hm hx))).differentiableAt (by simp)).hasFDerivAt.comp x
              ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv w
        have coeff (ys : List E) (hy : ys.length< n) (z : F) :
            directions A ys p z=directions g (ys.map L++[z]) (f p) := by
          let M := ContinuousLinearMap.apply ℝ G z
          have heval := linear_map hU hA M ys hp
          have hi := ih ys.length hy ys rfl (directional g z) (smooth hV hg [z]) (fun ts ht ↦ by
            change directions (directions g [z]) ts (f p)=0
            rw [← append]
            exact hz _ (by simp only [List.length_append,List.length_singleton]; omega))
          rw [append]
          exact heval.symm.trans hi
        have hl (ys : List E) (hy : ys.length< xs.length) : directions A ys p=0 := by
          ext z : 1
          rw [coeff ys (by omega)]
          exact hz _ (by simp only [List.length_append,List.length_map,List.length_singleton]; omega)
        rw [append,List.map_append]
        change directions (directional (g ∘ f) w) xs p=directions g (xs.map L++[L w]) (f p)
        rw [(congr_germ he xs).eq_of_nhds,leading_apply hU hp xs hA hv hl]
        exact coeff xs (by omega) (L w)
  exact h _ xs rfl g hg hz

end EuclideanMidpointRigidity.directions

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

def sumValue (ss : List (PhaseProduct d)) (D : (Space d) → (Cubic d)) (q : ((Space d) × (Space d))) := (ss.map (fun s ↦ s.value D q)).sum

def terms : List ((Space d) × (Space d)) → List (PhaseProduct d)
  | [] => [⟨[],none,none⟩]
  | w::ws => (terms ws).flatMap (fun s ↦ s.derivative w)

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

private theorem slot_rate (o : Option (Space d)) (v w : (Space d)) :
    HasDerivAt (fun t : ℝ ↦ o.getD (v+t • w)) (if o.isNone then w else 0) 0 := by
  cases o with
  | some z => exact hasDerivAt_const 0 z
  | none => simpa only [Option.getD,Option.isNone,ite_true,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v

theorem rate {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    (s : PhaseProduct d) {q : ((Space d) × (Space d))} (hq : q.1 ∈ W) (w : ((Space d) × (Space d))) :
    directional (s.value D) w q=sumValue (s.derivative w) D q := by
  let line := fun t : ℝ ↦ q+t • w
  have hl : HasDerivAt line w 0 := by simpa only [line,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add q
  have h₀ : line 0=q := by simp [line]
  have hg := ((smooth hW hD s).contDiffAt ((hW.preimage continuous_fst).mem_nhds hq)).differentiableAt (by simp)
  have whole := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h₀.symm
  have dx : HasDerivAt (fun t : ℝ ↦ q.1+t • w.1) w.1 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w.1).const_add q.1
  have hd := (((directions.smooth hW hD s.spatial).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dx (by simp)
  have h := hasDerivAt_K hd (slot_rate s.left q.2 w.2) (slot_rate s.right q.2 w.2)
  have he := whole.unique h
  rcases s with ⟨xs,left,right⟩
  cases left <;> cases right <;>
    simpa [directional,sumValue,derivative,value,directions,Function.comp_def,K,add_assoc] using he

theorem sum_smooth {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W) (ss : List (PhaseProduct d)) :
    ContDiffOn ℝ ∞ (sumValue ss D) (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))) := by
  induction ss with
  | nil => exact contDiffOn_const
  | cons s ss ih => exact (smooth hW hD s).add ih

theorem sum_rate {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    (ss : List (PhaseProduct d)) {q : ((Space d) × (Space d))} (hq : q.1 ∈ W) (w : ((Space d) × (Space d))) :
    directional (sumValue ss D) w q=sumValue (ss.flatMap (fun s ↦ s.derivative w)) D q := by
  induction ss with
  | nil => change fderiv ℝ (fun _ : ((Space d) × (Space d)) ↦ (0:(Space d))) q w=0; rw [(hasFDerivAt_const (0:(Space d)) q).fderiv,zero_apply]
  | cons s ss ih =>
    have hv := directions.add (hW.preimage continuous_fst) (smooth hW hD s) (sum_smooth hW hD ss) [w] hq
    change directional (fun q ↦ s.value D q+sumValue ss D q) w q=directional (s.value D) w q+directional (sumValue ss D) w q at hv
    rw [rate hW hD s hq w,ih] at hv
    change directional (fun x ↦ s.value D x+sumValue ss D x) w q=sumValue ((s::ss).flatMap (fun s ↦ s.derivative w)) D q
    simpa only [sumValue,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using hv

theorem jet_formula {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W) (xs : List ((Space d) × (Space d))) :
    EqOn (directions (fun q : ((Space d) × (Space d)) ↦ K (D q.1) q.2 q.2) xs) (sumValue (terms xs) D) (Prod.fst ⁻¹' W) := by
  induction xs with
  | nil => intro q _; simp [terms,sumValue,value,directions]
  | cons w xs ih =>
    intro q hq
    have he : directions (fun q : ((Space d) × (Space d)) ↦ K (D q.1) q.2 q.2) xs =ᶠ[𝓝 q] sumValue (terms xs) D :=
      (show ∀ᶠ x in 𝓝 q, x ∈ (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))) from (hW.preimage continuous_fst).mem_nhds hq).mono fun _ hx ↦ ih hx
    exact (DFunLike.congr_fun he.fderiv_eq w).trans (sum_rate hW hD _ hq w)

end PhaseProduct
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def phaseCore (D : (Space d) → (Cubic d)) (q : ((Space d) × (Space d))) := K (D q.1) q.2 q.2

structure FlatAxialForce (D : Space d → Cubic d) (x u : Space d) : Prop where
  value : D x=0
  first : ∀ v w, K (directions D [v] x) u w=0
  second : ∀ v w, K (directions D [v,w] x) u u=0

theorem FlatAxialForce.flat {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    {x u : (Space d)} (hx : x ∈ W) (H₀ : FlatAxialForce D x u) (k : ℝ) (xs : List ((Space d) × (Space d))) (hn : xs.length<3) :
    directions (phaseCore D) xs (x,k • u)=0 := by
  rw [show directions (phaseCore D) xs (x,k • u)=PhaseProduct.sumValue (PhaseProduct.terms xs) D (x,k • u) from
    PhaseProduct.jet_formula hW hD xs (show (x,k • u) ∈ (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))) from hx)]
  have h₀ : directions D [] x=0 := H₀.value
  have hk (v w : (Space d)) : K (0:(Cubic d)) v w=0 := rfl
  have hr (v w : (Space d)) : K (directions D [v] x) w u=0 := (K_symm _ _ _).trans (H₀.first v w)
  rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
  · simp [PhaseProduct.terms,PhaseProduct.sumValue,PhaseProduct.value,h₀,hk]
  · simp [PhaseProduct.terms,PhaseProduct.sumValue,PhaseProduct.derivative,PhaseProduct.value,K_smul_left,K_smul_right,h₀,hk,H₀.first]
  · simp [PhaseProduct.terms,PhaseProduct.sumValue,PhaseProduct.derivative,PhaseProduct.value,K_smul_left,K_smul_right,h₀,hk,H₀.first,H₀.second,hr]
  · simp only [List.length_cons] at hn; omega

def tripleForce (D : (Space d) → (Cubic d)) (x v : (Space d)) (a b c : ((Space d) × (Space d))) :=
  K (directions D [a.1,b.1,c.1] x) v v+
  (2:ℝ) • (K (directions D [b.1,c.1] x) v a.2+K (directions D [a.1,c.1] x) v b.2+
    K (directions D [a.1,b.1] x) v c.2)+
  (2:ℝ) • (K (directions D [a.1] x) b.2 c.2+K (directions D [b.1] x) a.2 c.2+
    K (directions D [c.1] x) a.2 b.2)

theorem triple_force_formula {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    {x : (Space d)} (hx : x ∈ W) (v : (Space d)) (a b c : ((Space d) × (Space d))) : directions (phaseCore D) [a,b,c] (x,v)=tripleForce D x v a b c := by
  rw [show directions (phaseCore D) [a,b,c] (x,v)=_ from
    PhaseProduct.jet_formula hW hD [a,b,c] (show (x,v) ∈ (Prod.fst ⁻¹' W : Set ((Space d) × (Space d))) from hx)]
  simp [PhaseProduct.terms,PhaseProduct.sumValue,PhaseProduct.derivative,PhaseProduct.value,tripleForce,K_symm]
  module

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

theorem source_word {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (b : (Space d))
    {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (t : UnitInterval) (hx : (F.phase q t).1 ∈ Ω) (xs : List ((Space d) × (Space d)))
    (hz : ∀ ys : List ((Space d) × (Space d)), ys.length< xs.length → directions (phaseCore (directional C b)) ys (F.phase q t)=0) :
    (directions (F.translatedSource b) xs q) t=
      -σ • directions (phaseCore (directional C b)) (xs.map (fun w ↦ (F.variation q w) t)) (F.phase q t) := by
  let D := directional C b
  let M := (ContinuousMap.evalCLM ℝ t : (PhaseCurve d) →L[ℝ] ((Space d) × (Space d)))
  let N := (ContinuousMap.evalCLM ℝ t : (AccelerationCurve d) →L[ℝ] (Space d))
  let X := M ∘ F.phase
  let V : Set ((Space d) × (Space d)) := Prod.fst ⁻¹' Ω
  let U := F.domain ∩ X ⁻¹' V
  let L := (-σ) • ContinuousLinearMap.id ℝ (Space d)
  have hD : ContDiffOn ℝ ∞ D Ω := directions.smooth hΩ hC [b]
  have hV : IsOpen V := hΩ.preimage continuous_fst
  have hG : ContDiffOn ℝ ∞ (phaseCore D) V := PhaseProduct.smooth hΩ hD ⟨[],none,none⟩
  have hX : ContDiffOn ℝ ∞ X F.domain := M.contDiff.comp_contDiffOn F.smooth
  have hU : IsOpen U := hX.continuousOn.isOpen_inter_preimage F.isOpen hV
  have hqU : q ∈ U := ⟨hq,hx⟩
  have hm : MapsTo X U V := fun _ h ↦ h.2
  have hXU := hX.mono (show U ⊆ F.domain from inter_subset_left)
  have dx : fderiv ℝ X q=M.comp (fderiv ℝ F.phase q) :=
    (M.hasFDerivAt.comp q ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsrc : ContDiffOn ℝ ∞ (F.translatedSource b) F.domain := F.smooth_linearForce.clm_apply contDiffOn_const
  have he : (N ∘ F.translatedSource b) =ᶠ[𝓝 q] (L ∘ (phaseCore D ∘ X)) := by
    filter_upwards [hU.mem_nhds hqU] with y hy
    change fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d)) (F.phase y t) (b,0)= -σ • K (D (F.phase y t).1) (F.phase y t).2 (F.phase y t).2
    have hxy : (F.phase y t).1 ∈ Ω := hy.2
    rw [(F.forceGerm y hy.1 t).fderiv_eq,fderiv_geodesicForce_apply σ (F.phase y t) (b,0) (hC.contDiffAt (hΩ.mem_nhds hxy))]
    simp only [firstForceJet,firstProduct,D,directional,K,Prod.fst,Prod.snd,map_zero,smul_zero,add_zero]
  have hh := (directions.congr_germ he xs).eq_of_nhds
  rw [directions.linear_map F.isOpen hsrc N xs hq,directions.linear_map hU (hG.comp hXU hm) L xs hqU] at hh
  change (directions (F.translatedSource b) xs q) t= -σ • directions (phaseCore D ∘ X) xs q at hh
  rw [directions.leading_comp hU hV hXU hm hqU xs hG hz,dx] at hh
  exact hh

end EuclideanMidpointRigidity.SmoothEndpointFamily

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.RealizedChord
open Endpoint
variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} {F : SmoothEndpointFamily C σ p r}
variable (J : RealizedChord Ω C σ p u h B F)
include J

theorem forced_projection (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {o : (Space d)} {c : ℝ} (ho : B o=c • o)
    (Y : (PhaseCurve d)) (N : (AccelerationCurve d)) (hy : Y=greenOperator (N+F.linearForce (chordEnds p u h) Y))
    (f : ℝ → ℝ) (hf : ∀ t : UnitInterval, ⟪o,N t⟫_ℝ =(chordSpeed h t)^2*f (chordParameter h t)) :
    ∃ X V, ScalarDirichlet (1-2*c) h f X V ∧ X (Real.log (Real.cosh h))=⟪o,midpointEvaluation Y⟫_ℝ := by
  let A := N+F.linearForce (chordEnds p u h) Y
  let x := bvpPosition (0:(Space d)) 0 A
  let v := bvpVelocity (0:(Space d)) 0 A
  have he : Y=affinePhase 0 0+greenOperator A := by
    have hz : affinePhase (0:(Space d)) 0=0 := by ext t : 1; simp [affinePhase]
    rw [hz,zero_add]; exact hy
  have hp (t : UnitInterval) : (x t,v t)=Y t := green_phase_eq he t
  let L : (Space d) →L[ℝ] ℝ := innerSL ℝ o
  have hA (t : UnitInterval) : L (A t)=(chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*L (v t) := by
    change ⟪o,N t+F.linearForce _ Y t⟫_ℝ =_
    rw [inner_add_right,hf,J.force_on_chord hΩ hC,← hp t,real_inner_smul_right,J.symmetric_slice o (v t),ho,real_inner_smul_left]
    change _=_-2*c*chordSpeed h t*⟪o,v t⟫_ℝ
    ring
  have dx (t : ℝ) (_ : t ∈ UnitInterval) : HasDerivAt (L ∘ x) (L (v t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpPosition _ _ _ t)
  have dv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt (L ∘ v)
      ((chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*L (v t)) t := by
    have hv := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpVelocity (0:(Space d)) 0 A t)
    rw [pathExtend_mem A t ht] at hv
    exact hA ⟨t,ht⟩ ▸ hv
  obtain ⟨X,V,hsol,hval⟩ := scalar_response_in_line_coordinate J.positive (v := L ∘ v) dx dv
    (show (L ∘ x) 0=0 by simp [x]) (show (L ∘ x) 1=0 by simp [x])
  exact ⟨X,V,hsol,hval.trans (congrArg (fun z : (Space d) × (Space d) ↦ L z.1) (hp middleParameter))⟩

theorem translated_third (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (b : (Space d))
    (hflat : ∀ s ∈ Icc (-h) h, FlatAxialForce (directional C b) (p+s • u) u)
    (j₁ j₂ j₃ : ((Space d) × (Space d))) :
    let q := chordEnds p u h
    let xs := [j₁,j₂,j₃]
    let Y := directions (F.translatedVariation b) xs q
    let N := directions (F.translatedSource b) xs q
    Y=greenOperator (N+F.linearForce q Y) ∧ ∀ t : UnitInterval,
      N t= -σ • tripleForce (directional C b) (axialPosition p u h t) (axialVelocity u h t)
        (F.variation q j₁ t) (F.variation q j₂ t) (F.variation q j₃ t) := by
  let q := chordEnds p u h
  let D := directional C b
  have hD : ContDiffOn ℝ ∞ D Ω := directions.smooth hΩ hC [b]
  have ht (t : UnitInterval) := chordParameter_bounds J.positive.le t.property
  have hx (t : UnitInterval) : (F.phase q t).1 ∈ Ω := by rw [J.path_eq t]; exact J.inside _ (ht t)
  have hz (t : UnitInterval) (ys : List ((Space d) × (Space d))) (hy : ys.length<3) : directions (phaseCore D) ys (F.phase q t)=0 := by
    rw [J.path_eq t]
    exact (hflat _ (ht t)).flat hΩ hD (J.inside _ (ht t)) (chordSpeed h t) ys hy
  have hs (ys : List ((Space d) × (Space d))) (hy : ys.length<3) : directions (F.translatedSource b) ys q=0 := by
    ext t : 1
    rw [F.source_word hΩ hC b J.mem t (hx t) ys (fun zs he ↦ hz t zs (he.trans hy)),hz t _ (by simpa using hy),smul_zero]
    rfl
  refine ⟨F.translated_word b J.mem _ (F.translated_flat b J.mem 3 hs),?_⟩
  intro t
  rw [F.source_word hΩ hC b J.mem t (hx t) [j₁,j₂,j₃] (hz t)]
  change -σ • directions (phaseCore D) [F.variation q j₁ t,F.variation q j₂ t,F.variation q j₃ t] (F.phase q t)=_
  rw [J.path_eq t]
  exact congrArg (fun z : (Space d) ↦ -σ • z) (triple_force_formula (x := axialPosition p u h t) hΩ hD (J.inside _ (ht t)) _ _ _ _)

end EuclideanMidpointRigidity.RealizedChord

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

def boundaryValue (η h : ℝ) (F : ℝ → ℝ) :=
  let m := Real.log (Real.cosh h)
  (Real.exp (η*h)-Real.exp (η*(-h)))*F m-(Real.exp (η*h)-Real.exp (η*m))*F (-h)-
    (Real.exp (η*m)-Real.exp (η*(-h)))*F h

theorem boundaryValue_add (η h : ℝ) (f g : ℝ → ℝ) :
    boundaryValue η h (fun s ↦ f s+g s)=boundaryValue η h f+boundaryValue η h g := by
  dsimp [boundaryValue]; ring

theorem boundaryValue_scale (η h a : ℝ) (f : ℝ → ℝ) :
    boundaryValue η h (fun s ↦ a*f s)=a*boundaryValue η h f := by
  dsimp [boundaryValue]; ring

private theorem line_const {a b : ℝ} {F : ℝ → ℝ} (hF : ∀ s ∈ Icc a b, HasDerivAt F 0 s) :
    ∀ s ∈ Icc a b, F s=F a := by
  apply constant_of_has_deriv_right_zero
  · exact fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hF x (mem_Icc_of_Ico hx)).hasDerivWithinAt

theorem exp_line_diff (q s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (q*t)) (Real.exp (q*s)*q) s := by
  simpa only [mul_one,id_eq] using ((hasDerivAt_id s).const_mul q).exp

theorem VanishingResponse.boundary {η h : ℝ} {f : ℝ → ℝ} (H : VanishingResponse η h f)
    (hη : η≠0) (hh : 0< h) (P : LinePrimitive η f) : boundaryValue η h P.value=0 := by
  obtain ⟨X,V,H,hm⟩ := H
  let c := Real.exp ((-η)*(-h))*(V (-h)-P.slope (-h))
  have hc : ∀ s ∈ Icc (-h) h, Real.exp ((-η)*s)*(V s-P.slope s)=c := by
    apply line_const (F := fun s ↦ Real.exp ((-η)*s)*(V s-P.slope s))
    intro s hs
    apply ((exp_line_diff (-η) s).fun_mul ((H.velocity s hs).fun_sub (P.velocity s))).congr_deriv
    ring
  have hv (s : ℝ) (hs : s ∈ Icc (-h) h) : V s-P.slope s=c*Real.exp (η*s) := by
    rw [← hc s hs,neg_mul,Real.exp_neg]
    field_simp [(Real.exp_pos (η*s)).ne']
  let a := X (-h)-P.value (-h)-(c/η)*Real.exp (η*(-h))
  have ha : ∀ s ∈ Icc (-h) h, X s-P.value s-(c/η)*Real.exp (η*s)=a := by
    apply line_const (F := fun s ↦ X s-P.value s-(c/η)*Real.exp (η*s))
    intro s hs
    apply (((H.position s hs).fun_sub (P.position s)).fun_sub
      ((exp_line_diff η s).const_mul (c/η))).congr_deriv
    rw [hv s hs]
    field_simp [hη] <;> ring
  have hmem := chordParameter_bounds hh.le (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  rw [chordParameter_half] at hmem
  have hl := ha (-h) (left_mem_Icc.mpr (by linarith))
  have hr := ha h (right_mem_Icc.mpr (by linarith))
  have hm' := ha _ hmem
  rw [hm] at hm'
  rw [H.left] at hl
  rw [H.right] at hr
  dsimp only [boundaryValue]
  linear_combination -(Real.exp (η*h)-Real.exp (η*(-h)))*hm'+
    (Real.exp (η*h)-Real.exp (η*Real.log (Real.cosh h)))*hl+
    (Real.exp (η*Real.log (Real.cosh h))-Real.exp (η*(-h)))*hr

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

def sourceTaylor (a b c d x : ℝ) := a*x+b*x^2+c*x^3+d*x^4

def HasFourCoefficients (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ∃ ρ M : ℝ, 0<ρ ∧ 0≤ M ∧ ∀ x, |x|<ρ → |f x-sourceTaylor a b c d x|≤ M*|x|^5

theorem hasFourCoefficients_of_derivatives {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hp : 0 ∈ W) {a b c d : ℝ} (h₀ : f 0=0) (h₁ : iteratedDeriv 1 f 0=a)
    (h₂ : iteratedDeriv 2 f 0=2*b) (h₃ : iteratedDeriv 3 f 0=6*c) (h₄ : iteratedDeriv 4 f 0=24*d) :
    HasFourCoefficients f a b c d := by
  obtain ⟨ρ,M,hρ,hM,hb⟩ := exists_spatialTaylor_bound hW hf hp 4
  refine ⟨ρ,M,hρ,hM,?_⟩
  intro x hx
  have ht : spatialTaylor f 4 0 x=sourceTaylor a b c d x := by
    simp only [spatialTaylor,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      iteratedDeriv_zero,h₀,h₁,h₂,h₃,h₄,smul_eq_mul,sourceTaylor]
    norm_num [Nat.factorial]
    ring
  simpa only [zero_add,Real.norm_eq_abs,ht] using hb x hx

theorem log_cosh_coefficients : HasFourCoefficients (fun x : ℝ ↦ Real.log (Real.cosh x)) 0 (1/2) 0 (-1/12) := by
  let m := fun x : ℝ ↦ Real.log (Real.cosh x)
  let T := Real.tanh
  have hm : ContDiff ℝ ∞ m := Real.contDiff_cosh.log (fun x ↦ (Real.cosh_pos x).ne')
  have d₁ (x : ℝ) : HasDerivAt m (T x) x := by
    simpa only [m,T,Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  have d₂ (x : ℝ) : HasDerivAt T (1-(T x)^2) x := by
    have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    rw [show T=fun u ↦ Real.sinh u/Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
    apply h.congr_deriv
    field_simp [(Real.cosh_pos x).ne'] <;> ring
  have d₃ (x : ℝ) : HasDerivAt (fun u ↦ 1-(T u)^2) (-2*T x*(1-(T x)^2)) x := by
    convert ((d₂ x).fun_pow 2).const_sub 1 using 1 <;> first | rfl | ring
  have t₀ : T 0=0 := Real.tanh_zero
  have d₄ : HasDerivAt (fun u ↦ -2*T u*(1-(T u)^2)) (-2) 0 := by
    simpa only [t₀,zero_pow (by norm_num : 2≠0),sub_zero,mul_one,mul_zero,zero_mul,add_zero] using
      ((d₂ 0).const_mul (-2)).fun_mul (d₃ 0)
  have h₁ : iteratedDeriv 1 m=T := by rw [iteratedDeriv_one]; exact funext fun x ↦ (d₁ x).deriv
  have h₂ : iteratedDeriv 2 m=fun x ↦ 1-(T x)^2 := by rw [iteratedDeriv_succ,h₁]; exact funext fun x ↦ (d₂ x).deriv
  have h₃ : iteratedDeriv 3 m=fun x ↦ -2*T x*(1-(T x)^2) := by rw [iteratedDeriv_succ,h₂]; exact funext fun x ↦ (d₃ x).deriv
  apply hasFourCoefficients_of_derivatives isOpen_univ hm.contDiffOn (mem_univ 0)
  · simp [m]
  · rw [h₁,t₀]
  · norm_num [h₂,t₀]
  · norm_num [h₃,t₀]
  · change iteratedDeriv 4 m 0=_
    rw [iteratedDeriv_succ,h₃,d₄.deriv]
    norm_num

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def oddTilt (κ : ℝ) (f : ℝ → ℝ) (p s : ℝ) := Real.exp (κ*s)*(f (p+s)-f (p-s))

theorem oddTilt_coefficients {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {p : ℝ} (hp : p ∈ W) (κ : ℝ) :
    let a := iteratedDeriv 1 f p
    let c := iteratedDeriv 3 f p
    HasFourCoefficients (oddTilt κ f p) (2*a) (2*κ*a) (κ^2*a+c/3) ((κ^3*a+κ*c)/3) := by
  let u := fun s : ℝ ↦ p+s
  let v := fun s : ℝ ↦ p-s
  let D := u ⁻¹' W ∩ v ⁻¹' W
  have hu : ContDiff ℝ ∞ u := contDiff_const.add contDiff_id
  have hv : ContDiff ℝ ∞ v := contDiff_const.sub contDiff_id
  have hD : IsOpen D := (hW.preimage hu.continuous).inter (hW.preimage hv.continuous)
  have h₀ : 0 ∈ D := by simp [D,u,v,hp]
  have h₁ : ContDiffOn ℝ ∞ (f ∘ u) D := hf.comp hu.contDiffOn (fun _ hx ↦ hx.1)
  have h₂ : ContDiffOn ℝ ∞ (f ∘ v) D := hf.comp hv.contDiffOn (fun _ hx ↦ hx.2)
  let F := (f ∘ u)-(f ∘ v)
  let G := fun s : ℝ ↦ Real.exp (κ*s)
  have hF : ContDiffOn ℝ ∞ F D := h₁.sub h₂
  have hG : ContDiff ℝ ∞ G := by dsimp [G]; fun_prop
  have hsol : ContDiffOn ℝ ∞ (oddTilt κ f p) D := hG.contDiffOn.mul hF
  have dF (n : ℕ) : iteratedDeriv n F 0=(1-(-1:ℝ)^n)*iteratedDeriv n f p := by
    rw [show F=(f ∘ u)-(f ∘ v) from rfl,iteratedDeriv_sub ((h₁.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))
      ((h₂.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
    change iteratedDeriv n (fun s ↦ f (p+s)) 0-iteratedDeriv n (fun s ↦ f (p-s)) 0=_
    simp only [iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_sub,add_zero,sub_zero,smul_eq_mul]
    ring
  have dG (n : ℕ) : iteratedDeriv n G 0=κ^n := by simp [G,iteratedDeriv_exp_const_mul]
  have calcD (n : ℕ) : iteratedDeriv n (oddTilt κ f p) 0=
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*κ^i*((1-(-1:ℝ)^(n-i))*iteratedDeriv (n-i) f p) := by
    change iteratedDeriv n (G*F) 0=_
    rw [iteratedDeriv_mul (hG.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) ((hF.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
    simp only [dG,dF]
  apply hasFourCoefficients_of_derivatives hD hsol h₀
  · simp [oddTilt]
  all_goals rw [calcD] <;> norm_num [Finset.sum_range_succ,Nat.choose] <;> ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def chordMid (x : ℝ) := Real.log (Real.cosh x)

theorem chordMid_smooth : ContDiff ℝ ∞ chordMid :=
  Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'

theorem chordMid_diff (x : ℝ) : HasDerivAt chordMid (Real.tanh x) x := by
  unfold chordMid
  simpa only [Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

private theorem tanh_diff (x : ℝ) : HasDerivAt Real.tanh (1-(Real.tanh x)^2) x := by
  have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh=fun u ↦ Real.sinh u/Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  apply h.congr_deriv
  field_simp [(Real.cosh_pos x).ne'] <;> ring

def hyperMoment : ℕ → ℕ → ℚ → ℚ
  | 0,k,_ => if k=0 then 1 else 0
  | n+1,k,b => k*hyperMoment n (k-1) b+(b-k)*hyperMoment n (k+1) b

def hyperTerm (k : ℕ) (b : ℚ) (x : ℝ) := (Real.tanh x)^k*Real.exp ((b:ℝ)*chordMid x)

private theorem hyper_smooth (k : ℕ) (b : ℚ) : ContDiff ℝ ∞ (hyperTerm k b) := by
  have ht : ContDiff ℝ ∞ Real.tanh := by
    rw [show Real.tanh=fun u ↦ Real.sinh u/Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact (ht.pow k).mul (Real.contDiff_exp.comp (contDiff_const.mul chordMid_smooth))

private theorem hyper_diff (k : ℕ) (b : ℚ) :
    deriv (hyperTerm k b)=fun x ↦ (k:ℝ)*hyperTerm (k-1) b x+((b:ℝ)-k)*hyperTerm (k+1) b x := by
  funext x
  have de := ((chordMid_diff x).const_mul (b:ℝ)).exp
  cases k with
  | zero =>
    rw [show hyperTerm 0 b=fun t ↦ Real.exp ((b:ℝ)*chordMid t) by funext t; simp [hyperTerm]]
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_zero,hyperTerm,pow_zero,one_mul,pow_one]
    convert de.deriv using 1 <;> first | rfl | ring
  | succ k =>
    have h := (((tanh_diff x).fun_pow (k+1)).fun_mul de).deriv
    change deriv (fun y ↦ _*_) x=_
    rw [h]
    simp only [hyperTerm,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem hyperMoment_correct (n k : ℕ) (b : ℚ) :
    iteratedDeriv n (hyperTerm k b) 0=(hyperMoment n k b:ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [hyperMoment,hyperTerm,chordMid]
  | succ n ih =>
    rw [iteratedDeriv_succ',hyper_diff]
    have h₁ := ((contDiff_const (c := (k:ℝ))).mul (hyper_smooth (k-1) b)).contDiffAt (x := (0:ℝ))
    have h₂ := ((contDiff_const (c := (b:ℝ)-k)).mul (hyper_smooth (k+1) b)).contDiffAt (x := (0:ℝ))
    rw [iteratedDeriv_fun_add (h₁.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp))
      (h₂.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)),iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
    simp only [ih,hyperMoment]
    push_cast
    <;> rfl

theorem chordMid_moment (n : ℕ) : iteratedDeriv (n+1) chordMid 0=(hyperMoment n 1 0:ℝ) := by
  rw [iteratedDeriv_succ',show deriv chordMid=hyperTerm 1 0 by
    funext x; rw [(chordMid_diff x).deriv]; simp [hyperTerm]]
  exact hyperMoment_correct n 1 0

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

theorem smooth_line_derivative {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) W := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen hW (by simp)

theorem hasDerivAt_line_derivative {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {x : ℝ} (hx : x ∈ W) (n : ℕ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((smooth_line_derivative hW hf n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem exponential_form_of_third {W : Set ℝ} {f : ℝ → ℝ} {r p : ℝ} (hW : IsOpen W) (hc : IsPreconnected W)
    (hf : ContDiffOn ℝ ∞ f W) (hp : p ∈ W) (hr : r≠0) (hode : ∀ x ∈ W, iteratedDeriv 3 f x=r^2*iteratedDeriv 1 f x) :
    ∃ a b c : ℝ, ∀ x ∈ W, f x=a+b*Real.exp (r*x)+c*Real.exp (-(r*x)) := by
  let g := iteratedDeriv 1 f
  let k := iteratedDeriv 2 f
  let A := fun x ↦ r^2*f x-k x
  let B := fun x ↦ Real.exp (-(r*x))*(k x+r*g x)
  let C := fun x ↦ Real.exp (r*x)*(k x-r*g x)
  have constancy (F : ℝ → ℝ) (hF : ∀ x ∈ W, HasDerivAt F 0 x) : ∀ x ∈ W, F x=F p :=
    fun x hx ↦ hW.is_const_of_deriv_eq_zero hc (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF y hy).deriv) hx hp
  have d0 (x : ℝ) (hx : x ∈ W) : HasDerivAt f (g x) x := by simpa [g] using hasDerivAt_line_derivative hW hf hx 0
  have d1 (x : ℝ) (hx : x ∈ W) : HasDerivAt g (k x) x := hasDerivAt_line_derivative hW hf hx 1
  have d2 (x : ℝ) (hx : x ∈ W) : HasDerivAt k (r^2*g x) x := (hode x hx) ▸ hasDerivAt_line_derivative hW hf hx 2
  have dplus (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (r*s)) (Real.exp (r*x)*r) x := by
    simpa only [Function.comp_def,id_eq,mul_one] using (Real.hasDerivAt_exp (r*x)).comp x ((hasDerivAt_id x).const_mul r)
  have dminus (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (-(r*s))) (Real.exp (-(r*x))*(-r)) x := by
    simpa only [Function.comp_def,id_eq,mul_one] using (Real.hasDerivAt_exp (-(r*x))).comp x ((hasDerivAt_id x).const_mul r).fun_neg
  have hA := constancy A (fun x hx ↦ by convert ((d0 x hx).const_mul (r^2)).fun_sub (d2 x hx) using 1 <;> first | rfl | ring)
  have hB := constancy B (fun x hx ↦ by
    convert (dminus x).fun_mul ((d2 x hx).fun_add ((d1 x hx).const_mul r)) using 1 <;> first | rfl | ring)
  have hC := constancy C (fun x hx ↦ by
    convert (dplus x).fun_mul ((d2 x hx).fun_sub ((d1 x hx).const_mul r)) using 1 <;> first | rfl | ring)
  refine ⟨A p/r^2,B p/(2*r^2),C p/(2*r^2),?_⟩
  intro x hx
  rw [← hA x hx,← hB x hx,← hC x hx]
  dsimp only [A,B,C]
  rw [Real.exp_neg]
  field_simp [hr,(Real.exp_pos (r*x)).ne']
  <;> ring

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

def mid : RationalJet where
  value := chordMid
  coeff
    | 0 => 0
    | n+1 => hyperMoment n 1 0
  smooth := chordMid_smooth
  correct n := by cases n with
    | zero => simp [chordMid]
    | succ n => exact chordMid_moment n

def expTime (a : ℚ) : RationalJet where
  value x := Real.exp ((a:ℝ)*x)
  coeff n := a^n
  smooth := by fun_prop
  correct n := by simp [iteratedDeriv_exp_const_mul]

def expMid (a : ℚ) : RationalJet where
  value x := Real.exp ((a:ℝ)*chordMid x)
  coeff n := hyperMoment n 0 a
  smooth := Real.contDiff_exp.comp (contDiff_const.mul chordMid_smooth)
  correct n := by
    rw [← show hyperTerm 0 a=fun x ↦ Real.exp ((a:ℝ)*chordMid x) by funext x; simp [hyperTerm]]
    exact hyperMoment_correct n 0 a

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

def mul (f g : RationalJet) : RationalJet where
  value x := f.value x*g.value x
  coeff n := ∑ i ∈ Finset.range (n+1), (n.choose i:ℚ)*f.coeff i*g.coeff (n-i)
  smooth := f.smooth.mul g.smooth
  correct n := by
    rw [iteratedDeriv_fun_mul (f.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (g.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
    simp only [f.correct,g.correct]
    push_cast
    rfl

def coshTime (a : ℚ) := scale (1/2) ((expTime a).add (expTime (-a)))

theorem coshTime_value (a : ℚ) (h : ℝ) : (coshTime a).value h=Real.cosh ((a:ℝ)*h) := by
  simp [coshTime,scale,add,expTime,Real.cosh_eq,neg_mul]
  <;> ring

theorem iterated_zero_of_right {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ᶠ x in 𝓝[>] (0:ℝ), f x=0) (n : ℕ) : iteratedDeriv n f 0=0 := by
  obtain ⟨ε,hε,hx⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.mp hz)
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 ε :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))
  have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), iteratedDeriv n f x=0 := by
    filter_upwards [near] with x hxi
    have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxi)
      fun y hy ↦ hx ⟨hy.1,hy.2.le⟩
    rw [he.iteratedDeriv_eq (n := n)]
    simp [iteratedDeriv_const]
  have hc : Continuous (iteratedDeriv n f) :=
    (contDiffOn_univ.mp (smooth_line_derivative isOpen_univ hf.contDiffOn n)).continuous
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hd.mono fun _ he ↦ he.symm))

theorem two_moments (f g : RationalJet) {a b : ℝ}
    (hz : ∀ᶠ h in 𝓝[>] (0:ℝ), a*f.value h+b*g.value h=0) (n : ℕ) :
    a*(f.coeff n:ℝ)+b*(g.coeff n:ℝ)=0 := by
  have H := iterated_zero_of_right ((contDiff_const.mul f.smooth).add (contDiff_const.mul g.smooth)) hz n
  rwa [iteratedDeriv_fun_add (by exact (contDiff_const.mul f.smooth).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))
    (by exact (contDiff_const.mul g.smooth).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,f.correct,g.correct] at H

theorem independent (f g : RationalJet) (hdet : f.coeff 5*g.coeff 7-f.coeff 7*g.coeff 5≠0) {a b : ℝ}
    (hz : ∀ᶠ h in 𝓝[>] (0:ℝ), a*f.value h+b*g.value h=0) : a=0 ∧ b=0 := by
  have eq₁ := two_moments f g hz 5
  have eq₂ := two_moments f g hz 7
  have hD : (f.coeff 5:ℝ)*(g.coeff 7:ℝ)-(f.coeff 7:ℝ)*(g.coeff 5:ℝ)≠0 := by exact_mod_cast hdet
  constructor
  · apply (mul_eq_zero.mp (show a*((f.coeff 5:ℝ)*(g.coeff 7:ℝ)-(f.coeff 7:ℝ)*(g.coeff 5:ℝ))=0 by
      linear_combination (g.coeff 7:ℝ)*eq₁-(g.coeff 5:ℝ)*eq₂)).resolve_right hD
  · apply (mul_eq_zero.mp (show b*((f.coeff 5:ℝ)*(g.coeff 7:ℝ)-(f.coeff 7:ℝ)*(g.coeff 5:ℝ))=0 by
      linear_combination (f.coeff 5:ℝ)*eq₂-(f.coeff 7:ℝ)*eq₁)).resolve_right hD

end RationalJet
end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem chordEnds_swap (p u : (Space d)) (h : ℝ) : (chordEnds p u h).swap=chordEnds p (-u) h := by
  apply Prod.ext <;> simp [chordEnds,smul_neg,neg_smul]

theorem LiftedSection.eventually_realized_chords (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (D : OrientedEndpointChart S.field p) :
    let u := (S.a p)⁻¹ • S.axis p
    ∀ᶠ h in 𝓝[>] (0:ℝ), chordEnds p u h ∈ D.domain ∧
      RealizedChord S.domain S.field 1 p u h (S.axisSlice p) D.plus ∧
      RealizedChord S.domain S.field (-1) p (-u) h (S.axisSlice p) D.minus := by
  let u := (S.a p)⁻¹ • S.axis p
  obtain ⟨R,hR,hs⟩ := S.small_axial_chords hp hm
  let ρ := min D.plusRadius D.minusRadius
  have hρ : 0<ρ := lt_min D.positivePlus D.positiveMinus
  have h₁ : Continuous (fun h : ℝ ↦ h*‖u‖) := continuous_id.mul continuous_const
  have h₂ : Continuous (fun h : ℝ ↦ (Real.exp (2*h)-1)*‖u‖) := by fun_prop
  have h₃ : Continuous (fun h : ℝ ↦ chordEnds p u h) := by unfold chordEnds; fun_prop
  have hnear₁ : ∀ᶠ h in 𝓝 (0:ℝ), h*‖u‖<ρ := h₁.continuousAt (Iio_mem_nhds (by simpa using hρ : 0*‖u‖<ρ))
  have hnear₂ : ∀ᶠ h in 𝓝 (0:ℝ), (Real.exp (2*h)-1)*‖u‖<ρ :=
    h₂.continuousAt (Iio_mem_nhds (by simpa using hρ : (Real.exp (2*0)-1)*‖u‖<ρ))
  have hD : ∀ᶠ h in 𝓝 (0:ℝ), chordEnds p u h ∈ D.domain :=
    h₃.continuousAt (D.isOpen.mem_nhds (by simpa [chordEnds] using D.center))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds hnear₁,mem_nhdsWithin_of_mem_nhds hnear₂,mem_nhdsWithin_of_mem_nhds hD] with h hh hsmall hpos hvel hd
  have hc := hs h ⟨hh,hsmall⟩
  have hplus : AxialChord S.domain S.field 1 p u h (S.axisSlice p) := by simpa only [one_mul,u] using hc 1 (Or.inl rfl)
  have hminus : AxialChord S.domain S.field (-1) p (-u) h (S.axisSlice p) := by simpa [u,neg_smul] using hc (-1) (Or.inr rfl)
  have hP := hplus.short (hpos.trans_le (min_le_left _ _)) (hvel.trans_le (min_le_left _ _))
  have hM := hminus.short (by simpa only [norm_neg] using hpos.trans_le (min_le_right _ _))
    (by simpa only [norm_neg] using hvel.trans_le (min_le_right _ _))
  refine ⟨hd,⟨hplus,D.plusDomain _ hd,D.plusUnique _ hd _ _ hP⟩,⟨hminus,?_,?_⟩⟩
  · rw [← chordEnds_swap]; exact D.minusDomain _ hd
  · have hq : IsShortGeodesic S.field (-1) p D.minusRadius (chordEnds p u h).2 (chordEnds p u h).1
        (axialPosition p (-u) h) (axialVelocity (-u) h) := by simpa only [chordEnds,smul_neg,neg_smul,neg_neg] using hM
    rw [← chordEnds_swap]
    exact D.minusUnique _ hd _ _ hq

end EuclideanMidpointRigidity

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

def atPoint (D : (Space d) → (Cubic d)) (x u i j l o : (Space d)) : TiltData where
  q := ⟪o,K (directions D [i,j,l] x) u u⟫_ℝ
  p₁ := ⟪o,K (directions D [j,l] x) u i⟫_ℝ
  p₂ := ⟪o,K (directions D [i,l] x) u j⟫_ℝ
  p₃ := ⟪o,K (directions D [i,j] x) u l⟫_ℝ
  r₁ := ⟪o,K (directions D [i] x) j l⟫_ℝ
  r₂ := ⟪o,K (directions D [j] x) i l⟫_ℝ
  r₃ := ⟪o,K (directions D [l] x) i j⟫_ℝ

def eval (D : TiltData) (a b c x y z : ℝ) :=
  D.q*a*b*c+2*(D.p₁*x*b*c+D.p₂*a*y*c+D.p₃*a*b*z)+2*(D.r₁*a*y*z+D.r₂*x*b*z+D.r₃*x*y*c)

def reflect (D : TiltData) : TiltData := {D with p₁ := -D.p₁, p₂ := -D.p₂, p₃ := -D.p₃}

theorem atPoint_neg (D : (Space d) → (Cubic d)) (x u i j l o : (Space d)) : atPoint D x (-u) i j l o=(atPoint D x u i j l o).reflect := by
  simp [atPoint,reflect,K_neg_left,K_neg_right,inner_neg_right]

private theorem head (D : (Space d) → (Cubic d)) (xs : List (Space d)) (x v : (Space d)) (s : ℝ) :
    directions D ((s • v)::xs) x=s • directions D (v::xs) x := map_smul _ _ _

private theorem scale2 {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    {p : (Space d)} (hp : p ∈ W) (v w : (Space d)) (a b : ℝ) (xs : List (Space d)) :
    directions D ((a • v)::(b • w)::xs) p=(a*b) • directions D (v::w::xs) p := by
  rw [head,directions.perm hW hD (List.Perm.swap (b • w) v xs) hp,head,
    directions.perm hW hD (List.Perm.swap v w xs) hp,smul_smul]

private theorem scale3 {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W)
    {p : (Space d)} (hp : p ∈ W) (i j l : (Space d)) (a b c : ℝ) :
    directions D [a • i,b • j,c • l] p=(a*b*c) • directions D [i,j,l] p := by
  rw [scale2 hW hD hp]
  have hperm (w : (Space d)) : [i,j,w].Perm [w,i,j] := List.perm_middle (l₁ := [i,j]) (l₂ := [])
  rw [directions.perm hW hD (hperm _) hp,head,directions.perm hW hD (hperm l).symm hp,smul_smul]

theorem inner_triple {W : Set (Space d)} {D : (Space d) → (Cubic d)} (hW : IsOpen W) (hD : ContDiffOn ℝ ∞ D W) {p : (Space d)}
    (hp : p ∈ W) (u i j l o : (Space d)) (k a b c x y z : ℝ) :
    ⟪o,tripleForce D p (k • u) (a • i,(k*x) • i) (b • j,(k*y) • j) (c • l,(k*z) • l)⟫_ℝ =
      k^2*(atPoint D p u i j l o).eval a b c x y z := by
  simp only [tripleForce,Prod.fst,Prod.snd,scale3 hW hD hp,scale2 hW hD hp,head,K_smul_coeff,K_smul_left,K_smul_right,
    inner_add_right,real_inner_smul_right,atPoint,eval]
  ring

end TiltData
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def Endpoint.ChordProfile.ends {κ : ℝ} (P : ChordProfile κ) (h : ℝ) (v : (Space d)) : ((Space d) × (Space d)) := (P.value (-h) • v,P.value h • v)

def TiltData.profile {α β γ : ℝ} (D : TiltData) (P : ChordProfile α) (Q : ChordProfile β) (R : ChordProfile γ) (s : ℝ) :=
  D.eval (P.value s) (Q.value s) (R.value s) (P.slope s) (Q.slope s) (R.slope s)

theorem FlatAxialForce.neg {D : (Space d) → (Cubic d)} {x u : (Space d)} (hf : FlatAxialForce D x u) : FlatAxialForce D x (-u) :=
  ⟨hf.value,fun v w ↦ by rw [K_neg_left,hf.first,neg_zero],fun v w ↦ by rw [K_neg_left,K_neg_right,hf.second,neg_zero,neg_zero]⟩

theorem RealizedChord.projected_third {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {σ r : ℝ} {p u : (Space d)} {h : ℝ}
    {B : (Space d) →L[ℝ] (Space d)} {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (b : (Space d))
    (hf : ∀ s ∈ Icc (-h) h, FlatAxialForce (directional C b) (p+s • u) u)
    {i j l o : (Space d)} {α β γ c : ℝ} (hi : B i=α • i) (hj : B j=β • j) (hl : B l=γ • l) (ho : B o=c • o)
    (P : ChordProfile (1-2*α)) (Q : ChordProfile (1-2*β)) (R : ChordProfile (1-2*γ)) :
    let A := fun s ↦ TiltData.atPoint (directional C b) (p+s • u) u i j l o
    let Y := directions (F.translatedVariation b) [P.ends h i,Q.ends h j,R.ends h l] (chordEnds p u h)
    ∃ X V, ScalarDirichlet (1-2*c) h (fun s ↦ -σ*(A s).profile P Q R s) X V ∧
      X (Real.log (Real.cosh h))=⟪o,midpointEvaluation Y⟫_ℝ := by
  obtain ⟨he,hs⟩ := J.translated_third hΩ hC b hf (P.ends h i) (Q.ends h j) (R.ends h l)
  apply J.forced_projection hΩ hC ho _ _ he _
  intro t
  rw [hs,real_inner_smul_right]
  simp only [ChordProfile.ends]
  rw [J.profile hΩ hC i hi P t,J.profile hΩ hC j hj Q t,J.profile hΩ hC l hl R t]
  have hD : ContDiffOn ℝ ∞ (directional C b) Ω := directions.smooth hΩ hC [b]
  have hx : axialPosition p u h t ∈ Ω := J.inside _ (chordParameter_bounds J.positive.le t.property)
  simp only [axialVelocity]
  rw [TiltData.inner_triple hΩ hD hx]
  dsimp only [TiltData.profile,axialPosition]
  ring

theorem OrientedEndpointChart.reflected_third {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {p u : (Space d)} {h : ℝ}
    {B : (Space d) →L[ℝ] (Space d)} (D : OrientedEndpointChart C p) (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hd : chordEnds p u h ∈ D.domain) (J : RealizedChord Ω C 1 p u h B D.plus)
    (N : RealizedChord Ω C (-1) p (-u) h B D.minus) (b : (Space d))
    (hf : ∀ s ∈ Icc (-h) h, FlatAxialForce (directional C b) (p+s • u) u)
    {i j l o : (Space d)} {α β γ c : ℝ} (hi : B i=α • i) (hj : B j=β • j) (hl : B l=γ • l) (ho : B o=c • o)
    (P P' : ChordProfile (1-2*α)) (Q Q' : ChordProfile (1-2*β)) (R R' : ChordProfile (1-2*γ))
    (hp : P'.ends h i=(P.ends h i).swap) (hq : Q'.ends h j=(Q.ends h j).swap) (hr : R'.ends h l=(R.ends h l).swap) :
    let A := fun s ↦ TiltData.atPoint (directional C b) (p+s • u) u i j l o
    VanishingResponse (1-2*c) h (fun s ↦ ((A (-s)).reflect).profile P' Q' R' s-(A s).profile P Q R s) := by
  have hn (s : ℝ) (hs : s ∈ Icc (-h) h) : FlatAxialForce (directional C b) (p+s • (-u)) (-u) := by
    rw [smul_neg,← neg_smul]
    exact (hf (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩).neg
  obtain ⟨x,v,hx,ex⟩ := J.projected_third hΩ hC b hf hi hj hl ho P Q R
  obtain ⟨y,w,hy,ey⟩ := N.projected_third hΩ hC b hn hi hj hl ho P' Q' R'
  refine ⟨fun s ↦ x s+y s,fun s ↦ v s+w s,?_,?_⟩
  · convert hx.add hy using 1
    funext s
    dsimp only
    rw [TiltData.atPoint_neg,smul_neg,← neg_smul]
    ring
  · change x _+y _=0
    rw [ex,ey,hp,hq,hr,← chordEnds_swap,← inner_add_right]
    have law := D.translated_law hd b [P.ends h i,Q.ends h j,R.ends h l]
    rw [show (List.map Prod.swap [P.ends h i,Q.ends h j,R.ends h l])=[(P.ends h i).swap,(Q.ends h j).swap,(R.ends h l).swap] from rfl] at law
    rw [law,inner_zero_right]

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

end AnalyticLineFamily
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def Endpoint.constantProfile (κ : ℝ) : ChordProfile κ where
  value := fun _ ↦ 1
  slope := fun _ ↦ 0
  first s := hasDerivAt_const s 1
  second s := by simpa only [mul_zero] using hasDerivAt_const s (0:ℝ)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Polynomial
namespace EuclideanMidpointRigidity.Endpoint

def responsePolynomial (η a b c d h : ℝ) : ℝ[X] :=
  C (h^3)*v₁ a+C (h^4)*v₂ η a b+C (h^5)*v₃ η a b c+C (h^6)*v₄ η a b c d

theorem responsePolynomial_endpoint (η a b c d h x : ℝ) (hx : x= -1 ∨ x=1) :
    (responsePolynomial η a b c d h).eval x=0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_endpoints η a b c d x hx
  simp [responsePolynomial,h₁,h₂,h₃,h₄]

theorem responsePolynomial_equation (η a b c d h x : ℝ) :
    let p := responsePolynomial η a b c d h
    p.derivative.derivative.eval x=h*η*p.derivative.eval x+h^2*sourceTaylor a b c d (h*x)-
      h^7*η*(v₄ η a b c d).derivative.eval x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_equations η a b c d
  simp only [responsePolynomial,derivative_add,derivative_C_mul,h₁,h₂,h₃,h₄,eval_add,eval_mul,
    eval_C,eval_X,eval_pow,sourceTaylor]
  ring

theorem polynomial_interval_bound (p : ℝ[X]) : ∃ L : ℝ, 0≤ L ∧ ∀ x ∈ Icc (-1:ℝ) 1, |p.eval x|≤ L := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    p.continuous.continuousOn.abs
  exact ⟨_,abs_nonneg _,fun t ht ↦ hx ht⟩

theorem responsePolynomial_slope_bound (η a b c d : ℝ) :
    ∃ L : ℝ, 0≤ L ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-1:ℝ) 1,
      |(responsePolynomial η a b c d h).derivative.eval x|≤ L*h^3 := by
  obtain ⟨L₁,h₁,e₁⟩ := polynomial_interval_bound (v₁ a).derivative
  obtain ⟨L₂,h₂,e₂⟩ := polynomial_interval_bound (v₂ η a b).derivative
  obtain ⟨L₃,h₃,e₃⟩ := polynomial_interval_bound (v₃ η a b c).derivative
  obtain ⟨L₄,h₄,e₄⟩ := polynomial_interval_bound (v₄ η a b c d).derivative
  refine ⟨L₁+L₂+L₃+L₄,by positivity,?_⟩
  intro h hh x hx
  have hp (n : ℕ) (hn : 3≤ n) (v L : ℝ) (hv : |v|≤ L) : |h^n*v|≤ L*h^3 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hh.1 n),mul_comm]
    exact mul_le_mul hv (pow_le_pow_of_le_one hh.1 hh.2 hn) (pow_nonneg hh.1 _) ((abs_nonneg _).trans hv)
  simp only [responsePolynomial,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add (hp 3 (by decide) _ _ (e₁ x hx)) (hp 4 (by decide) _ _ (e₂ x hx)))
    (hp 5 (by decide) _ _ (e₃ x hx))) (hp 6 (by decide) _ _ (e₄ x hx))

theorem responsePolynomial_midpoint (η a b c d : ℝ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ h : ℝ,
      (responsePolynomial η a b c d h).eval (h/2-h^3/12)=
        h^4*fourth η a b+h^6*sixth η a b c d+h^8*r h := by
  let A := a/6
  let B := η*a/24+b/12
  let D := η*a/12
  let F := η^2*a/120+η*b/60+c/20
  let G := η^2*a/36
  let H := η^3*a/720+η^2*b/360+η*c/120+d/30
  let I := η^3*a/144
  let J := 7*η^3*a/720-η^2*b/120-η*c/40
  let r := fun h : ℝ ↦
    let g := 1/2-h^2/12;
    -(A*(g^2+g/2+1/4)-D*(g+1/2)-F+G)/12+
      B*g^4-G*g^3+J*g^2+h^2*(F*g^5-I*g^4)+h^4*H*g^6
  refine ⟨r,by dsimp [r]; fun_prop,?_⟩
  intro h
  simp only [responsePolynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,v₁,v₂,v₃,v₄,
    fourth_eq,sixth_eq,r,A,B,D,F,G,H,I,J]
  ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

theorem scalar_dirichlet_small_drift {y v f : ℝ → ℝ} {k R : ℝ} (hk : |k|≤1/4)
    (dy : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt y (v t) t)
    (dv : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt v (k*v t+f t) t)
    (hf : ∀ t ∈ Icc (-1:ℝ) 1, |f t|≤ R) (hl : y (-1)=0) (hr : y 1=0) :
    ∀ t ∈ Icc (-1:ℝ) 1, |y t|≤8*R := by
  let T := Icc (-1:ℝ) 1
  have hne : T.Nonempty := ⟨0,by norm_num [T]⟩
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMaxOn hne (HasDerivAt.continuousOn dv).abs
  have hV (t : ℝ) (ht : t ∈ T) : |v t|≤|v c| := hm ht
  obtain ⟨z,hz,dz⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1:ℝ)<1)
    (HasDerivAt.continuousOn dy) (hl.trans hr.symm) (fun x hx ↦ dy x (Ioo_subset_Icc_self hx))
  have hTz : z ∈ T := Ioo_subset_Icc_self hz
  have diam {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) : ‖a-b‖≤2 := by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hd (t : ℝ) (ht : t ∈ T) : ‖k*v t+f t‖≤|k| * |v c|+R := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg _)) (hf t ht))
  have hR : 0≤ R := (abs_nonneg (f c)).trans (hf c hc)
  have slope := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht ↦ (dv t ht).hasDerivWithinAt) hd
    (convex_Icc (-1:ℝ) 1) hTz hc
  rw [dz,sub_zero,Real.norm_eq_abs] at slope
  have hvc := slope.trans (mul_le_mul_of_nonneg_left (diam hc hTz) (by positivity))
  have hb : |v c|≤4*R := by nlinarith only [hvc,mul_le_mul_of_nonneg_right hk (abs_nonneg (v c))]
  intro t ht
  have hpos := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ (dy s hs).hasDerivWithinAt)
    (fun s hs ↦ (show ‖v s‖≤|v c| from hV s hs)) (convex_Icc (-1:ℝ) 1) (left_mem_Icc.mpr (by norm_num)) ht
  rw [hl,sub_zero,Real.norm_eq_abs] at hpos
  have hdist := diam ht (left_mem_Icc.mpr (by norm_num) : (-1:ℝ) ∈ T)
  linarith only [hpos.trans (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)),hb]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint

theorem scaled_line_mem {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (-1:ℝ) 1) : h*t ∈ Icc (-h) h := by
  exact ⟨by simpa using mul_le_mul_of_nonneg_left ht.1 hh,by simpa using mul_le_mul_of_nonneg_left ht.2 hh⟩

theorem scaled_midpoint_mem {h : ℝ} (hh : 0< h) : Real.log (Real.cosh h)/h ∈ Icc (-1:ℝ) 1 := by
  have hb := chordParameter_bounds hh.le (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  rw [chordParameter_half] at hb
  exact ⟨(le_div_iff₀ hh).mpr (by simpa using hb.1),(div_le_iff₀ hh).mpr (by simpa using hb.2)⟩

theorem dirichlet_polynomial_comparison {f : ℝ → ℝ} {a b c d : ℝ} (hf : HasFourCoefficients f a b c d) (η : ℝ) :
    ∃ M : ℝ, 0≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h f →
      |(responsePolynomial η a b c d h).eval (Real.log (Real.cosh h)/h)|≤ M*h^7 := by
  obtain ⟨ρ,K,hρ,hK,hf⟩ := hf
  obtain ⟨L,hL,hl⟩ := polynomial_interval_bound (v₄ η a b c d).derivative
  let M := K+|η| * L
  have hM : 0≤ M := by dsimp [M]; positivity
  refine ⟨8*M,by positivity,?_⟩
  have near : ∀ᶠ h in 𝓝 (0:ℝ), |h*η|<1/4 :=
    (continuous_id.mul continuous_const).abs.continuousAt (Iio_mem_nhds (by norm_num : |0*η|<(1:ℝ)/4))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),mem_nhdsWithin_of_mem_nhds near] with h hpos hsmall hη
  intro ⟨X,V,hsol,hmid⟩
  have hh : 0< h := hpos
  let p := responsePolynomial η a b c d h
  let y := fun t ↦ X (h*t)-p.eval t
  let v := fun t ↦ h*V (h*t)-p.derivative.eval t
  let g := fun t ↦ h^2*(f (h*t)-sourceTaylor a b c d (h*t))+h^7*η*(v₄ η a b c d).derivative.eval t
  have dh (t : ℝ) : HasDerivAt (fun s ↦ h*s) h t := by simpa using (hasDerivAt_id t).const_mul h
  have dy (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt y (v t) t := by
    have H := ((hsol.position _ (scaled_line_mem hh.le ht)).comp t (dh t)).fun_sub (p.hasDerivAt t)
    convert H using 1 <;> first | rfl | dsimp [v]; ring
  have dv (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt v (h*η*v t+g t) t := by
    have H := (((hsol.velocity _ (scaled_line_mem hh.le ht)).comp t (dh t)).const_mul h).fun_sub (p.derivative.hasDerivAt t)
    change HasDerivAt v (h*((η*V (h*t)+f (h*t))*h)-p.derivative.derivative.eval t) t at H
    convert H using 1
    change _=h*((η*V (h*t)+f (h*t))*h)-p.derivative.derivative.eval t
    have he := responsePolynomial_equation η a b c d h t
    change p.derivative.derivative.eval t=_ at he
    rw [he]
    dsimp only [v,g,p]
    ring
  have hg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |g t|≤ M*h^7 := by
    have ht' := scaled_line_mem hh.le ht
    have hab : |h*t|≤ h := abs_le.mpr ht'
    have hsource := (hf _ (hab.trans_lt hsmall)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hab 5) hK)
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (pow_nonneg hh.le 2),abs_of_nonneg (pow_nonneg hh.le 7)]
    calc
      _ ≤ h^2*(K*h^5)+(h^7*|η|)*L := add_le_add (mul_le_mul_of_nonneg_left hsource (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hl t ht) (by positivity))
      _ = _ := by dsimp [M]; ring
  have hlft : y (-1)=0 := by simp only [y,p,mul_neg_one,hsol.left,responsePolynomial_endpoint _ _ _ _ _ _ _ (Or.inl rfl),sub_self]
  have hrgt : y 1=0 := by simp only [y,p,mul_one,hsol.right,responsePolynomial_endpoint _ _ _ _ _ _ _ (Or.inr rfl),sub_self]
  let z := Real.log (Real.cosh h)/h
  have hz : h*z=Real.log (Real.cosh h) := by dsimp [z]; field_simp
  have H := scalar_dirichlet_small_drift hη.le dy dv hg hlft hrgt z (scaled_midpoint_mem hh)
  change |X (h*z)-p.eval z|≤_ at H
  rw [hz,hmid,zero_sub,abs_neg] at H
  simpa only [mul_assoc] using H

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint

private theorem midpoint_evaluation_error (η a b c d : ℝ) :
    ∃ M : ℝ, 0≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let p := responsePolynomial η a b c d h
      |p.eval (h/2-h^3/12)-p.eval (Real.log (Real.cosh h)/h)|≤ M*h^7 := by
  obtain ⟨ρ,K,hρ,hK,hlog⟩ := log_cosh_coefficients
  obtain ⟨L,hL,hder⟩ := responsePolynomial_slope_bound η a b c d
  refine ⟨L*K,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with h hpos hsmall hsmall₁
  have hh : 0< h := hpos
  have h₁ : h≤1 := hsmall₁.le
  let z := Real.log (Real.cosh h)/h
  let t := h/2-h^3/12
  let p := responsePolynomial η a b c d h
  have hz : z ∈ Icc (-1:ℝ) 1 := scaled_midpoint_mem hh
  have ht : t ∈ Icc (-1:ℝ) 1 := by
    have hb : h^3≤1 := pow_le_one₀ hh.le h₁
    dsimp only [t]; constructor <;> nlinarith only [hh,h₁,hb,pow_nonneg hh.le 3]
  have hlog' := hlog h (by rwa [abs_of_pos hh])
  rw [abs_of_pos hh] at hlog'
  have he : Real.log (Real.cosh h)-sourceTaylor 0 (1/2) 0 (-1/12) h=h*(z-t) := by
    dsimp [z,t,sourceTaylor]; field_simp; ring
  rw [he,abs_mul,abs_of_pos hh] at hlog'
  have hdist : |t-z|≤ K*h^4 := by
    rw [abs_sub_comm]
    apply le_of_mul_le_mul_left (a := h) _ hh
    nlinarith only [hlog']
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Icc (-1:ℝ) 1) ↦ (p.hasDerivAt x).hasDerivWithinAt)
    (fun x hx ↦ (show ‖p.derivative.eval x‖≤ L*h^3 from hder h ⟨hh.le,h₁⟩ x hx))
    (convex_Icc (-1:ℝ) 1) hz ht
  change |p.eval t-p.eval z|≤_
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq (by ring)

theorem vanishing_response_coefficients {f : ℝ → ℝ} {a b c d η : ℝ} (hf : HasFourCoefficients f a b c d)
    (hvan : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h f) : fourth η a b=0 ∧ sixth η a b c d=0 := by
  obtain ⟨A,hA,ha⟩ := dirichlet_polynomial_comparison hf η
  obtain ⟨B,hB,hb⟩ := midpoint_evaluation_error η a b c d
  obtain ⟨r,hr,he⟩ := responsePolynomial_midpoint η a b c d
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hr.continuousOn
  let V := fourth η a b
  let W := sixth η a b c d
  have bound : ∀ᶠ h in 𝓝[>] (0:ℝ), |h^4*V+h^6*W|≤(A+B+L)*h^7 := by
    filter_upwards [ha,hb,hvan,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with h hsol herr hvan hpos hsmall
    have hh : 0< h := hpos
    let p := responsePolynomial η a b c d h
    let t := h/2-h^3/12
    let z := Real.log (Real.cosh h)/h
    have hterms : h^4*V+h^6*W=(p.eval t-p.eval z)+p.eval z-h^8*r h := by
      rw [sub_add_cancel]; dsimp only [p,t,V,W]; rw [he]; ring
    have hlr : |r h|≤ L := hL h ⟨hh.le,hsmall.le⟩
    have rem : |h^8*r h|≤ L*h^7 := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hh.le 8),mul_comm]
      exact mul_le_mul hlr (pow_le_pow_of_le_one hh.le hsmall.le (by decide : 7≤8)) (pow_nonneg hh.le _) ((abs_nonneg _).trans hlr)
    rw [hterms]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    change _≤_
    have hv := add_le_add (add_le_add herr (hsol hvan)) rem
    exact hv.trans_eq (by ring)
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bound
  have hcs := horner_coefficients_zero ([0,0,0,0,V,0,W] : List ℝ) (M := A+B+L) hδ (by
    intro h hh hd
    have hbound := hb (show h ∈ Ioo 0 δ from ⟨hh,hd⟩)
    change |h^4*V+h^6*W|≤(A+B+L)*h^7 at hbound
    change |horner [0,0,0,0,V,0,W] h|≤(A+B+L)*h^7
    rwa [show horner [0,0,0,0,V,0,W] h=h^4*V+h^6*W by simp only [horner,smul_eq_mul]; ring])
  exact ⟨hcs V (by simp),hcs W (by simp)⟩

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

def tiltRate (κ : ℝ) := 21*κ^2+42*κ+1

theorem oddTilt_rate_conditions {W : Set ℝ} {f : ℝ → ℝ} {η κ p : ℝ} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) (hp : p ∈ W)
    (hv : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt κ f p)) :
    (η-2*κ-2)*iteratedDeriv 1 f p=0 ∧
    (η=2*κ+2 → iteratedDeriv 3 f p=tiltRate κ*iteratedDeriv 1 f p) := by
  obtain ⟨h₄,h₆⟩ := vanishing_response_coefficients (oddTilt_coefficients hW hf hp κ) hv
  rw [fourth_eq] at h₄
  rw [sixth_eq] at h₆
  refine ⟨by linarith only [h₄],?_⟩
  rintro rfl
  unfold tiltRate
  linarith only [h₆]

theorem oddTilt_differential_equation {W : Set ℝ} {f : ℝ → ℝ} {η κ : ℝ} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hv : ∀ p ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt κ f p)) :
    ∀ p ∈ W, iteratedDeriv 3 f p=tiltRate κ*iteratedDeriv 1 f p := by
  have hr (p : ℝ) (hp : p ∈ W) := oddTilt_rate_conditions hW hf hp (hv p hp)
  by_cases hη : η=2*κ+2
  · exact fun p hp ↦ (hr p hp).2 hη
  have hn : η-2*κ-2≠0 := fun hz ↦ hη (by linarith)
  have hd (q : ℝ) (hq : q ∈ W) : deriv f q=0 := by
    simpa only [iteratedDeriv_one] using (mul_eq_zero.mp (hr q hq).1).resolve_left hn
  intro p hp
  have he : deriv f =ᶠ[𝓝 p] (fun _ ↦ (0:ℝ)) := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono (fun q hq ↦ hd q hq)
  change iteratedDeriv (2+1) f p=_
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq 2,iteratedDeriv_one,hd p hp,mul_zero]
  simp

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contDiffOn_cubic_entry {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (u v w : (Space d)) :
    ContDiffOn ℝ ∞ (fun p ↦ ⟪K (C p) u v,w⟫_ℝ) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) W := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hc
  exact ((hi.clm_apply contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint Quartic
variable {d : ℕ}

def entryFunctional (x y z : (Space d)) : Cubic d →L[ℝ] ℝ :=
  (innerSL ℝ z).comp ((ContinuousLinearMap.apply ℝ (Space d) y).comp
    ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) x).comp (cubicSubspace d).subtypeL))

theorem entryFunctional_eq (x y z : (Space d)) (A : Cubic d) : entryFunctional x y z A=cubicEntry A x y z := by
  change ⟪z,K A x y⟫_ℝ =⟪K A x y,z⟫_ℝ
  exact real_inner_comm _ _

theorem cubic_zero_of_frame {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d)) {A : Cubic d}
    (h : ∀ i j k, entryFunctional (B i) (B j) (B k) A=0) : A=0 := by
  have he (i : ι) : A.val (B i)=0 := operator_zero_of_entries B (fun k j ↦ h i j k)
  apply Subtype.ext
  ext x : 1
  change A.val x=0
  rw [← B.sum_repr' x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,he]
  ext v : 1
  change ⟪B i,x⟫_ℝ • (0:(Space d))=0
  exact smul_zero _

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

theorem jet (A : LineChart E V) (n : ℕ) : Represented A (fun C x ↦ iteratedFDeriv ℝ n C x) := by
  induction n with
  | zero =>
    exact ⟨(ClearedExpression.field A).linear (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
    exact ⟨ih.some.derivative.linear (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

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

end Represented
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

end PolynomialGerm
end EuclideanMidpointRigidity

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

theorem inactive_slope {S : LiftedSection d} (H : HorizontalPatch S) {p : (Space d)} (hp : p ∈ S.domain) (v : (Space d)) :
    fderiv ℝ S.field p (fderiv ℝ S.axis p v)=0 := by
  exact H.firstJet v p hp


end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def Resonant (b : ℝ) := b= -1/2 ∨ b=1/5

structure FrozenPair (c : Cubic d) (u : Space d) where
  jet : (Space d) → (Space d) →L[ℝ] (Cubic d)
  exchange : ∀ a l, jet a l=jet l a
  quartic : ∀ a v, obstruction c (jet a) v=0
  doubleAxis : ∀ a l, K (jet a l) u u=0
  support : ∀ {l : (Space d)} {b : ℝ}, K c u l=b • l → ¬ Resonant b → ∀ a, jet a l=0

namespace FrozenPair
variable {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

def axial (a l x y : (Space d)) := entry (P.jet a) u l x y

theorem swap_source (a l x y : (Space d)) : P.axial a l x y=P.axial l a x y := by
  unfold axial entry; rw [P.exchange a l]

theorem swap_target (a l x y : (Space d)) : P.axial a l x y=P.axial a l y x := entry_swap _ _ _ _ _

theorem axis_zero (hu : K c u u=u) (a : (Space d)) : P.jet a u=0 :=
  P.support (b := 1) (by simpa only [one_smul] using hu) (by norm_num [Resonant]) a

private theorem axis_sum (F : SliceFrame c u) (hu : K c u u=u) (a x y z : (Space d)) :
    P.axial a x y z+P.axial a y x z+P.axial a z x y=0 := by
  let A := entryForm (P.jet a) u
  have h (v : (Space d)) : A v v v=0 := (diagonal_identities F (P.quartic a) hu (P.doubleAxis a) (P.axis_zero hu a) v).1
  have hs (i j k : (Space d)) : A i j k=A i k j := entry_swap _ _ _ _ _
  have h₁ := h (x+y+z)
  have h₂ := h (x+y)
  have h₃ := h (x+z)
  have h₄ := h (y+z)
  change A x y z+A y x z+A z x y=0
  simp only [map_add,LinearMap.add_apply,hs] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,h x,h y,h z]

theorem opposite (F : SliceFrame c u) (hu : K c u u=u) (a b i j : (Space d)) :
    P.axial a b i j=P.axial i j a b := by
  have h₁ := P.axis_sum F hu a b i j
  have h₂ := P.axis_sum F hu b a i j
  have h₃ := P.axis_sum F hu i j a b
  have h₄ := P.axis_sum F hu j i a b
  simp only [swap_source,swap_target] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

private theorem eigen_pair (hu : K c u u=u) (l : (Space d)) {x y z : (Space d)} {a b s : ℝ}
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) :
    (4*s+20*a-8*b-4)*P.axial l x y z+(4*s+20*b-8*a-4)*P.axial l y x z=0 := by
  let J := P.jet l
  have h := row211_zero (P.quartic l) z u x y
  have ht (v : (Space d)) : ⟪K c u v,z⟫_ℝ =s*⟪v,z⟫_ℝ := by rw [K_selfAdjoint,hz,real_inner_smul_right]
  have hK (x y : (Space d)) : K (0:(Cubic d)) x y=0 := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  simp only [row211,term,K_symm c x u,K_symm c y u,hu,hx,hy,ht,map_smul,K_smul_coeff,K_smul_right,
    P.axis_zero hu,P.doubleAxis,hK,h₀,K_symm (P.jet l x) y u,K_symm (P.jet l y) x u,
    inner_zero_left,real_inner_smul_left,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at h
  dsimp only [axial,entry]
  linarith only [h]

theorem axial_eigen_zero (F : SliceFrame c u) (hu : K c u u=u) (l : (Space d))
    {x y z : (Space d)} {a b s : ℝ} (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) :
    P.axial l x y z=0 := by
  by_cases ha : Resonant a
  · by_cases hb : Resonant b
    · by_cases ht : Resonant s
      · have h₁ := P.eigen_pair hu l hx hy hz
        have h₂ := P.eigen_pair hu l hy hz hx
        have h₃ := P.eigen_pair hu l hz hx hy
        rw [P.swap_target l y z x,P.swap_target l z y x] at h₂
        rw [P.swap_target l x z y] at h₃
        rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases ht with ht|ht <;>
          rw [ha,hb,ht] at h₁ h₂ h₃ <;> linarith only [h₁,h₂,h₃]
      · rw [P.opposite F hu]
        simp [axial,entry,P.support hz ht,K]
    · rw [P.opposite F hu,P.swap_source y z]
      simp [axial,entry,P.support hy hb,K]
  · simp [axial,entry,P.support hx ha,K]

theorem axial_zero (F : SliceFrame c u) (hu : K c u u=u) (l a x : (Space d)) : K (P.jet l a) u x=0 := by
  let A := entryForm (P.jet l) u
  have h : A=0 := by
    apply F.basis.toBasis.ext; intro i
    apply F.basis.toBasis.ext; intro j
    apply F.basis.toBasis.ext; intro k
    exact P.axial_eigen_zero F hu l (F.eigen i) (F.eigen j) (F.eigen k)
  apply ext_inner_right ℝ
  intro y
  rw [inner_zero_left]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) x) y

end FrozenPair
end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem directions.two {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set X} {f : X → Y} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {p : X} (hp : p ∈ W) (w v : X) (xs : List X) :
    directions f (w::v::xs) p=fderiv ℝ (fderiv ℝ (directions f xs)) p w v := by
  let L := ContinuousLinearMap.apply ℝ Y v
  have hg := (directions.smooth hW hf xs).contDiffAt (hW.mem_nhds hp)
  have hd := L.hasFDerivAt.comp p ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv w

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem inactive_one : InactiveThrough S 1 := by
  intro xs hx q hq
  rcases xs with _|⟨v,xs⟩
  · exact H.rawAxial _ hq
  · have h₀ : xs=[] := List.length_eq_zero_iff.mp (by simpa using hx)
    subst xs; exact H.firstJet v q hq

private theorem smooth_transport (S : LiftedSection d) (w : (Space d)) :
    ContDiffOn ℝ ∞ (fun q ↦ Horizontal.transport (S.field q) (S.axis q) (S.a q) w) S.domain := by
  let L : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hK {v : (Space d) → (Space d)} (hv : ContDiffOn ℝ ∞ v S.domain) :
      ContDiffOn ℝ ∞ (fun q ↦ K (S.field q) (S.axis q) (v q)) S.domain :=
    by
      have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) L
      have hs := ContDiff.comp_contDiffOn («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hi S.smooth
      exact (hs.clm_apply S.smoothAxis).clm_apply hv
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have hv : ContDiffOn ℝ ∞ (fun q ↦ Horizontal.doubleShift (S.field q) (S.axis q) (S.a q) w) S.domain :=
    ((contDiffOn_const (c := (2:ℝ))).smul (hK contDiffOn_const)).add (ha.smul contDiffOn_const)
  exact ((contDiffOn_const (c := (10:ℝ))).smul (hK hv)).sub (((contDiffOn_const (c := (2:ℝ))).mul ha).smul hv)

private theorem differentiated_slope {S : LiftedSection d} (J : (Space d) →L[ℝ] (Cubic d)) (xs : List (Space d)) {p : (Space d)}
    (hp : p ∈ S.domain) (v : (Space d)) :
    directions (fun y ↦ J.comp (fderiv ℝ S.axis y)) xs p v=J (directions S.axis (xs++[v]) p) := by
  let A := fun y ↦ J.comp (fderiv ℝ S.axis y)
  have hA : ContDiffOn ℝ ∞ A S.domain := contDiffOn_const.clm_comp (S.smoothAxis.fderiv_of_isOpen S.isOpen (by simp))
  let L := ContinuousLinearMap.apply ℝ (Cubic d) v
  have h₁ := directions.linear_map S.isOpen hA L xs hp
  have h₂ := directions.linear_map S.isOpen (directions.smooth S.isOpen S.smoothAxis [v]) J xs hp
  rw [directions.append]
  exact h₁.symm.trans h₂

include H in
theorem osculating_support {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d))
    (hI : InactiveThrough S xs.length) {v : (Space d)} {b : ℝ}
    (he : K (S.field p) (S.idempotent p) v=b • v) (hn : ¬ FixedAxis.Resonant b) :
    fderiv ℝ S.field p (directions S.axis (xs++[v]) p)=0 := by
  let J := fderiv ℝ S.field p
  let A := fun y ↦ J.comp (fderiv ℝ S.axis y)
  let V := fun y ↦ Horizontal.transport (S.field y) (S.axis y) (S.a y) v
  have hA : ContDiffOn ℝ ∞ A S.domain := contDiffOn_const.clm_comp (S.smoothAxis.fderiv_of_isOpen S.isOpen (by simp))
  have hl (ys : List (Space d)) (hy : ys.length< xs.length) : directions A ys p=0 := by
    ext w : 1
    rw [differentiated_slope J ys hp w]
    exact hI _ (by simpa using hy) p hp
  have hz : (fun y ↦ A y (V y)) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
    (show ∀ᶠ y in 𝓝 p, y ∈ S.domain from S.isOpen.mem_nhds hp).mono fun y hy ↦ by
      change J (fderiv ℝ S.axis y (V y))=0
      rw [show fderiv ℝ S.axis y (V y)=0 from H.horizontal y hy v,map_zero]
  have hh := directions.leading_apply S.isOpen hp xs hA (smooth_transport S v) hl
  rw [(directions.congr_germ hz xs).eq_of_nhds,directions.zero] at hh
  have ha : 0< S.a p := S.positive p hp
  have he' : K (S.field p) (S.axis p) v=(S.a p*b) • v := by
    rw [LiftedSection.idempotent,K_smul_left] at he
    have h := congrArg (fun z : (Space d) ↦ S.a p • z) he
    simpa only [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] using h
  have hs : (2*(S.a p*b)+S.a p)*(10*(S.a p*b)-2*S.a p)≠0 := by
    have hb₁ : 2*b+1≠0 := fun h ↦ hn (Or.inl (by linarith))
    have hb₂ : 10*b-2≠0 := fun h ↦ hn (Or.inr (by linarith))
    have h := mul_ne_zero (mul_ne_zero ha.ne' hb₁) (mul_ne_zero ha.ne' hb₂)
    convert h using 1 <;> ring
  change 0=directions A xs p (Horizontal.transport (S.field p) (S.axis p) (S.a p) v) at hh
  rw [Horizontal.transport_eigen he',map_smul] at hh
  exact (differentiated_slope J xs hp v).symm.trans ((smul_eq_zero.mp hh.symm).resolve_left hs)

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis.FrozenPair
open Quartic
variable {d : ℕ} {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

def component (a l x y z : (Space d)) := jetEntry (P.jet a) l x y z

theorem swap_pair (a l x y z : (Space d)) : P.component a l x y z=P.component l a x y z := by
  dsimp only [component,jetEntry]; rw [P.exchange a l]

theorem swap_inner₁ (a l x y z : (Space d)) : P.component a l x y z=P.component a l y x z := jetEntry_swap₁ _ _ _ _ _
theorem swap_inner₂ (a l x y z : (Space d)) : P.component a l x y z=P.component a l x z y := jetEntry_swap₂ _ _ _ _ _

theorem killing (F : SliceFrame c u) (hu : K c u u=u) (l w : (Space d)) : directionProfile w (P.jet l w)=0 :=
  killing_of_slice_kernel F (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l)
    (fun x hx ↦ P.support (b := 0) (by simpa only [zero_smul] using hx) (by norm_num [Resonant]) l) w

theorem vertex_sum (F : SliceFrame c u) (hu : K c u u=u) (l x y z w : (Space d)) :
    P.component l x y z w+P.component l y x z w+P.component l z x y w+P.component l w x y z=0 :=
  symJet_of_killing (P.killing F hu l) x y z w

private theorem source_weight (F : SliceFrame c u) (hu : K c u u=u) (l : (Space d))
    {x y z w : (Space d)} {a b s t : ℝ}
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) (hw : K c u w=t • w)
    (hn : P.component l x y z w≠0) : a+b+s+t=5*a := by
  let X := P.component l x y z w
  let Y := P.component l y x z w
  let Z := P.component l z x y w
  let V := P.component l w x y z
  have h₀ : X+Y+Z+V=0 := P.vertex_sum F hu l x y z w
  have hW : a*X+b*Y+s*Z+t*V=0 := by
    have h := symJet_of_killing (J := (P.jet l).comp (c.val u))
      (weighted_killing (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l)) x y z w
    change jetEntry (P.jet l) (K c u x) y z w+jetEntry (P.jet l) (K c u y) x z w+
      jetEntry (P.jet l) (K c u z) x y w+jetEntry (P.jet l) (K c u w) x y z=0 at h
    rw [hx,hy,hz,hw] at h
    simpa only [X,Y,Z,V,component,jetEntry,cubicEntry,map_smul,K_smul_coeff,real_inner_smul_left] using h
  have hr : mixedWeight b s t a Y Z V=0 := by
    simpa only [Y,Z,V,component,jetEntry_swap₁,jetEntry_swap₂] using
      eigen_mixed (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l) hy hz hw hx
  have hprod : (a+b+s+t-5*a)*X=0 := by
    dsimp only [mixedWeight] at hr
    linear_combination (hr-(12*a-8*(a+b+s+t))*h₀-28*hW)/8
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hn)

theorem pair_weights (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hn : P.component l x y z w≠0) : Resonant b ∧ a=b ∧ s+t+h=4*b := by
  have ht := P.source_weight F hu l hx hy hz hw hn
  have ht' := P.source_weight F hu x hl hy hz hw (by rwa [P.swap_pair x l])
  have hb : Resonant b := by
    by_contra hh
    exact hn (by simp [component,jetEntry,cubicEntry,P.support hx hh,K])
  exact ⟨hb,by linarith only [ht,ht'],by linarith only [ht]⟩

end EuclideanMidpointRigidity.FixedAxis.FrozenPair

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.FixedAxis.FrozenPair
variable {d : ℕ} {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

private theorem different_sources (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hab : a≠b) : P.component l x y z w=0 := by
  by_contra hn
  exact hab (P.pair_weights F hu hl hx hy hz hw hn).2.1

private theorem two_different_targets (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {b s t h : ℝ}
    (hl : K c u l=b • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hzt : b≠t) (hwt : b≠h) : P.component l x y z w=0 := by
  have h₁ := P.vertex_sum F hu l x y z w
  rw [P.different_sources F hu hl hz hx hy hw hzt,P.different_sources F hu hl hw hx hy hz hwt,add_zero,add_zero] at h₁
  by_cases hs : b=s
  · subst s
    have h₂ := P.vertex_sum F hu x l y z w
    have h₃ := P.vertex_sum F hu y l x z w
    rw [P.different_sources F hu hx hz hl hy hw hzt,P.different_sources F hu hx hw hl hy hz hwt,
      add_zero,add_zero,P.swap_pair x l] at h₂
    rw [P.different_sources F hu hy hz hl hx hw hzt,P.different_sources F hu hy hw hl hx hz hwt,
      add_zero,add_zero,P.swap_pair y l,P.swap_pair y x] at h₃
    linarith only [h₁,h₂,h₃]
  · simpa only [P.different_sources F hu hl hy hx hz hw hs,add_zero] using h₁

theorem classification (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hn : P.component l x y z w≠0) :
    Resonant b ∧ a=b ∧ ((s=b ∧ t=b ∧ h=2*b) ∨ (s=b ∧ h=b ∧ t=2*b) ∨ (t=b ∧ h=b ∧ s=2*b)) := by
  obtain ⟨hr,rfl,hsum⟩ := P.pair_weights F hu hl hx hy hz hw hn
  refine ⟨hr,rfl,?_⟩
  by_cases hs : s=a
  · by_cases ht : t=a
    · exact Or.inl ⟨hs,ht,by linarith only [hs,ht,hsum]⟩
    · by_cases hh : h=a
      · exact Or.inr (Or.inl ⟨hs,hh,by linarith only [hs,hh,hsum]⟩)
      · exact False.elim (hn (P.two_different_targets F hu hl hx hy hz hw (Ne.symm ht) (Ne.symm hh)))
  · by_cases ht : t=a
    · by_cases hh : h=a
      · exact Or.inr (Or.inr ⟨ht,hh,by linarith only [ht,hh,hsum]⟩)
      · have h₀ := P.two_different_targets F hu hl hx hz hy hw (Ne.symm hs) (Ne.symm hh)
        exact False.elim (hn ((P.swap_inner₁ l x y z w).trans h₀))
    · have h₀ := P.two_different_targets F hu hl hx hw hy hz (Ne.symm hs) (Ne.symm ht)
      exact False.elim (hn (((P.swap_inner₂ l x y z w).trans (P.swap_inner₁ l x y w z)).trans h₀))

end EuclideanMidpointRigidity.FixedAxis.FrozenPair

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem inactive_exchange {W : Set (Space d)} {C : (Space d) → (Cubic d)} {b : (Space d) → (Space d)} (hW : IsOpen W)
    (hC : ContDiffOn ℝ ∞ C W) (hb : ContDiffOn ℝ ∞ b W) (hI : ∀ q ∈ W, fderiv ℝ C q (b q)=0)
    {p : (Space d)} (hp : p ∈ W) :
    fderiv ℝ (fderiv ℝ C) p (b p)= -(fderiv ℝ C p).comp (fderiv ℝ b p) := by
  let J := fderiv ℝ C
  have hc := hC.contDiffAt (hW.mem_nhds hp)
  have hJ : DifferentiableAt ℝ J p := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : (fun y ↦ J y (b y)) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
    (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono hI
  have hz : fderiv ℝ (fun y ↦ J y (b y)) p=0 := hg.fderiv_eq.trans (hasFDerivAt_const (0:(Cubic d)) p).fderiv
  ext v : 1
  have h := directions.directional_apply hJ ((hb.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) v
  rw [directional,hz,zero_apply] at h
  change 0=(fderiv ℝ J p v) (b p)+J p (fderiv ℝ b p v) at h
  rw [(hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) (b p) v]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem inactive_quartic {W : Set (Space d)} {C : (Space d) → (Cubic d)} {b : (Space d) → (Space d)} (hW : IsOpen W)
    (hC : ContDiffOn ℝ ∞ C W) (hb : ContDiffOn ℝ ∞ b W) (hQ : QuarticOn W C)
    (hI : ∀ q ∈ W, fderiv ℝ C q (b q)=0) {p : (Space d)} (hp : p ∈ W) (v : (Space d)) :
    obstruction (C p) ((fderiv ℝ C p).comp (fderiv ℝ b p)) v=0 := by
  have hh := prolongation_of_quartic hW (hC.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) hQ hp (b p) v
  rw [inactive_exchange hW hC hb hI hp,hI p hp] at hh
  have hz (J : (Space d) →L[ℝ] (Cubic d)) : obstruction (0:(Cubic d)) J v=0 := by simp [obstruction,K]
  have hn (J : (Space d) →L[ℝ] (Cubic d)) : obstruction (C p) (-J) v= -obstruction (C p) J v := by
    simp only [obstruction,neg_apply,K_neg_coeff,K_neg_right]; module
  simpa only [hz,hn,add_zero,neg_eq_zero] using hh

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

def higherJet (S : LiftedSection d) (p : (Space d)) (xs : List (Space d)) (a : (Space d)) : (Space d) →L[ℝ] (Cubic d) :=
  (fderiv ℝ S.field p).comp (fderiv ℝ (fderiv ℝ (directions S.axis xs)) p a)

theorem higherJet_apply {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) (a l : (Space d)) :
    higherJet S p xs a l=fderiv ℝ S.field p (directions S.axis (a::l::xs) p) := by
  rw [directions.two S.isOpen S.smoothAxis hp]; rfl

include H in
def freeze {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) (hI : InactiveThrough S (xs.length+1)) :
    FixedAxis.FrozenPair (S.field p) (S.idempotent p) where
  jet := higherJet S p xs
  exchange a l := by
    rw [higherJet_apply hp,higherJet_apply hp,directions.perm S.isOpen S.smoothAxis (List.Perm.swap l a xs) hp]
  quartic a v := by
    let g := directions S.axis xs
    let b := directional g a
    have hb : ContDiffOn ℝ ∞ b S.domain := directions.smooth S.isOpen S.smoothAxis (a::xs)
    have hi (q : (Space d)) (hq : q ∈ S.domain) : fderiv ℝ S.field q (b q)=0 := hI (a::xs) (by simp) q hq
    have eqn : (fderiv ℝ S.field p).comp (fderiv ℝ b p)=higherJet S p xs a := by
      ext v : 1
      rw [higherJet_apply hp]
      change fderiv ℝ S.field p (directions S.axis (v::a::xs) p)=_
      rw [directions.perm S.isOpen S.smoothAxis (List.Perm.swap a v xs) hp]
    rw [← eqn]; exact inactive_quartic S.isOpen S.smooth hb S.equations.quartic hi hp v
  doubleAxis a l := by
    rw [higherJet_apply hp,LiftedSection.idempotent,K_smul_left,K_smul_right,(S.weighted_ruling hp H.maximizes).1,smul_zero,smul_zero]
  support := by
    intro l b he hn a
    rw [higherJet_apply hp]
    have hperm : (l::xs).Perm (xs++[l]) := by
      simpa only [List.append_nil] using (List.perm_middle (a := l) (l₁ := xs) (l₂ := [])).symm
    rw [directions.perm S.isOpen S.smoothAxis (hperm.cons a) hp]
    exact H.osculating_support hp (a::xs) hI he hn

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
local instance (n : ℕ) : AddMonoid (Cubic n) := (cubicNormedAddCommGroup n).toAddCommGroup.toAddCommMonoid.toAddMonoid

include H in
set_option synthInstance.maxHeartbeats 140000 in
theorem derivative_under_shear {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : (Space d) → Y}
    {x : (Space d)} (hx : x ∈ S.domain) (t : ℝ) (hf : DifferentiableAt ℝ f (position S t x))
    (he : f =ᶠ[𝓝 x] f ∘ position S t) (v : (Space d)) :
    fderiv ℝ f (position S t x) v=fderiv ℝ f x (v-t • fderiv ℝ S.axis x v) := by
  have hd := hf.hasFDerivAt.comp x (JacobianPencil.hasFDerivAt_chart S.isOpen S.smoothAxis hx t)
  have hh := DFunLike.congr_fun (he.fderiv_eq.trans hd.fderiv) (((ContinuousLinearMap.id ℝ (Space d))-t • fderiv ℝ S.axis x) v)
  change fderiv ℝ f x (v-t • fderiv ℝ S.axis x v)=fderiv ℝ f (position S t x) (((ContinuousLinearMap.id ℝ (Space d))+t • fderiv ℝ S.axis x) (((ContinuousLinearMap.id ℝ (Space d))-t • fderiv ℝ S.axis x) v)) at hh
  rwa [H.cancel_shear hx t v,eq_comm] at hh

set_option synthInstance.maxHeartbeats 140000 in
structure FirstJetStrip (S : LiftedSection d) (U : Set (Space d)) (r : ℝ) : Prop where
  isOpen : IsOpen U
  positive : 0< r
  inside : U ⊆ S.domain
  maps : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, position S t y ∈ S.domain
  axis : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, S.axis (position S t y)=S.axis y
  amplitude : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, S.a (position S t y)=S.a y
  slice : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, S.axisSlice (position S t y)=S.axisSlice y
  axisJet : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, fderiv ℝ S.axis (position S t y)=fderiv ℝ S.axis y
  fieldJet : ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r, fderiv ℝ S.field (position S t y)=fderiv ℝ S.field y

include H in
set_option synthInstance.maxHeartbeats 140000 in
theorem first_jet_strip {p : (Space d)} (hp : p ∈ S.domain) :
    ∃ (U : Set (Space d)) (r : ℝ), p ∈ U ∧ FirstJetStrip S U r := by
  obtain ⟨U,r,hU,hpU,hr,hC⟩ := H.invariant_strip hp
  obtain ⟨V,s,hV,hpV,hs,hE⟩ := S.local_straight_rulings hp H.maximizes
  let W := U ∩ V
  let a := min r s
  have hW : IsOpen W := hU.inter hV
  have ha : 0< a := lt_min hr hs
  have h₁ {t : ℝ} (ht : t ∈ ball 0 a) : t ∈ ball 0 r := ball_subset_ball (min_le_left _ _) ht
  have h₂ {t : ℝ} (ht : t ∈ ball 0 a) : t ∈ ball 0 s := ball_subset_ball (min_le_right _ _) ht
  have hi {y : (Space d)} (hy : y ∈ W) : y ∈ S.domain := by
    have h := (hC y hy.1 0 (mem_ball_self hr)).1
    simpa only [position,zero_smul,add_zero] using h
  refine ⟨W,a,⟨hpU,hpV⟩,⟨hW,ha,fun _ hy ↦ hi hy,fun y hy t ht ↦ (hC y hy.1 t (h₁ ht)).1,
    fun y hy t ht ↦ (hE y hy.2 t (h₂ ht)).2.1,fun y hy t ht ↦ (hE y hy.2 t (h₂ ht)).2.2.2,
    fun y hy t ht ↦ (hE y hy.2 t (h₂ ht)).2.2.1,?_,?_⟩⟩
  · intro y hy t ht
    have he : S.axis =ᶠ[𝓝 y] S.axis ∘ position S t := (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy).mono
      fun z hz ↦ (hE z hz.2 t (h₂ ht)).2.1.symm
    ext v : 1
    rw [H.derivative_under_shear (hi hy) t ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds (hC y hy.1 t (h₁ ht)).1)).differentiableAt (by simp)) he,
      map_sub,map_smul,H.square_zero (hi hy),smul_zero,sub_zero]
  · intro y hy t ht
    have he : S.field =ᶠ[𝓝 y] S.field ∘ position S t := (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy).mono
      fun z hz ↦ (hC z hz.1 t (h₁ ht)).2.symm
    ext v : 1
    rw [H.derivative_under_shear (hi hy) t ((S.smooth.contDiffAt (S.isOpen.mem_nhds (hC y hy.1 t (h₁ ht)).1)).differentiableAt (by simp)) he,
      map_sub,map_smul,H.inactive_slope (hi hy),smul_zero,sub_zero]

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private theorem rate_along {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set (Space d)} {f : (Space d) → Y}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {p : (Space d)} (hp : p ∈ W) (v : (Space d)) :
    HasDerivAt (f ∘ displacementLine p v) (directional f v p) 0 :=
  differentiableAlongLine ((hf.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) v

theorem second_axial_zero {W : Set (Space d)} {D : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hW : IsOpen W)
    (hD : ContDiffOn ℝ ∞ D W) (he : ContDiffOn ℝ ∞ e W) (hpos : ∀ q ∈ W, K (D q) (e q) (e q)=0)
    {p : (Space d)} (hp : p ∈ W) (h₀ : D p=0) (h₁ : ∀ v w, K (directions D [v] p) (e p) w=0) (l w : (Space d)) :
    K (directions D [l,w] p) (e p) (e p)=0 := by
  have hsrc (q : (Space d)) (hq : q ∈ W) :
      K (directional D w q) (e q) (e q)+K (D q) (directional e w q) (e q)+
        K (D q) (e q) (directional e w q)=0 := by
    have dc := rate_along hW hD hq w
    have de := rate_along hW he hq w
    have h := hasDerivAt_K dc de de
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), displacementLine q w t ∈ W :=
      (hasDerivAt_displacementLine q w).continuousAt (by rw [displacementLine_zero]; exact hW.mem_nhds hq)
    have hz := (hasDerivAt_const (0:ℝ) (0:(Space d))).congr_of_eventuallyEq (hn.mono fun t ht ↦ hpos _ ht)
    simpa only [Function.comp_apply,displacementLine_zero] using h.unique hz
  let γ := displacementLine p l
  have dc := rate_along hW hD hp l
  have de := rate_along hW he hp l
  have dJ := rate_along hW (directions.smooth hW hD [w]) hp l
  have dA := rate_along hW (directions.smooth hW he [w]) hp l
  have h := ((hasDerivAt_K dJ de de).fun_add (hasDerivAt_K dc dA de)).fun_add (hasDerivAt_K dc de dA)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ W :=
    (hasDerivAt_displacementLine p l).continuousAt (by rw [displacementLine_zero]; exact hW.mem_nhds hp)
  have hz := (hasDerivAt_const (0:ℝ) (0:(Space d))).congr_of_eventuallyEq (hn.mono fun t ht ↦ hsrc (γ t) ht)
  have hh := h.unique hz
  simp only [Function.comp_apply,displacementLine_zero] at hh
  have hr (v z : (Space d)) : K (directions D [v] p) z (e p)=0 := (K_symm _ _ _).trans (h₁ v z)
  have hK (a b : (Space d)) : K (0:(Cubic d)) a b=0 := rfl
  change K (directions D [l,w] p) (e p) (e p)+K (directions D [w] p) (directional e l p) (e p)+
    K (directions D [w] p) (e p) (directional e l p)+
    (K (directions D [l] p) (directional e w p) (e p)+K (D p) (directions e [l,w] p) (e p)+K (D p) (directional e w p) (directional e l p))+
    (K (directions D [l] p) (e p) (directional e w p)+K (D p) (directional e l p) (directional e w p)+K (D p) (e p) (directions e [l,w] p))=0 at hh
  simpa only [hr,h₁,h₀,hK,add_zero,zero_add] using hh

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

private theorem translation_derivative {q : (Space d)} (hq : q ∈ S.domain) (b w : (Space d)) :
    directional (directional S.field b) w q=fderiv ℝ (fderiv ℝ S.field) q w b :=
  directions.two S.isOpen S.smooth hq w b []

include H in
theorem translated_curvature {p : (Space d)} (hp : p ∈ S.domain) (l w : (Space d)) :
    directional (directional S.field (fderiv ℝ S.axis p l)) w p= -(H.freeze hp [] H.inactive_one).jet l w := by
  let b := directional S.axis l
  have hb : ContDiffOn ℝ ∞ b S.domain := directions.smooth S.isOpen S.smoothAxis [l]
  have hh := DFunLike.congr_fun (inactive_exchange S.isOpen S.smooth hb (fun q hq ↦ H.inactive_slope hq l) hp) w
  change fderiv ℝ (fderiv ℝ S.field) p (b p) w= -fderiv ℝ S.field p (directional b w p) at hh
  rw [translation_derivative hp]
  change fderiv ℝ (fderiv ℝ S.field) p w (b p)=_
  rw [((S.smooth.contDiffAt (S.isOpen.mem_nhds hp)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) w (b p)]
  change fderiv ℝ (fderiv ℝ S.field) p (b p) w= -higherJet S p [] l w
  rw [hh,higherJet_apply hp,directions.perm S.isOpen S.smoothAxis (List.Perm.swap w l []) hp]
  rfl

include H in
theorem flat_at_slope {p : (Space d)} (hp : p ∈ S.domain) (l : (Space d)) :
    FlatAxialForce (directional S.field (fderiv ℝ S.axis p l)) p (S.idempotent p) := by
  let b := fderiv ℝ S.axis p l
  let D := directional S.field b
  let P := H.freeze hp [] H.inactive_one
  let F := (S.idempotent_frame hp (H.maximizes p hp)).some
  have hf (v w : (Space d)) : K (directions D [v] p) (S.idempotent p) w=0 := by
    change K (directional (directional S.field (fderiv ℝ S.axis p l)) v p) (S.idempotent p) w=0
    rw [H.translated_curvature hp,K_neg_coeff,P.axial_zero F (S.idempotent_square hp),neg_zero]
  have hD : ContDiffOn ℝ ∞ D S.domain := directions.smooth S.isOpen S.smooth [b]
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have he : ContDiffOn ℝ ∞ S.idempotent S.domain := (ha.inv (fun q hq ↦ (S.positive q hq).ne')).smul S.smoothAxis
  have hpos (q : (Space d)) (hq : q ∈ S.domain) : K (D q) (S.idempotent q) (S.idempotent q)=0 := by
    change K (fderiv ℝ S.field q b) _ _=0
    rw [LiftedSection.idempotent,K_smul_left,K_smul_right,(S.weighted_ruling hq H.maximizes).1 b,smul_zero,smul_zero]
  have h₀ : D p=0 := H.inactive_slope hp l
  exact ⟨h₀,hf,second_axial_zero S.isOpen hD he hpos hp h₀ hf⟩

include H in
theorem constant_translated_jet {p : (Space d)} {U : Set (Space d)} {r : ℝ} (R : FirstJetStrip S U r) (hp : p ∈ U)
    {t : ℝ} (ht : t ∈ ball 0 r) (l w : (Space d)) :
    let b := fderiv ℝ S.axis p l
    directional (directional S.field b) w (position S t p)=directional (directional S.field b) w p := by
  let b := fderiv ℝ S.axis p l
  let hpS := R.inside hp
  let J := fderiv ℝ S.field
  let A := fderiv ℝ S.axis p
  have he : J =ᶠ[𝓝 p] J ∘ position S t :=
    (show ∀ᶠ x in 𝓝 p, x ∈ U from R.isOpen.mem_nhds hp).mono fun x hx ↦ (R.fieldJet x hx t ht).symm
  have hJ : ContDiffOn ℝ ∞ J S.domain := S.smooth.fderiv_of_isOpen S.isOpen (by simp)
  have h := H.derivative_under_shear hpS t ((hJ.contDiffAt (S.isOpen.mem_nhds (R.maps p hp t ht))).differentiableAt (by simp)) he w
  have hs : K (S.field p) (S.idempotent p) (A w)=(1/2:ℝ) • A w :=
    (S.idempotent_slice p _).trans ((S.weighted_ruling hpS H.maximizes).2.1 w)
  let P := H.freeze hpS [] H.inactive_one
  have hz : fderiv ℝ J p (A w) b=0 := by
    rw [← translation_derivative hpS b (A w),H.translated_curvature hpS,P.support hs (by norm_num [FixedAxis.Resonant]),neg_zero]
  dsimp only
  rw [translation_derivative (R.maps p hp t ht),translation_derivative hpS]
  change fderiv ℝ J (position S t p) w b=fderiv ℝ J p w b
  rw [h,map_sub,map_smul,sub_apply,smul_apply,hz,smul_zero,sub_zero]

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology
namespace EuclideanMidpointRigidity
open Endpoint

def Endpoint.tiltAmplitude (k h s : ℝ) := Real.exp (k*s)-Real.cosh (k*h)
def Endpoint.tiltSlope (k s : ℝ) := k*Real.exp (k*s)

def Endpoint.signedProfile (k h : ℝ) (tilted reverse : Bool) : ChordProfile k :=
  if tilted then
    let sign : ℝ := if reverse then -1 else 1
    { value := fun s ↦ sign*tiltAmplitude k h s
      slope := fun s ↦ sign*tiltSlope k s
      first := fun s ↦ by
        convert (((exp_line_diff k s).sub_const (Real.cosh (k*h))).const_mul sign) using 1 <;> first | rfl | dsimp [tiltSlope]; ring
      second := fun s ↦ by
        convert (((exp_line_diff k s).const_mul k).const_mul sign) using 1 <;> first | rfl | dsimp [tiltSlope]; ring }
  else constantProfile k

theorem Endpoint.signedProfile_swap {d : ℕ} (k h : ℝ) (t : Bool) (v : Space d) :
    (signedProfile k h t true).ends h v=((signedProfile k h t false).ends h v).swap := by
  cases t
  · rfl
  · have he : Real.exp (k*(-h))+Real.exp (k*h)=2*Real.cosh (k*h) := by
      rw [Real.cosh_eq,mul_neg]; ring
    apply Prod.ext <;> dsimp [signedProfile,ChordProfile.ends,tiltAmplitude] <;> congr 1 <;> linarith only [he]

def TiltData.test (k n h : ℝ) (i j l : Bool) (A B : TiltData) (s : ℝ) :=
  A.reflect.profile (signedProfile k h i true) (signedProfile k h j true) (signedProfile n h l true) s-
    B.profile (signedProfile k h i false) (signedProfile k h j false) (signedProfile n h l false) s

def TiltData.combine (a b : ℝ) (X Y : TiltData) : TiltData :=
  ⟨a*X.q+b*Y.q,a*X.p₁+b*Y.p₁,a*X.p₂+b*Y.p₂,a*X.p₃+b*Y.p₃,
    a*X.r₁+b*Y.r₁,a*X.r₂+b*Y.r₂,a*X.r₃+b*Y.r₃⟩

theorem TiltData.test_combine (k n h : ℝ) (i j l : Bool) (a b : ℝ) (X Y U V : TiltData) (s : ℝ) :
    test k n h i j l (combine a b X Y) (combine a b U V) s=
      a*test k n h i j l X U s+b*test k n h i j l Y V s := by
  dsimp only [test,profile,eval,reflect,combine]; ring

def ThirdTiltLaws (W : Set ℝ) (k n : ℝ) (A : ℝ → TiltData) : Prop :=
  ∀ x ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j l : Bool, VanishingResponse k h
    (fun s ↦ TiltData.test k n h i j l (A (x-s)) (A (x+s)) s)

namespace ThirdTiltLaws

theorem shift {W V : Set ℝ} {k n t : ℝ} {A : ℝ → TiltData} (H : ThirdTiltLaws W k n A)
    (hV : ∀ x ∈ V, x+t ∈ W) : ThirdTiltLaws V k n (fun x ↦ A (x+t)) := by
  intro x hx
  filter_upwards [H _ (hV x hx)] with h hh
  intro i j l
  convert hh i j l using 2
  rename_i s
  rw [show x-s+t=x+t-s by ring,show x+s+t=x+t+s by ring]

theorem mono {W V : Set ℝ} {k n : ℝ} {A : ℝ → TiltData} (H : ThirdTiltLaws W k n A) (hV : V ⊆ W) :
    ThirdTiltLaws V k n A := fun x hx ↦ H x (hV hx)

theorem combine {W : Set ℝ} {k n : ℝ} {X Y : ℝ → TiltData} (H : ThirdTiltLaws W k n X)
    (J : ThirdTiltLaws W k n Y) (a b : ℝ) : ThirdTiltLaws W k n (fun x ↦ TiltData.combine a b (X x) (Y x)) := by
  intro x hx
  filter_upwards [H x hx,J x hx] with h hh hj
  intro i j l
  apply (((hh i j l).smul a).add ((hj i j l).smul b)).congr
  intro s _
  exact (TiltData.test_combine ..).symm

theorem small_segments {W : Set ℝ} (hW : IsOpen W) {x : ℝ} (hx : x ∈ W) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-h) h, x-s ∈ W ∧ x+s ∈ W := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h hh
  intro s hs
  have he := (abs_le.mpr hs).trans_lt hh
  constructor <;> apply hb <;> simpa [Real.dist_eq] using he

end ThirdTiltLaws
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity
open Endpoint
namespace ThirdTiltLaws

def singleSource (α h : ℝ) (Q P : ℝ → ℝ) (x s : ℝ) :=
  -tiltAmplitude α h s*(Q (x-s)+Q (x+s))+2*tiltSlope α s*(P (x-s)-P (x+s))

def SingleLaw (W : Set ℝ) (η α : ℝ) (Q P : ℝ → ℝ) : Prop :=
  ∀ x ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (singleSource α h Q P x)

theorem translation {W : Set ℝ} {k n : ℝ} {A : ℝ → TiltData} (H : ThirdTiltLaws W k n A) (x : ℝ) (hx : x ∈ W) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse k h (oddTilt 0 (fun t ↦ (A t).q) x) := by
  filter_upwards [H x hx] with h hh
  apply ((hh false false false).smul (-1)).congr
  intro s _
  simp [TiltData.test,TiltData.profile,TiltData.eval,TiltData.reflect,signedProfile,constantProfile,oddTilt]
  <;> ring

theorem singles {W : Set ℝ} {k n : ℝ} {A : ℝ → TiltData} (H : ThirdTiltLaws W k n A) :
    SingleLaw W k k (fun t ↦ (A t).q) (fun t ↦ (A t).p₁) ∧
    SingleLaw W k n (fun t ↦ (A t).q) (fun t ↦ (A t).p₃) := by
  constructor <;> intro x hx <;> filter_upwards [H x hx] with h hh
  · apply (hh true false false).congr
    intro s _
    simp [TiltData.test,TiltData.profile,TiltData.eval,TiltData.reflect,signedProfile,constantProfile,singleSource]
    <;> ring
  · apply (hh false false true).congr
    intro s _
    simp [TiltData.test,TiltData.profile,TiltData.eval,TiltData.reflect,signedProfile,constantProfile,singleSource]
    <;> ring

theorem mixed_source (k n h s : ℝ) (U V : TiltData) {p z : ℝ}
    (hu : U.q=0) (hv : V.q=0) (h₁ : U.p₁=p) (h₂ : V.p₁=p) (h₃ : U.p₃=z) (h₄ : V.p₃=z) (hr : U.r₂=V.r₂) :
    TiltData.test k n h true false true U V s=
      (-4*k*p)*Real.exp (k*s)*tiltAmplitude n h s+(-4*n*z)*Real.exp (n*s)*tiltAmplitude k h s := by
  simp [TiltData.test,TiltData.profile,TiltData.eval,TiltData.reflect,signedProfile,constantProfile,
    hu,hv,h₁,h₂,h₃,h₄,hr,tiltSlope]
  <;> ring

theorem triple_source (k n h s r : ℝ) (U V : TiltData)
    (hq : U.q=0 ∧ V.q=0)
    (hp : U.p₁=0 ∧ V.p₁=0 ∧ U.p₂=0 ∧ V.p₂=0 ∧ U.p₃=0 ∧ V.p₃=0)
    (hr : U.r₁=r ∧ V.r₁=r ∧ U.r₂=r ∧ V.r₂=r ∧ U.r₃=0 ∧ V.r₃=0) :
    TiltData.test k n h true true true U V s=
      (-8*k*n*r)*Real.exp ((k+n)*s)*tiltAmplitude k h s := by
  rcases hq with ⟨hq₁,hq₂⟩
  rcases hp with ⟨hp₁,hp₂,hp₃,hp₄,hp₅,hp₆⟩
  rcases hr with ⟨hr₁,hr₂,hr₃,hr₄,hr₅,hr₆⟩
  simp [TiltData.test,TiltData.profile,TiltData.eval,TiltData.reflect,signedProfile,constantProfile,
    hq₁,hq₂,hp₁,hp₂,hp₃,hp₄,hp₅,hp₆,hr₁,hr₂,hr₃,hr₄,hr₅,hr₆,tiltSlope,add_mul,Real.exp_add]
  <;> ring

end ThirdTiltLaws
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity.HorizontalPatch
open Endpoint
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem curvature_chords {p : (Space d)} (hp : p ∈ S.domain) (a y z w : (Space d)) {b : ℝ}
    (hy : S.axisSlice p y=b • y) (hz : S.axisSlice p z=(2*b) • z) (hw : S.axisSlice p w=b • w) :
    let u := S.idempotent p
    let D := directional S.field (fderiv ℝ S.axis p a)
    let A := fun t : ℝ ↦ TiltData.atPoint D (p+t • u) u y y z w
    ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧
      ThirdTiltLaws W (1-2*b) (1-2*(2*b)) A ∧
      (∀ xs : List (Space d), ∀ v l : (Space d), ContDiffOn ℝ ∞ (fun t : ℝ ↦ ⟪w,K (directions D xs (p+t • u)) v l⟫_ℝ) W) ∧
      (∀ x ∈ W, ∀ l : (Space d), directions D [l] (p+x • u)=directions D [l] p) := by
  let u := S.idempotent p
  let v₀ := fderiv ℝ S.axis p a
  let D := directional S.field v₀
  let line := fun t : ℝ ↦ p+t • u
  obtain ⟨U,r,hpU,R⟩ := H.first_jet_strip hp
  let f := fun t : ℝ ↦ t*(S.a p)⁻¹
  let W := f ⁻¹' ball 0 r
  have pos (t : ℝ) : line t=position S (f t) p := by simp only [line,u,LiftedSection.idempotent,smul_smul,f,position]
  have hW : IsOpen W := isOpen_ball.preimage (continuous_id.mul continuous_const)
  have h₀ : 0 ∈ W := by simpa [W,f] using R.positive
  have maps (x : ℝ) (hx : x ∈ W) : line x ∈ S.domain := pos x ▸ R.maps p hpU _ hx
  have idemp (x : ℝ) (hx : x ∈ W) : S.idempotent (line x)=u := by
    rw [pos,LiftedSection.idempotent,R.axis _ hpU _ hx,R.amplitude _ hpU _ hx]; rfl
  have hline : ContDiff ℝ ∞ line := by dsimp [line]; fun_prop
  have hs (x s : ℝ) : line x+s • u=line (x+s) := by dsimp only [line]; rw [add_smul,add_assoc]
  refine ⟨W,hW,h₀,?_,?_,?_⟩
  · intro x hx
    obtain ⟨C⟩ := H.charts _ (maps x hx)
    have hc := S.eventually_realized_chords (maps x hx) H.maximizes C
    change ∀ᶠ h in 𝓝[>] (0:ℝ), chordEnds (line x) (S.idempotent (line x)) h ∈ C.domain ∧ _ at hc
    have he := idemp x hx
    have hB : S.axisSlice (line x)=S.axisSlice p := pos x ▸ R.slice p hpU _ hx
    change ∀ᶠ h in 𝓝[>] (0:ℝ), chordEnds (line x) (S.idempotent (line x)) h ∈ C.domain ∧
      RealizedChord S.domain S.field 1 (line x) (S.idempotent (line x)) h (S.axisSlice (line x)) C.plus ∧
      RealizedChord S.domain S.field (-1) (line x) (-(S.idempotent (line x))) h (S.axisSlice (line x)) C.minus at hc
    rw [he,hB] at hc
    filter_upwards [hc,ThirdTiltLaws.small_segments hW hx] with h ⟨hd,J,N⟩ ht
    have flat (s : ℝ) (hs' : s ∈ Icc (-h) h) : FlatAxialForce D (line x+s • u) u := by
      have hm := (ht s hs').2
      have hA : fderiv ℝ S.axis (line (x+s))=fderiv ℝ S.axis p := pos _ ▸ R.axisJet p hpU _ hm
      have h := H.flat_at_slope (maps _ hm) a
      rw [idemp _ hm,hA] at h
      rwa [hs]
    intro i j l
    have hR := C.reflected_third S.isOpen S.smooth hd J N v₀ flat hy hy hz hw
      (signedProfile _ h i false) (signedProfile _ h i true) (signedProfile _ h j false) (signedProfile _ h j true)
      (signedProfile _ h l false) (signedProfile _ h l true) (signedProfile_swap _ h i y) (signedProfile_swap _ h j y) (signedProfile_swap _ h l z)
    exact hR.congr fun s _ ↦ by dsimp only [TiltData.test]; rw [hs,hs]; rfl
  · intro xs v l
    have hD : ContDiffOn ℝ ∞ D S.domain := directions.smooth S.isOpen S.smooth [v₀]
    have h := contDiffOn_cubic_entry (directions.smooth S.isOpen hD xs) v l w
    simpa only [Function.comp_def,real_inner_comm w] using h.comp hline.contDiffOn maps
  · intro x hx l
    change directional D l (line x)=directional D l p
    rw [pos]
    exact H.constant_translated_jet R hpU hx a l

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Endpoint

structure QuadraticMode where
  a : ℚ
  b : ℚ
  c : ℚ

namespace QuadraticMode

def eval (P : QuadraticMode) (s : ℝ) := (P.a:ℝ)+P.b*s+P.c*s^2

def value (P : QuadraticMode) (q : ℚ) (s : ℝ) := P.eval s*Real.exp ((q:ℝ)*s)

def diff (P : QuadraticMode) (q : ℚ) : QuadraticMode :=
  ⟨q*P.a+P.b,q*P.b+2*P.c,q*P.c⟩

theorem hasDerivAt_value (P : QuadraticMode) (q : ℚ) (s : ℝ) :
    HasDerivAt (P.value q) ((P.diff q).value q s) s := by
  have h : HasDerivAt P.eval ((P.b:ℝ)+2*P.c*s) s := by
    have hd := ((hasDerivAt_const s (P.a:ℝ)).fun_add ((hasDerivAt_id s).const_mul (P.b:ℝ))).fun_add
      (((hasDerivAt_id s).fun_pow 2).const_mul (P.c:ℝ))
    convert hd using 1 <;> first | rfl | simp [id_eq] <;> ring
  change HasDerivAt (fun t ↦ P.eval t*Real.exp ((q:ℝ)*t)) _ s
  apply (h.fun_mul (exp_line_diff q s)).congr_deriv
  simp [diff, value, eval] <;> (try push_cast) <;> ring

def primitive (η q u v : ℚ) : QuadraticMode :=
  let D := q*(q-η)
  let H := 2*q-η
  if D=0 then ⟨0,(u-v/H)/H,v/(2*H)⟩ else ⟨(u-H*(v/D))/D,v/D,0⟩

theorem primitive_eq (η q u v : ℚ) (hη : η≠0) :
    let P := primitive η q u v
    let D := q*(q-η)
    let H := 2*q-η
    D*P.a+H*P.b+2*P.c=u ∧ D*P.b+2*H*P.c=v ∧ D*P.c=0 := by
  dsimp only
  unfold primitive
  dsimp only
  generalize ed : q*(q-η)=D
  generalize eh : 2*q-η=H
  by_cases hd : D=0
  · have hH : H≠0 := by
      subst H
      rcases mul_eq_zero.mp (ed.trans hd) with h | h
      · rw [h]; simpa using hη
      · rw [sub_eq_zero.mp h]; simpa [two_mul] using hη
    subst D
    simp [hd] <;> constructor <;> field_simp [hH] <;> ring
  · simp [hd] <;> constructor <;> field_simp [hd] <;> ring

def linePrimitive (η q u v : ℚ) (hη : η≠0) :
    LinePrimitive (η:ℝ) (fun s ↦ ((u:ℝ)+(v:ℝ)*s)*Real.exp ((q:ℝ)*s)) where
  value := (primitive η q u v).value q
  slope := ((primitive η q u v).diff q).value q
  position := (primitive η q u v).hasDerivAt_value q
  velocity s := by
    let P := primitive η q u v
    obtain ⟨ha,hb,hc⟩ := primitive_eq η q u v hη
    have ha' : (q:ℝ)*(q-η)*(P.a:ℝ)+(2*q-η)*(P.b:ℝ)+2*P.c=u := by exact_mod_cast ha
    have hb' : (q:ℝ)*(q-η)*(P.b:ℝ)+2*(2*q-η)*(P.c:ℝ)=v := by exact_mod_cast hb
    have hc' : (q:ℝ)*(q-η)*(P.c:ℝ)=0 := by exact_mod_cast hc
    convert (P.diff q).hasDerivAt_value q s using 1
    change (η:ℝ)*((P.diff q).value q s)+_=((P.diff q).diff q).value q s
    dsimp [diff,value,eval]
    push_cast
    linear_combination -Real.exp ((q:ℝ)*s)*ha'-s*Real.exp ((q:ℝ)*s)*hb'-s^2*Real.exp ((q:ℝ)*s)*hc'

end QuadraticMode
end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint
open RationalJet

def QuadraticMode.evalJet (P : QuadraticMode) (x e : RationalJet) : RationalJet :=
  ((const P.a).add ((scale P.b x).add (scale P.c (x.mul x)))).mul e

private theorem evalJet_value (P : QuadraticMode) (x e : RationalJet) (q : ℚ) (h : ℝ)
    (he : e.value h=Real.exp ((q:ℝ)*x.value h)) :
    (P.evalJet x e).value h=P.value q (x.value h) := by
  dsimp [QuadraticMode.evalJet,RationalJet.mul,add,const,scale,QuadraticMode.value,QuadraticMode.eval]
  rw [he]; ring

def QuadraticMode.boundaryJet (P : QuadraticMode) (η q : ℚ) : RationalJet :=
  let plus := expTime η
  let minus := expTime (-η)
  let center := expMid η
  (((plus.sub minus).mul (P.evalJet mid (expMid q))).sub
    ((plus.sub center).mul (P.evalJet (scale (-1) time) (expTime (-q))))).sub
    ((center.sub minus).mul (P.evalJet time (expTime q)))

theorem QuadraticMode.boundaryJet_value (P : QuadraticMode) (η q : ℚ) (h : ℝ) :
    (P.boundaryJet η q).value h=boundaryValue η h (P.value q) := by
  simp only [boundaryJet,RationalJet.sub,RationalJet.mul]
  rw [evalJet_value P mid (expMid q) q h rfl,evalJet_value P time (expTime q) q h rfl,
    evalJet_value P (scale (-1) time) (expTime (-q)) q h (by simp [scale,time,expTime])]
  simp [boundaryValue,mid,chordMid,scale,time,expTime,expMid]

structure BoundaryTest (η : ℚ) where
  source : ℝ → ℝ → ℝ
  jet : RationalJet
  primitive : ∀ h, LinePrimitive (η:ℝ) (source h)
  represents : ∀ h, jet.value h=boundaryValue η h (primitive h).value

namespace BoundaryTest

def mode (η q u v : ℚ) (hη : η≠0) : BoundaryTest η where
  source _ s := ((u:ℝ)+(v:ℝ)*s)*Real.exp ((q:ℝ)*s)
  jet := (QuadraticMode.primitive η q u v).boundaryJet η q
  primitive _ := QuadraticMode.linePrimitive η q u v hη
  represents := (QuadraticMode.primitive η q u v).boundaryJet_value η q

def sub {η : ℚ} (P Q : BoundaryTest η) : BoundaryTest η where
  source h s := P.source h s+(-1)*Q.source h s
  jet := P.jet.sub Q.jet
  primitive h := (P.primitive h).add ((Q.primitive h).scale (-1))
  represents h := by
    change _=boundaryValue _ _ (fun s ↦ _+(-1)*_)
    rw [boundaryValue_add,boundaryValue_scale,← P.represents,← Q.represents]
    change _-_=_
    ring

def factor {η : ℚ} (g : RationalJet) (P : BoundaryTest η) : BoundaryTest η where
  source h s := g.value h*P.source h s
  jet := g.mul P.jet
  primitive h := (P.primitive h).scale (g.value h)
  represents h := by
    change _=boundaryValue _ _ (fun s ↦ g.value h*_)
    rw [boundaryValue_scale,← P.represents]
    rfl

def tilted (η a b : ℚ) (hη : η≠0) :=
  (mode η (a+b) 1 0 hη).sub (factor (coshTime b) (mode η a 1 0 hη))

def linear (η a : ℚ) (hη : η≠0) := mode η a 0 1 hη

theorem tilted_source (η a b : ℚ) (hη : η≠0) (h s : ℝ) :
    (tilted η a b hη).source h s=Real.exp ((a:ℝ)*s)*(Real.exp ((b:ℝ)*s)-Real.cosh ((b:ℝ)*h)) := by
  simp [tilted,mode,sub,factor,coshTime_value,add_mul,Real.exp_add]
  <;> ring

theorem linear_source (η a : ℚ) (hη : η≠0) (h s : ℝ) :
    (linear η a hη).source h s=s*Real.exp ((a:ℝ)*s) := by simp [linear,mode]

theorem detect_pair {η : ℚ} (P Q : BoundaryTest η) (hη : η≠0)
    (hdet : P.jet.coeff 5*Q.jet.coeff 7-P.jet.coeff 7*Q.jet.coeff 5≠0) {a b : ℝ}
    (H : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (fun s ↦ a*P.source h s+b*Q.source h s)) :
    a=0 ∧ b=0 := by
  apply P.jet.independent Q.jet hdet
  filter_upwards [H,self_mem_nhdsWithin] with h hh hp
  have HB := hh.boundary (by exact_mod_cast hη) hp (((P.primitive h).scale a).add ((Q.primitive h).scale b))
  change boundaryValue _ _ (fun s ↦ a*_+b*_)=0 at HB
  rwa [boundaryValue_add,boundaryValue_scale,boundaryValue_scale,← P.represents,← Q.represents] at HB

theorem detect_single {η : ℚ} (P : BoundaryTest η) (hη : η≠0) (n : ℕ) (hn : P.jet.coeff n≠0) {a : ℝ}
    (H : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (fun s ↦ a*P.source h s)) : a=0 := by
  have hz : ∀ᶠ h in 𝓝[>] (0:ℝ), a*P.jet.value h+0*P.jet.value h=0 := by
    filter_upwards [H,self_mem_nhdsWithin] with h hh hp
    have HB := hh.boundary (by exact_mod_cast hη) hp ((P.primitive h).scale a)
    change boundaryValue _ _ (fun s ↦ a*_)=0 at HB
    simpa [boundaryValue_scale,← P.represents] using HB
  have hr : (P.jet.coeff n:ℝ)≠0 := by exact_mod_cast hn
  have hd := two_moments P.jet P.jet hz n
  simpa [hr] using hd

end BoundaryTest
end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Endpoint
open BoundaryTest

def boundaryDet {η : ℚ} (P Q : BoundaryTest η) : ℚ :=
  P.jet.coeff 5*Q.jet.coeff 7-P.jet.coeff 7*Q.jet.coeff 5

structure TiltRates (η ν : ℚ) : Prop where
  eta_ne : η≠0
  lambda_ne : ν≠0
  rate₁ : η-2*η-2≠0
  rate₂ : η-2*ν-2≠0
  single₁ : boundaryDet (tilted η 0 η eta_ne) (linear η η eta_ne)≠0
  single₂ : boundaryDet (tilted η 0 ν eta_ne) (linear η ν eta_ne)≠0
  double : boundaryDet (tilted η η ν eta_ne) (tilted η ν η eta_ne)≠0
  triple : (tilted η (η+ν) η eta_ne).jet.coeff 7≠0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem rates_two_three : TiltRates 2 3 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem rates_three_one_fifths : TiltRates (3/5) (1/5) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;> decide +kernel

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.ThirdTiltLaws
open Endpoint

theorem SingleLaw.equal_derivative {W : Set ℝ} {Q P : ℝ → ℝ} {η α q : ℝ}
    (H : SingleLaw W η α Q P) (hW : IsOpen W) (hP : ContDiffOn ℝ ∞ P W) (hq : ∀ t ∈ W, Q t=q)
    (hα : α≠0) (hn : η-2*α-2≠0) {x y : ℝ} (hx : x ∈ W) (hy : y ∈ W) : deriv P x=deriv P y := by
  let U := (fun t : ℝ ↦ x+t) ⁻¹' W ∩ (fun t : ℝ ↦ y+t) ⁻¹' W
  let D := fun t : ℝ ↦ P (x+t)-P (y+t)
  have hU : IsOpen U := (hW.preimage (continuous_const.add continuous_id)).inter
    (hW.preimage (continuous_const.add continuous_id))
  have h₀ : (0:ℝ) ∈ U := by simpa [U] using And.intro hx hy
  have hs : ContDiffOn ℝ ∞ D U := (hP.comp (contDiff_const.add contDiff_id).contDiffOn (show MapsTo (fun s : ℝ ↦ x+s) U W from fun _ ht ↦ ht.1)).sub
    (hP.comp (contDiff_const.add contDiff_id).contDiffOn (show MapsTo (fun s : ℝ ↦ y+s) U W from fun _ ht ↦ ht.2))
  have hv : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt α D 0) := by
    filter_upwards [H x hx,H y hy,small_segments hW hx,small_segments hW hy] with h ex ey sx sy
    apply (((ex.add (ey.smul (-1))).smul ((-2*α)⁻¹))).congr
    intro s hs'
    dsimp only [singleSource,oddTilt,D]
    rw [hq _ (sx s hs').1,hq _ (sx s hs').2,hq _ (sy s hs').1,hq _ (sy s hs').2]
    simp only [zero_add,zero_sub,← sub_eq_add_neg,tiltSlope]
    field_simp [hα] <;> ring
  have hd := (mul_eq_zero.mp (oddTilt_rate_conditions hU hs h₀ hv).1).resolve_left hn
  have df (z : ℝ) (hz : z ∈ W) : HasDerivAt (fun t : ℝ ↦ P (z+t)) (deriv P z) 0 := by
    have hp := ((hP.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
    have hg := (hasDerivAt_id (0:ℝ)).const_add z
    simpa [Function.comp_def] using (show HasDerivAt P (deriv P z) (z+0) by simpa using hp).comp 0 hg
  have dd : deriv D 0=deriv P x-deriv P y := ((df x hx).fun_sub (df y hy)).deriv
  rw [iteratedDeriv_one,dd] at hd
  exact sub_eq_zero.mp hd

theorem SingleLaw.kill {W : Set ℝ} {Q P : ℝ → ℝ} {η α : ℚ} {q : ℝ} (hη : η≠0)
    (H : SingleLaw W η α Q P) (hW : IsOpen W) (hc : IsPreconnected W) (h₀ : 0 ∈ W)
    (hP : ContDiffOn ℝ ∞ P W) (hq : ∀ t ∈ W, Q t=q) (hα : α≠0) (hn : η-2*α-2≠0)
    (hdet : boundaryDet (BoundaryTest.tilted η 0 α hη) (BoundaryTest.linear η α hη)≠0) :
    q=0 ∧ ∀ t ∈ W, P t=P 0 := by
  have hα' : (α:ℝ)≠0 := by exact_mod_cast hα
  let v := deriv P 0
  have hd (t : ℝ) (ht : t ∈ W) : HasDerivAt (fun x ↦ P x-v*x) 0 t := by
    have he : deriv P t=v := H.equal_derivative hW hP hq hα' (by exact_mod_cast hn) ht h₀
    have hp := ((hP.contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    simpa only [he,id_eq,mul_one,sub_self] using hp.fun_sub ((hasDerivAt_id t).const_mul v)
  have affine (t : ℝ) (ht : t ∈ W) : P t=P 0+v*t := by
    have he := hW.is_const_of_deriv_eq_zero hc (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x hx).deriv) ht h₀
    change P t-v*t=P 0-v*0 at he
    linarith only [he]
  let F := BoundaryTest.tilted η 0 α hη
  let G := BoundaryTest.linear η α hη
  have hz : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (fun s ↦ (-2*q)*F.source h s+(-4*(α:ℝ)*v)*G.source h s) := by
    filter_upwards [H 0 h₀,small_segments hW h₀] with h hh hs
    apply hh.congr
    intro s hm
    dsimp only [singleSource]
    rw [hq _ (hs s hm).1,hq _ (hs s hm).2,affine _ (hs s hm).1,affine _ (hs s hm).2]
    simp [F,G,BoundaryTest.tilted_source,BoundaryTest.linear_source,tiltAmplitude,tiltSlope]
    <;> ring
  obtain ⟨hq₀,hv⟩ := F.detect_pair G hη hdet hz
  have hv' : v=0 := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (by norm_num) hα')
  exact ⟨by linarith only [hq₀],fun t ht ↦ by simpa [hv'] using affine t ht⟩

end EuclideanMidpointRigidity.ThirdTiltLaws

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint
namespace ThirdTiltLaws

structure DiagonalData (W : Set ℝ) (A : ℝ → TiltData) (r : ℝ) : Prop where
  smoothQ : ContDiffOn ℝ ∞ (fun t ↦ (A t).q) W
  smoothP : ContDiffOn ℝ ∞ (fun t ↦ (A t).p₁) W
  smoothZ : ContDiffOn ℝ ∞ (fun t ↦ (A t).p₃) W
  pair : ∀ t ∈ W, (A t).p₂=(A t).p₁
  curvature : ∀ t ∈ W, (A t).r₁=r ∧ (A t).r₂=r ∧ (A t).r₃=0

theorem constant_translation {W : Set ℝ} {A : ℝ → TiltData} {k n : ℚ} {q r : ℝ}
    (E : TiltRates k n) (H : ThirdTiltLaws W k n A) (D : DiagonalData W A r)
    (hW : IsOpen W) (hc : IsPreconnected W) (h₀ : 0 ∈ W) (hq : ∀ t ∈ W, (A t).q=q) : r=0 := by
  obtain ⟨hzero,hp⟩ := H.singles.1.kill E.eta_ne hW hc h₀ D.smoothP hq E.eta_ne E.rate₁ E.single₁
  have hz := (H.singles.2.kill E.eta_ne hW hc h₀ D.smoothZ hq E.lambda_ne E.rate₂ E.single₂).2
  subst q
  let p := (A 0).p₁
  let z := (A 0).p₃
  let F := BoundaryTest.tilted k k n E.eta_ne
  let G := BoundaryTest.tilted k n k E.eta_ne
  have mixed : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse k h (fun s ↦ (-4*(k:ℝ)*p)*F.source h s+(-4*(n:ℝ)*z)*G.source h s) := by
    filter_upwards [H 0 h₀,small_segments hW h₀] with h hh hs
    apply (hh true false true).congr
    intro s hm
    obtain ⟨ha,hb⟩ := hs s hm
    change TiltData.test _ _ _ _ _ _ _ _ _=_
    rw [mixed_source _ _ _ _ _ _ (hq _ ha) (hq _ hb) (hp _ ha) (hp _ hb) (hz _ ha) (hz _ hb)
      ((D.curvature _ ha).2.1.trans (D.curvature _ hb).2.1.symm)]
    simp only [F,G,BoundaryTest.tilted_source,tiltAmplitude,p,z]; ring
  obtain ⟨hp₀,hz₀⟩ := F.detect_pair G E.eta_ne E.double mixed
  have hk : (k:ℝ)≠0 := by exact_mod_cast E.eta_ne
  have hn : (n:ℝ)≠0 := by exact_mod_cast E.lambda_ne
  have hkp : p=0 := (mul_eq_zero.mp hp₀).resolve_left (mul_ne_zero (by norm_num) hk)
  have hnz : z=0 := (mul_eq_zero.mp hz₀).resolve_left (mul_ne_zero (by norm_num) hn)
  let T := BoundaryTest.tilted k (k+n) k E.eta_ne
  have triple : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse k h (fun s ↦ (-8*(k:ℝ)*n*r)*T.source h s) := by
    filter_upwards [H 0 h₀,small_segments hW h₀] with h hh hs
    apply (hh true true true).congr
    intro s hm
    obtain ⟨ha,hb⟩ := hs s hm
    obtain ⟨ra,sa,ta⟩ := D.curvature _ ha
    obtain ⟨rb,sb,tb⟩ := D.curvature _ hb
    change TiltData.test _ _ _ _ _ _ _ _ _=_
    rw [triple_source _ _ _ _ r _ _ ⟨hq _ ha,hq _ hb⟩
      ⟨(hp _ ha).trans hkp,(hp _ hb).trans hkp,(D.pair _ ha).trans ((hp _ ha).trans hkp),
        (D.pair _ hb).trans ((hp _ hb).trans hkp),(hz _ ha).trans hnz,(hz _ hb).trans hnz⟩ ⟨ra,rb,sa,sb,ta,tb⟩]
    simp only [T,BoundaryTest.tilted_source,Rat.cast_add,tiltAmplitude]; ring
  exact (mul_eq_zero.mp (T.detect_single E.eta_ne 7 E.triple triple)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hk) hn)

def filterData (d : ℝ) (A : ℝ → TiltData) (x : ℝ) :=
  TiltData.combine 1 (-2*Real.cosh d) (TiltData.combine 1 1 (A (x+d)) (A (x+(-d)))) (A x)

private theorem filter_exponentials (a b c x d : ℝ) :
    let f := fun y ↦ a+b*Real.exp y+c*Real.exp (-y)
    f (x+d)+f (x+(-d))-2*Real.cosh d*f x=(2-2*Real.cosh d)*a := by
  dsimp only
  simp only [Real.cosh_eq,neg_add_rev,neg_neg,Real.exp_add]
  ring

theorem eliminate {W : Set ℝ} {A : ℝ → TiltData} {k n : ℚ} {r : ℝ} (E : TiltRates k n)
    (H : ThirdTiltLaws W k n A) (D : DiagonalData W A r) (hW : IsOpen W) (h₀ : 0 ∈ W) : r=0 := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h₀)
  let V := ball (0:ℝ) ε
  have eQ (x : ℝ) (hx : x ∈ V) : iteratedDeriv 3 (fun t ↦ (A t).q) x=(1:ℝ)^2*iteratedDeriv 1 (fun t ↦ (A t).q) x := by
    simpa [tiltRate] using oddTilt_differential_equation hW D.smoothQ H.translation x (hball hx)
  obtain ⟨a,b,c,hf⟩ := exponential_form_of_third isOpen_ball (convex_ball _ _).isPreconnected (D.smoothQ.mono hball)
    (mem_ball_self hε) one_ne_zero eQ
  have hf' (x : ℝ) (hx : x ∈ V) : (A x).q=a+b*Real.exp x+c*Real.exp (-x) := by simpa using hf x hx
  let d := ε/4
  let U := ball (0:ℝ) d
  have hd : 0< d := by dsimp [d]; positivity
  have inc (x : ℝ) (hx : x ∈ U) : x ∈ V ∧ x+d ∈ V ∧ x+(-d) ∈ V := by
    simp only [U,mem_ball,Real.dist_eq,sub_zero,abs_lt] at hx
    simp only [V,mem_ball,Real.dist_eq,sub_zero,abs_lt]
    dsimp [d] at *
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have iz : U ⊆ W := fun x hx ↦ hball (inc x hx).1
  have ip : ∀ x ∈ U, x+d ∈ W := fun x hx ↦ hball (inc x hx).2.1
  have im : ∀ x ∈ U, x+(-d) ∈ W := fun x hx ↦ hball (inc x hx).2.2
  have hF : ThirdTiltLaws U k n (filterData d A) := ((H.shift ip).combine (H.shift im) 1 1).combine (H.mono iz) 1 (-2*Real.cosh d)
  have smoothF {f : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ f W) :
      ContDiffOn ℝ ∞ (fun x ↦ 1*(1*f (x+d)+1*f (x+(-d)))+(-2*Real.cosh d)*f x) U :=
    (contDiffOn_const.mul ((contDiffOn_const.mul (hs.comp (contDiff_id.add contDiff_const).contDiffOn ip)).add
      (contDiffOn_const.mul (hs.comp (contDiff_id.add contDiff_const).contDiffOn im)))).add (contDiffOn_const.mul (hs.mono iz))
  have hD : DiagonalData U (filterData d A) ((2-2*Real.cosh d)*r) := by
    refine ⟨smoothF D.smoothQ,smoothF D.smoothP,smoothF D.smoothZ,?_,?_⟩
    · intro x hx
      simp [filterData,TiltData.combine,D.pair _ (iz hx),D.pair _ (ip _ hx),D.pair _ (im _ hx)]
    · intro x hx
      obtain ⟨a₁,a₂,a₃⟩ := D.curvature _ (iz hx)
      obtain ⟨b₁,b₂,b₃⟩ := D.curvature _ (ip _ hx)
      obtain ⟨c₁,c₂,c₃⟩ := D.curvature _ (im _ hx)
      simp [filterData,TiltData.combine,a₁,a₂,a₃,b₁,b₂,b₃,c₁,c₂,c₃]
      ring
  have hq (x : ℝ) (hx : x ∈ U) : (filterData d A x).q=(2-2*Real.cosh d)*a := by
    simp only [filterData,TiltData.combine,one_mul,hf' _ (inc x hx).1,hf' _ (inc x hx).2.1,hf' _ (inc x hx).2.2]
    linarith only [filter_exponentials a b c x d]
  have hr := constant_translation E hF hD isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hd) hq
  have hc := Real.one_lt_cosh.mpr hd.ne'
  exact (mul_eq_zero.mp hr).resolve_left (by linarith)

end ThirdTiltLaws
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.HorizontalPatch
open Endpoint FixedAxis
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem diagonal_curvature {p : (Space d)} (hp : p ∈ S.domain) (a : (Space d)) {y z w : (Space d)} {b : ℝ}
    (hr : Resonant b) (hy : K (S.field p) (S.idempotent p) y=b • y)
    (hz : K (S.field p) (S.idempotent p) z=(2*b) • z) (hw : K (S.field p) (S.idempotent p) w=b • w) :
    (H.freeze hp [] H.inactive_one).component a y y z w=0 := by
  let u := S.idempotent p
  let D := directional S.field (fderiv ℝ S.axis p a)
  let A := fun t : ℝ ↦ TiltData.atPoint D (p+t • u) u y y z w
  let r := ⟪w,K (directions D [y] p) y z⟫_ℝ
  let P := H.freeze hp [] H.inactive_one
  have hz' : directions D [z] p=0 := by
    have hn : ¬Resonant (2*b) := by rcases hr with hb|hb <;> rw [hb] <;> norm_num [Resonant]
    change directional (directional S.field (fderiv ℝ S.axis p a)) z p=0
    rw [H.translated_curvature hp,P.support hz hn,neg_zero]
  simp only [S.idempotent_slice] at hy hz hw
  obtain ⟨W,hW,h₀,hL,hS,hI⟩ := H.curvature_chords hp a y z w hy hz hw
  have hD : ThirdTiltLaws.DiagonalData W A r := by
    refine ⟨hS [y,y,z] u u,hS [y,z] u y,hS [y,y] u z,fun _ _ ↦ rfl,?_⟩
    intro t ht
    have hi (l : (Space d)) : directions D [l] (p+t • u)=directions D [l] p := hI t ht l
    simp only [A,TiltData.atPoint,hi,hz',r]
    simp [K]
  have he : r=0 := by
    rcases hr with hb|hb
    · have hL' : ThirdTiltLaws W (2:ℚ) (3:ℚ) A := by
        convert hL using 1 <;> norm_num [hb]
      exact ThirdTiltLaws.eliminate rates_two_three hL' hD hW h₀
    · have hL' : ThirdTiltLaws W (3/5:ℚ) (1/5:ℚ) A := by
        convert hL using 1 <;> norm_num [hb]
      exact ThirdTiltLaws.eliminate rates_three_one_fifths hL' hD hW h₀
  change ⟪w,K (directional (directional S.field (fderiv ℝ S.axis p a)) y p) y z⟫_ℝ =0 at he
  rw [H.translated_curvature hp,K_neg_coeff,inner_neg_right,neg_eq_zero,real_inner_comm] at he
  exact he

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.HorizontalPatch
open FixedAxis Quartic
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
private theorem polarized_curvature {p : (Space d)} (hp : p ∈ S.domain) (a : (Space d)) {x y z w : (Space d)} {b : ℝ}
    (hr : Resonant b) (hx : K (S.field p) (S.idempotent p) x=b • x) (hy : K (S.field p) (S.idempotent p) y=b • y)
    (hz : K (S.field p) (S.idempotent p) z=(2*b) • z) (hw : K (S.field p) (S.idempotent p) w=b • w) :
    (H.freeze hp [] H.inactive_one).component a x y z w=0 := by
  let P := H.freeze hp [] H.inactive_one
  let B := (S.field p).val (S.idempotent p)
  let f := fun i j k : (Space d) ↦ P.component a i j z k
  have sym (i j k : (Space d)) : f i j k=f i k j := by
    dsimp only [f]
    rw [P.swap_inner₁ a i j z k,P.swap_inner₂ a i z j k,P.swap_inner₁ a i z k j]
  have skew (i j k : (Space d)) (hi : B i=b • i) (hj : B j=b • j) (hk : B k=b • k) : f i j k+f j i k=0 := by
    have he : B (i+j)=b • (i+j) := by rw [map_add,hi,hj,smul_add]
    have h := H.diagonal_curvature hp a hr he hz hk
    have h₁ := H.diagonal_curvature hp a hr hi hz hk
    have h₂ := H.diagonal_curvature hp a hr hj hz hk
    change P.component a (i+j) (i+j) z k=0 at h
    simp only [f,FrozenPair.component,jetEntry,cubicEntry,map_add,K_add_coeff,K_add_left,inner_add_left] at h h₁ h₂ ⊢
    linarith only [h,h₁,h₂]
  have h₁ := skew x y w hx hy hw
  have h₂ := skew y w x hy hw hx
  have h₃ := skew w x y hw hx hy
  change f x y w=0
  simp only [sym] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

include H in
theorem inactive_two : InactiveThrough S 2 := by
  intro xs hx p hp
  match xs with
  | [] => exact H.inactive_one [] (by simp) p hp
  | [a] => exact H.inactive_one [a] (by simp) p hp
  | [a,l] =>
    let P := H.freeze hp [] H.inactive_one
    let F := (S.idempotent_frame hp (H.maximizes p hp)).some
    have hframe (i j) : P.jet (F.basis i) (F.basis j)=0 := by
      apply cubic_zero_of_frame F.basis
      intro x y z
      rw [entryFunctional_eq]
      change P.component (F.basis i) (F.basis j) (F.basis x) (F.basis y) (F.basis z)=0
      by_contra hn
      obtain ⟨hr,_,hs⟩ := P.classification F (S.idempotent_square hp) (F.eigen i) (F.eigen j)
        (F.eigen x) (F.eigen y) (F.eigen z) hn
      apply hn
      rcases hs with ⟨ex,ey,ez⟩|⟨ex,ez,ey⟩|⟨ey,ez,ex⟩
      · rw [P.swap_inner₂]
        exact H.polarized_curvature hp _ hr (F.eigen j) (ex ▸ F.eigen x) (ez ▸ F.eigen z) (ey ▸ F.eigen y)
      · exact H.polarized_curvature hp _ hr (F.eigen j) (ex ▸ F.eigen x) (ey ▸ F.eigen y) (ez ▸ F.eigen z)
      · rw [P.swap_inner₁]
        exact H.polarized_curvature hp _ hr (F.eigen j) (ey ▸ F.eigen y) (ex ▸ F.eigen x) (ez ▸ F.eigen z)
    have extend (x : (Space d)) (he : ∀ i, P.jet x (F.basis i)=0) (y : (Space d)) : P.jet x y=0 := by
      have h : (P.jet x).toLinearMap=0 := F.basis.toBasis.ext he
      exact DFunLike.congr_fun h y
    rw [← higherJet_apply hp []]
    change P.jet a l=0
    apply extend
    intro i
    rw [P.exchange]
    exact extend _ (hframe i) a
  | _::_::_::_ => simp only [List.length_cons] at hx; omega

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

set_option maxRecDepth 16384 in
private theorem axialPair_sixth {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) :
    (
      let E := Space d
      let jets (p h : E) :=
        let C:=B p; let j:=fderiv ℝ B p
        2 • C h (j h h h)+5 • j (C h h) h h-4 • j h h (C h h)=0 ∧
        let X (s:List (E)):=(Fintype.card (Equiv.Perm (Fin s.length)):ℝ)⁻¹ •
          ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
        let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
        let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
        let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
        let sum (r:List (ℚ × E)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
        ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
          (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
          (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
          (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
        sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
          (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0
      jets p h) → sixthTensor B p h = 0 := by
  let X (s : List (Space d)) :=
    (Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
  intro pair
  exact (axialRows_iff X h).mp pair.2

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




set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1.H2 := by
  change ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) → MidpointInvariant Ω B → _
  intro d Ω B regular midpoint ambient V e a openV nonemptyV subV smoothE positive height axis low one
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
  let L := MidpointCatalogJets.tensorMap d
  have germ (p : Space d) (hp : p ∈ Ω) : L ∘ C =ᶠ[𝓝 p] B :=
    (show ∀ᶠ y in 𝓝 p, y ∈ Ω from openΩ.mem_nhds hp).mono fun y hy ↦ agree y hy
  have fourth : EuclideanMidpointRigidity.QuarticOn Ω C := by
    intro q hq h
    have eq : MidpointCatalogJets.quarticTensor B q h = 0 := (ambient q hq h).1
    simp only [MidpointCatalogJets.quarticTensor, ← coeff q hq, ← agree q hq] at eq
    exact eq
  have jets : MidpointJetEquations Ω C := ⟨fourth, fun {q} hq h ↦ by
    have catalogSixth : MidpointCatalogJets.sixthTensor B q h = 0 :=
      MidpointCatalogJets.axialPair_sixth B q h (ambient q hq h)
    exact (EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L (fun _ _ _ ↦ rfl)
      C q h (smoothC.contDiffAt (openΩ.mem_nhds hq))).trans
        ((MidpointCatalogJets.sixthTensor_congr (germ q hq) h).trans catalogSixth)⟩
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
    rawAxial := fun q hq ↦ (zero_iff q hq (e q)).2 (low q hq),
    firstJet := fun v q hq ↦ (zero_iff q hq (fderiv ℝ e q v)).2 (one v q hq) }
  intro w v q hq
  exact (zero_iff q hq _).1 (patch.inactive_two [w,v] (by change 2 ≤ 2; decide) q hq)

end
