import Mathlib

/-!
# Embeddings of Sobolev spaces on the unit disk

Lira asked whether W^{2,p}(U) embeds compactly into W^{1,∞}(U), where U is the
unit disk. Pietro Majer's comments say yes for p > 2 and no for p ≤ 2.
The statement gives this threshold for the usual Sobolev range 1 ≤ p ≤ ∞.
The lower bound is the standard Banach Sobolev convention for W^{2,p} in the
question, with ∞ interpreted by the same essential-supremum convention as the
target W^{1,∞}. The hypothesis 1 ≤ p governs the entire equivalence.

The unit disk in the question is the open Euclidean disk of radius one
centered at the origin in the real plane, with Lebesgue measure. We use
real-valued representatives, with coordinate weak derivatives tested
against smooth functions compactly supported in the disk. We sum the
coordinate Lp norms. The sequential criterion expresses compactness of the
canonical inclusion: every bounded source sequence has a subsequence
converging to a member of the target in the target norm. The target distance
uses essential norms, so it identifies representatives equal almost everywhere,
as in the W^{1,∞} norm used in Majer's last comment.

For the bump r f(x/r) from that comment, we evaluated the Hessian norm
scaling r^(2/p - 1) at r = 1/2, 1/8, and 1/32 for p = 1, 3/2, 2, 3, and ∞.
It decreased below 2, stayed at one for 2, and increased above 2, while the
gradient sup norm factor stayed at one. This checks the proposed obstruction
at and below 2 and its loss of source boundedness above 2.

Source https://mathoverflow.net/questions/330700
Threshold https://mathoverflow.net/questions/330700#comment824463_330700
Failure at and below 2 https://mathoverflow.net/questions/330700#comment824468_330700
Bump on the disk https://mathoverflow.net/questions/330700#comment824512_330700
-/

namespace OMA.S_mo_330700

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitDisk : Set Plane := Metric.ball 0 1

noncomputable def diskMeasure : Measure Plane := volume.restrict unitDisk

def IsWeakPartial (i : Fin 2) (f g : Plane → ℝ) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisk →
    (∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂diskMeasure) =
      -(∫ x, g x * φ x ∂diskMeasure)

structure FirstOrderData where
  value : Plane → ℝ
  firstPartial : Fin 2 → Plane → ℝ

structure SecondOrderData extends FirstOrderData where
  secondPartial : Fin 2 → Fin 2 → Plane → ℝ

def MemW1 (p : ℝ≥0∞) (u : FirstOrderData) : Prop :=
  MemLp u.value p diskMeasure ∧
    ∀ i, MemLp (u.firstPartial i) p diskMeasure ∧ IsWeakPartial i u.value (u.firstPartial i)

def MemW2 (p : ℝ≥0∞) (u : SecondOrderData) : Prop :=
  MemW1 p u.toFirstOrderData ∧
    ∀ i j, MemLp (u.secondPartial i j) p diskMeasure ∧
      IsWeakPartial j (u.firstPartial i) (u.secondPartial i j)

noncomputable def w2Norm (p : ℝ≥0∞) (u : SecondOrderData) : ℝ≥0∞ :=
  eLpNorm u.value p diskMeasure +
    (∑ i : Fin 2, eLpNorm (u.firstPartial i) p diskMeasure) +
    ∑ i : Fin 2, ∑ j : Fin 2, eLpNorm (u.secondPartial i j) p diskMeasure

noncomputable def w1InfDistance (u v : FirstOrderData) : ℝ≥0∞ :=
  eLpNorm (fun x => u.value x - v.value x) ⊤ diskMeasure +
    ∑ i : Fin 2, eLpNorm (fun x => u.firstPartial i x - v.firstPartial i x) ⊤ diskMeasure

def HasCompactSobolevEmbedding (p : ℝ≥0∞) : Prop :=
  (∀ u : SecondOrderData, MemW2 p u → MemW1 ⊤ u.toFirstOrderData) ∧
  (∀ u : ℕ → SecondOrderData, (∀ n, MemW2 p (u n)) →
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, w2Norm p (u n) ≤ C) →
    ∃ (v : FirstOrderData) (subseq : ℕ → ℕ),
      MemW1 ⊤ v ∧ StrictMono subseq ∧
        Tendsto (fun n => w1InfDistance (u (subseq n)).toFirstOrderData v) atTop (𝓝 0))

theorem main :
    ∀ p : ℝ≥0∞, 1 ≤ p → (HasCompactSobolevEmbedding p ↔ 2 < p) := by
  sorry

end OMA.S_mo_330700
