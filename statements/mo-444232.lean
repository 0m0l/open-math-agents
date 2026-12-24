import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# MathOverflow 444232: Modality of a Point under a Lie Group Action

Formalizes a negative answer to MathOverflow question 444232: in Arnold's definition of
the modality of a point under a smooth Lie group action `G ↷ X`, it is NOT sufficient to
restrict `m`-parameter families of orbits to smooth embeddings `f : B^m → X` of open
`m`-disks whose image intersects every `G`-orbit in at most one point (`0` or `1`).

Specifically, for the smooth Lie group action of `ℝ` on the 2-torus `T² ⊂ ℝ⁴` by the
irrational Kronecker flow with slope `√2`:
1. The action is smooth (`C^∞`) and preserves `T²`.
2. Every point `p ∈ T²` has Arnold smooth modality `1` (the entire torus is covered by a
   single smooth 1-disk family of orbits, while no open neighborhood is covered by finitely
   many single orbits).
3. No continuous (a fortiori smooth) injective map from any positive-dimensional open disk
   `B^m` (`m ≥ 1`) into `T²` can meet every orbit in at most one point.
4. Consequently, under the restricted embedding definition, no point of `T²` has any finite
   modality `m : ℕ`.
5. By contrast, for the smooth rotation action of `ℝ` on `ℝ²`, every point has modality `1`
   under both Arnold's definition and the restricted embedding definition.
-/

namespace OMA.S_mo_444232

/-- The standard `m`-dimensional open unit disk `B^m ⊂ ℝ^m`. -/
def OpenDisk (m : ℕ) : Set (Fin m → ℝ) :=
  { v | ∑ i : Fin m, (v i) ^ 2 < 1 }

/-- The orbit of a point `x` under an action `act : ℝ → E → E`. -/
def Orbit {E : Type*} (act : ℝ → E → E) (x : E) : Set E :=
  { y | ∃ t : ℝ, act t x = y }

/-- A smooth `m`-parameter family of orbits in `X ⊂ E` (Arnold's notion): a `C^∞` map from
the open `m`-disk `OpenDisk m` into `X`. -/
def IsSmoothDiskFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (m : ℕ) (f : (Fin m → ℝ) → E) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (OpenDisk m) ∧ ∀ v ∈ OpenDisk m, f v ∈ X

/-- The proposed restricted notion from MO 444232: a smooth topological embedding of the
open `m`-disk `OpenDisk m` into `X` meeting every `G`-orbit in at most one point. -/
def IsRestrictedOrbitEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : ℝ → E → E) (X : Set E) (m : ℕ) (f : (Fin m → ℝ) → E) : Prop :=
  IsSmoothDiskFamily X m f ∧
  Topology.IsEmbedding (fun v : OpenDisk m => f v.1) ∧
  ∀ x ∈ X, ∀ v₁ ∈ OpenDisk m, ∀ v₂ ∈ OpenDisk m,
    f v₁ ∈ Orbit act x → f v₂ ∈ Orbit act x → f v₁ = f v₂

/-- `U ∩ X` is covered by the `G`-saturations of finitely many smooth disk families of
dimension at most `m`. -/
def CoveredBySmoothFamilies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : ℝ → E → E) (X U : Set E) (m : ℕ) : Prop :=
  ∃ (N : ℕ) (dims : Fin N → ℕ) (fs : ∀ i : Fin N, (Fin (dims i) → ℝ) → E),
    (∀ i, dims i ≤ m) ∧
    (∀ i, IsSmoothDiskFamily X (dims i) (fs i)) ∧
    (∀ x ∈ U ∩ X, ∃ i : Fin N, ∃ v ∈ OpenDisk (dims i), x ∈ Orbit act (fs i v))

/-- `U ∩ X` is covered by the `G`-saturations of finitely many restricted orbit embeddings
of dimension at most `m`. -/
def CoveredByRestrictedEmbeddings {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : ℝ → E → E) (X U : Set E) (m : ℕ) : Prop :=
  ∃ (N : ℕ) (dims : Fin N → ℕ) (fs : ∀ i : Fin N, (Fin (dims i) → ℝ) → E),
    (∀ i, dims i ≤ m) ∧
    (∀ i, IsRestrictedOrbitEmbedding act X (dims i) (fs i)) ∧
    (∀ x ∈ U ∩ X, ∃ i : Fin N, ∃ v ∈ OpenDisk (dims i), x ∈ Orbit act (fs i v))

/-- Arnold modality `m` at `x ∈ X`: some open neighborhood of `x` in `X` is covered by
finitely many smooth disk families of dimension `≤ m`, and no open neighborhood of `x` is
covered by finitely many smooth disk families of dimension `< m`. -/
def HasSmoothModality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : ℝ → E → E) (X : Set E) (x : E) (m : ℕ) : Prop :=
  (∃ U : Set E, IsOpen U ∧ x ∈ U ∧ CoveredBySmoothFamilies act X U m) ∧
  (∀ m' < m, ∀ U : Set E, IsOpen U → x ∈ U → ¬ CoveredBySmoothFamilies act X U m')

/-- Restricted modality `m` at `x ∈ X` using the MO 444232 restricted embedding notion. -/
def HasRestrictedModality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : ℝ → E → E) (X : Set E) (x : E) (m : ℕ) : Prop :=
  (∃ U : Set E, IsOpen U ∧ x ∈ U ∧ CoveredByRestrictedEmbeddings act X U m) ∧
  (∀ m' < m, ∀ U : Set E, IsOpen U → x ∈ U → ¬ CoveredByRestrictedEmbeddings act X U m')

/-- The embedded 2-torus `T² = S¹ × S¹ ⊂ ℝ⁴`. -/
def Torus2 : Set (ℝ × ℝ × ℝ × ℝ) :=
  { p | p.1 ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 }

/-- Smooth Lie group action of `ℝ` on `T² ⊂ ℝ⁴` by the irrational Kronecker flow with
slope `√2`. -/
noncomputable def kroneckerAct (t : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 * Real.cos t - p.2.1 * Real.sin t,
   p.1 * Real.sin t + p.2.1 * Real.cos t,
   p.2.2.1 * Real.cos (Real.sqrt 2 * t) - p.2.2.2 * Real.sin (Real.sqrt 2 * t),
   p.2.2.1 * Real.sin (Real.sqrt 2 * t) + p.2.2.2 * Real.cos (Real.sqrt 2 * t))

/-- Smooth Lie group action of `ℝ` on `ℝ²` by planar rotations. -/
noncomputable def rotAct (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos t - p.2 * Real.sin t,
   p.1 * Real.sin t + p.2 * Real.cos t)

theorem main :
    -- 1. `kroneckerAct` is a smooth Lie group action of `ℝ` preserving `T²`.
    (ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => kroneckerAct tp.1 tp.2) ∧
     (∀ p, kroneckerAct 0 p = p) ∧
     (∀ s t p, kroneckerAct (s + t) p = kroneckerAct s (kroneckerAct t p)) ∧
     (∀ t p, p ∈ Torus2 → kroneckerAct t p ∈ Torus2)) ∧
    -- 2. Every point of `T²` has Arnold smooth modality `1`.
    (∀ p ∈ Torus2, HasSmoothModality kroneckerAct Torus2 p 1) ∧
    -- 3. No continuous injective map from `B^m` (`m ≥ 1`) into `T²` meets every orbit at most once.
    (∀ m : ℕ, 1 ≤ m → ∀ f : (Fin m → ℝ) → (ℝ × ℝ × ℝ × ℝ),
      ContinuousOn f (OpenDisk m) →
      (∀ v ∈ OpenDisk m, f v ∈ Torus2) →
      Set.InjOn f (OpenDisk m) →
      ∃ v₁ ∈ OpenDisk m, ∃ v₂ ∈ OpenDisk m,
        f v₁ ≠ f v₂ ∧ f v₂ ∈ Orbit kroneckerAct (f v₁)) ∧
    -- 4. Under the MO 444232 restricted definition, no point of `T²` has any finite modality.
    (∀ p ∈ Torus2, ∀ m : ℕ, ¬ HasRestrictedModality kroneckerAct Torus2 p m) ∧
    -- 5. Positive contrast: for `rotAct` on `ℝ²`, every point has modality `1` under both notions.
    (ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ) => rotAct tp.1 tp.2) ∧
     (∀ p, rotAct 0 p = p) ∧
     (∀ s t p, rotAct (s + t) p = rotAct s (rotAct t p)) ∧
     (∀ p : ℝ × ℝ, HasSmoothModality rotAct Set.univ p 1 ∧
       HasRestrictedModality rotAct Set.univ p 1)) := by
  sorry

end OMA.S_mo_444232
