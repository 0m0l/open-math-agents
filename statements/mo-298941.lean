import Mathlib

namespace OMA.S_mo_298941

open Set
open scoped Manifold ContDiff

abbrev Coordinates (d : ℕ) := Fin d → ℂ

noncomputable abbrev complexModel (d : ℕ) := 𝓘(ℂ, Coordinates d)

section Manifolds

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]

/-- A chart compatible with the complex atlas. -/
def IsHolomorphicChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] (e : OpenPartialHomeomorph M (Coordinates d)) : Prop :=
  ContMDiffOn (complexModel d) (complexModel d) ω e e.source ∧
    ContMDiffOn (complexModel d) (complexModel d) ω e.symm e.target

abbrev NormalIndex (d r : ℕ) := {i : Fin d // i.val < r}

/-- Normal projective coordinates in the chart where coordinate j is normalized to one. -/
def direction {r : ℕ} (j : NormalIndex d r) (w : Coordinates d) (i : NormalIndex d r) : ℂ :=
  if i = j then 1 else w i.val

/-- Local formula for the blow-down in the projective chart indexed by j. -/
def blowDown {r : ℕ} (j : NormalIndex d r) (w : Coordinates d) : Coordinates d :=
  fun i => if i.val < r ∧ i ≠ j.val then w j.val * w i else w i

/-- The affine charts of the blow-up over one adapted coordinate neighborhood. -/
def IsLocalBlowUp {r : ℕ} (π : Y → X)
    (e : OpenPartialHomeomorph X (Coordinates d))
    (b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)) : Prop :=
  (⋃ j, (b j).source) = π ⁻¹' e.source ∧
  (∀ j, IsHolomorphicChart (b j) ∧ (b j).target = blowDown j ⁻¹' e.target ∧
    ∀ y ∈ (b j).source, e (π y) = blowDown j (b j y)) ∧
  ∀ j k y, y ∈ (b j).source →
    (y ∈ (b k).source ↔ direction j (b j y) k ≠ 0) ∧
    (y ∈ (b k).source → ∀ i,
      direction k (b k y) i * direction j (b j y) k = direction j (b j y) i)

/-- The complex blow-up, given by its local model along the center and its inverse off it. -/
structure IsBlowUp (V : Set X) (r : ℕ) (π : Y → X) : Prop where
  holomorphic : ContMDiff (complexModel d) (complexModel d) ω π
  offCenter : ∃ inverse : X → Y,
    ContMDiffOn (complexModel d) (complexModel d) ω inverse Vᶜ ∧
    (∀ x ∉ V, π (inverse x) = x) ∧ (∀ y, π y ∉ V → inverse (π y) = y)
  atCenter : ∀ x ∈ V, r ≤ d ∧
    ∃ e : OpenPartialHomeomorph X (Coordinates d), x ∈ e.source ∧ IsHolomorphicChart e ∧
      (∀ z ∈ e.source, z ∈ V ↔ ∀ j : NormalIndex d r, e z j.val = 0) ∧
      ∃ b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d), IsLocalBlowUp π e b

/-- A holomorphic line bundle presented by local frames. The change g i j takes frame i
to g i j times frame j. -/
structure HolomorphicLineBundle (d : ℕ) (M : Type*) (ι : Type*)
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M] where
  U : ι → Set M
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ p, ∃ i, p ∈ U i
  g : ι → ι → M → ℂ
  holomorphic : ∀ i j, ContMDiffOn (complexModel d) 𝓘(ℂ) ω (g i j) (U i ∩ U j)
  nonzero : ∀ i j p, p ∈ U i → p ∈ U j → g i j p ≠ 0
  cocycle : ∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g i k p = g i j p * g j k p

/-- The ideal line bundle of a smooth hypersurface, in frames that are local defining
functions with simple zeros. -/
def IsDivisorIdeal {ι : Type*} (A : HolomorphicLineBundle d Y ι) (E : Set Y) : Prop :=
  ∃ f : ι → Y → ℂ,
    (∀ i, ContMDiffOn (complexModel d) 𝓘(ℂ) ω (f i) (A.U i)) ∧
    (∀ i y, y ∈ A.U i →
      (f i y = 0 ↔ y ∈ E) ∧ (y ∈ E → mfderiv (complexModel d) 𝓘(ℂ) (f i) y ≠ 0)) ∧
    ∀ i j y, y ∈ A.U i → y ∈ A.U j → f i y = A.g i j y * f j y

/-- In complex coordinates, four times the Levi form of a real weight in direction v. -/
noncomputable def levi {d : ℕ} (φ : Coordinates d → ℝ) (p v : Coordinates d) : ℝ :=
  iteratedFDeriv ℝ 2 φ p ![v, v] +
    iteratedFDeriv ℝ 2 φ p ![Complex.I • v, Complex.I • v]

/-- Positivity of a bundle presented by local frames. Its metric has squared frame norms
exp(-φ i), and its curvature is positive exactly when the local weights have positive Levi form. -/
def IsPositive {ι : Type*} (U : ι → Set X) (g : ι → ι → X → ℂ) : Prop :=
  ∃ φ : ι → X → ℝ,
    (∀ i j p, p ∈ U i → p ∈ U j → φ i p = φ j p - Real.log (‖g i j p‖ ^ 2)) ∧
    ∀ i p, p ∈ U i →
      let e := chartAt (Coordinates d) p
      let weight := φ i ∘ e.symm
      ContDiffOn ℝ ∞ weight (e.target ∩ e.symm ⁻¹' U i) ∧
        ∀ v : Coordinates d, v ≠ 0 → 0 < levi weight (e p) v

/--
Mohan Swaminathan, Proof of Chow's theorem in special case.
https://mathoverflow.net/questions/298941

For a positive line bundle L on a compact complex manifold X and the blow-up π along a
compact complex submanifold V of codimension at least two, the line bundle
π*(L^{⊗ n}) ⊗ O(-E) is positive for every sufficiently large n, where E = π⁻¹(V).

The sentence beginning *If V is of codimension ≥ 2* supplies the codimension range
and the complex blow-up, encoded by adapted coordinates and the standard affine
charts of the projective normal directions. The point outside V comes from the
initial setup beginning *I want to show the following*. Its term *complex
manifold* uses finite-dimensional boundaryless charts and the usual Hausdorff
and second countable topology. Compactness is assumed for X and V as in that setup.
In the final question, *is L̃ positive for n ≫ 0?*, positivity means existence
of a smooth Hermitian metric of positive Chern curvature, expressed using the
Levi form of minus the logarithm of each squared frame norm. The identification
O(E)|ₑ = NₑY uses the reduced exceptional divisor, so O(-E) is presented by the
ideal generated by local equations with simple zeros. The common refinement of
the two frame covers gives the product of the pulled-back nth powers of the
transitions of L and the transitions of the ideal. The nonnegative integers
index tensor powers. The lower bound comes after the geometric data, as in
*positive for n ≫ 0*.

Not stated here: the section-separation goal and the codimension-one argument,
which motivate the final positivity question.

The thread's comment points to the proof in Demailly, Complex Analytic and
Differential Geometry, VII (12.4)(b), p. 357.
https://mathoverflow.net/questions/298941#comment1143759_298941

Controls: for the local blow-up of ℂ³ along the third coordinate axis, checked
that (t, 2i, 5) and (1/(2i), 2it, 5) have the same blow-down and proportional
normal directions at t = 0 and t = 3. The squared ideal frame norms 1/5 and 4/5
have ratio |2i|², agreeing with the ratio of the defining equations in the
second and first charts squared in modulus. In the fiber direction, centered differences with
step 10⁻⁴ for the weight log(1 + |z|²) at zero gave 3.99999998, agreeing with
the Hessian sum 4. For transitions 2 and 3 with n = 2, the squared norm of the
product transition and the product of the squared norms both gave 144.
-/
theorem main :
    ∀ {d r : ℕ} (_ : 2 ≤ r)
      (X Y : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (Coordinates d) X] [IsManifold (complexModel d) ω X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [ChartedSpace (Coordinates d) Y] [IsManifold (complexModel d) ω Y]
      (V : Set X) (_ : IsCompact V) (x : X) (_ : x ∉ V)
      (π : Y → X) (_ : IsBlowUp (d := d) V r π)
      {ι κ : Type*} (L : HolomorphicLineBundle d X ι) (A : HolomorphicLineBundle d Y κ)
      (_ : IsPositive (d := d) L.U L.g) (_ : IsDivisorIdeal A (π ⁻¹' V)),
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsPositive (d := d) (fun i : ι × κ => π ⁻¹' L.U i.1 ∩ A.U i.2)
        (fun i j y => L.g i.1 j.1 (π y) ^ n * A.g i.2 j.2 y) := by
  sorry

end Manifolds

end OMA.S_mo_298941
