import Mathlib

/-!
# Elliptic threefolds with infinitely many sections

Source: https://mathoverflow.net/questions/447210
Credit: @qadmium
Conventions: Grassi et al., arXiv:2603.24666v3, Definition 2.5 (elliptic general fiber;
the discriminant is the reduced locus of bad fibers). No prescribed section or flatness
hypothesis is added. Regular fibers are compact complex curves; a real two-torus has genus one.
Charts on the base can be chosen adapted to the smooth discriminant. Rational sections
(arXiv:math/0112259, Definition 2.3) are expressed by homogeneous coordinates, with a
nonzero minor at a common point witnessing distinctness. Projective embeddings and maps
between smooth projective varieties may be described holomorphically by Chow's theorem.
RankOne uses the rank of the Chern class image (arXiv:1310.3402, §1): modulo topological
triviality a positive power of each line bundle is an integral power of the hyperplane class.
Irregularity is h⁰ of holomorphic one-forms (arXiv:0912.4040, after Corollary B).
The optional condition on plurigenera is recorded as Bonus; main asks the unqualified question.
-/

namespace OMA.S_mo_447210

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coord n)

variable {n r t : ℕ} {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

def ProjectiveCharts (A : Atlas n X) (Z : X → Coord (r + 1)) : Prop :=
  (∀ x, x ∈ (A x).source) ∧
  (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)) ∧
  (∀ x, ∃ j, Z x j ≠ 0) ∧
  (∀ x y, ∀ a : ℂ, a ≠ 0 → Z x = a • Z y → x = y) ∧
  ∀ j, IsOpen {x | Z x j ≠ 0} ∧
    ∀ i x, x ∈ (A i).source → Z x j ≠ 0 →
      let ratio := fun z : Coord n => fun k =>
        Z ((A i).symm z) k / Z ((A i).symm z) j
      DifferentiableAt ℂ ratio (A i x) ∧ Function.Injective (fderiv ℂ ratio (A i x))

def RankOne (B : Atlas 2 S) (W : S → Coord (t + 1)) : Prop :=
  ∀ (U : S → Set S) (j : S → Fin (t + 1)) (a : S → S → S → ℂ),
    (∀ i, IsOpen (U i) ∧ i ∈ U i ∧ U i ⊆ (B i).source ∧ ∀ s ∈ U i, W s (j i) ≠ 0) →
    (∀ i k s, s ∈ U i ∩ U k → a i k s ≠ 0 ∧
      DifferentiableAt ℂ (fun z => a i k ((B i).symm z)) (B i s)) →
    (∀ i k l s, s ∈ U i ∩ U k ∩ U l → a i l s = a k l s * a i k s) →
    ∃ (d : ℕ) (m : ℤ) (b : S → S → ℂ), 0 < d ∧
      (∀ i, ContinuousOn (b i) (U i) ∧ ∀ s ∈ U i, b i s ≠ 0) ∧
      ∀ i k s, s ∈ U i ∩ U k →
        b k s * a i k s ^ d = (W s (j i) / W s (j k)) ^ m * b i s

def IrregularityZero (A : Atlas 3 X) : Prop :=
  ∀ w : X → Coord 3 → (Coord 3 →L[ℂ] ℂ),
    (∀ i, DifferentiableOn ℂ (w i) (A i).target) →
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      ∀ v, w i (A i x) v =
        w j (A j x) (fderiv ℂ (fun z => A j ((A i).symm z)) (A i x) v)) →
    ∀ i z, z ∈ (A i).target → w i z = 0

def NonnegativeKodaira (A : Atlas 3 X) : Prop :=
  ∃ (m : ℕ) (s : X → Coord 3 → ℂ), 0 < m ∧
    (∀ i, DifferentiableOn ℂ (s i) (A i).target) ∧
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      s i (A i x) = s j (A j x) *
        (LinearMap.det (fderiv ℂ (fun z => A j ((A i).symm z)) (A i x)).toLinearMap) ^ m) ∧
    ∃ x, s x (A x x) ≠ 0

def Elliptic (A : Atlas 3 X) (B : Atlas 2 S) (f : X → S) : Prop :=
  let g := fun i j z => B j (f ((A i).symm z))
  let D := {s : S | ∃ x, f x = s ∧
    ¬ Function.Surjective (fderiv ℂ (g x s) (A x x))}
  Continuous f ∧ Function.Surjective f ∧
  (∀ i j x, x ∈ (A i).source → f x ∈ (B j).source →
    DifferentiableAt ℂ (g i j) (A i x)) ∧
  Dense Dᶜ ∧
  (∀ s, s ∉ D → Nonempty ({x : X | f x = s} ≃ₜ (Circle × Circle))) ∧
  ∀ s ∈ D, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧ U ⊆ (B s).source ∧
    ((∀ y ∈ U, y ∈ D ↔ y = s) ∨
      (∀ y ∈ U, y ∈ D ↔ B s y 0 = B s s 0))

def InfiniteSections (Z : X → Coord (r + 1)) (W : S → Coord (t + 1)) (f : X → S) : Prop :=
  ∃ P : ℕ → Fin (r + 1) → MvPolynomial (Fin (t + 1)) ℂ,
    let v := fun i s k => MvPolynomial.eval (W s) (P i k)
    (∀ i, ∃ d, ∀ k, (P i k).IsHomogeneous d) ∧
    (∀ i s, v i s ≠ 0 → ∃ x, f x = s ∧ ∃ a : ℂ, a ≠ 0 ∧ v i s = a • Z x) ∧
    ∀ i j, i ≠ j → ∃ s k l, v i s k * v j s l ≠ v i s l * v j s k

def Example (bonus : Bool) : Prop :=
  ∃ (X S : Type) (_tx : TopologicalSpace X) (_ts : TopologicalSpace S),
    T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    T2Space S ∧ CompactSpace S ∧ ConnectedSpace S ∧
    ∃ (A : Atlas 3 X) (B : Atlas 2 S) (r t : ℕ)
      (Z : X → Coord (r + 1)) (W : S → Coord (t + 1)) (f : X → S),
      ProjectiveCharts A Z ∧ ProjectiveCharts B W ∧ Elliptic A B f ∧
      RankOne B W ∧ IrregularityZero A ∧ InfiniteSections Z W f ∧
      (bonus = true → NonnegativeKodaira A)

def Bonus : Prop := Example true

theorem main : Example false := by
  sorry

end OMA.S_mo_447210
