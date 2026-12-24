import Mathlib

/-!
# vanishing theorem for Nakano k-positive vector bundles ?

Source: https://mathoverflow.net/questions/41155
Credit: @qadmium
Conventions: the question explicitly uses Nakano positivity of the exterior power with its induced Hermitian metric (1 ≤ k ≤ rank). For curvature and Dolbeault conventions see Q. Yang, arXiv:1007.1714, (2.2), (2.11) and Theorem 2.2. The conclusion is for the original bundle. Degree q + 1 runs through all positive cohomological degrees. On a compact manifold finite covers suffice for Čech cohomology.
-/

namespace OMA.S_mo_41155

open Set
open scoped ContDiff ComplexOrder

abbrev E (n : ℕ) := Fin n → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (E n)
abbrev Frames (r : ℕ) (X : Type) := X → X → X → Mat r

variable {n r : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ x, x ∈ (A x).source) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)

def BundleData (A : Atlas n X) (G : Frames r X) : Prop :=
  (∀ i x, x ∈ (A i).source → G i i x = 1) ∧
  (∀ i j k x, x ∈ (A i).source → x ∈ (A j).source → x ∈ (A k).source →
    G j k x * G i j x = G i k x) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ s t,
    DifferentiableAt ℂ (fun z => G i j ((A i).symm z) s t) (A i x)

def HasKahlerForm (B : Atlas n X) : Prop :=
  ∃ F : X → E n → ContinuousAlternatingMap ℝ (E n) ℝ (Fin 2),
    (∀ a, ContDiffOn ℝ ∞ (F a) (B a).target) ∧
    (∀ a b x, x ∈ (B a).source → x ∈ (B b).source →
      let T := fun u => B b ((B a).symm u)
      F a (B a x) = (F b (B b x)).compContinuousLinearMap (fderiv ℝ T (B a x))) ∧
    ∀ a, ∀ u ∈ (B a).target,
      extDeriv (F a) u = 0 ∧
      (∀ v w, F a u ![Complex.I • v, Complex.I • w] = F a u ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < F a u ![v, Complex.I • v]

abbrev MinorIndex (r k : ℕ) := {s : Finset (Fin r) // s.card = k}
abbrev HermitianData (n r : ℕ) (X : Type) := X → E n → Mat r

def BundleMetric (A : Atlas n X) (G : Frames r X) (h : HermitianData n r X) : Prop :=
  (∀ i, ∀ a b, ContDiffOn ℝ ∞ (fun z => h i z a b) (A i).target) ∧
  (∀ i, ∀ z ∈ (A i).target, (h i z).PosDef) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    h i (A i x) = (G i j x).conjTranspose * h j (A j x) * G i j x

noncomputable def exteriorGram (k : ℕ) (H : Mat r) :
    Matrix (MinorIndex r k) (MinorIndex r k) ℂ :=
  fun a b => (H.submatrix (a.val.orderEmbOfFin a.property) (b.val.orderEmbOfFin b.property)).det

noncomputable def partialZ (f : E n → ℂ) (z : E n) (j : Fin n) : ℂ :=
  let D := fderiv ℝ f z
  (D (Pi.single j 1) - Complex.I * D (Pi.single j Complex.I)) / 2

noncomputable def partialBar (f : E n → ℂ) (z : E n) (j : Fin n) : ℂ :=
  let D := fderiv ℝ f z
  (D (Pi.single j 1) + Complex.I * D (Pi.single j Complex.I)) / 2

noncomputable def loweredCurvature {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : E n → Matrix ι ι ℂ) (z : E n) (i j : Fin n) : Matrix ι ι ℂ :=
  let d : Matrix ι ι ℂ := fun a b => partialZ (fun y => H y a b) z i
  let e : Matrix ι ι ℂ := fun a b => partialBar (fun y => H y a b) z j
  let ed : Matrix ι ι ℂ := fun a b =>
    partialBar (fun w => partialZ (fun y => H y a b) w i) z j
  e * (H z)⁻¹ * d - ed

def ExteriorNakanoPositive (k : ℕ) (A : Atlas n X) (h : HermitianData n r X) : Prop :=
  ∀ p, ∀ z ∈ (A p).target, ∀ u : Fin n → MinorIndex r k → ℂ, u ≠ 0 →
    let H := fun y => exteriorGram k (h p y)
    0 < (∑ i, ∑ j, ∑ a, ∑ b,
      star (u j a) * loweredCurvature H z i j a b * u i b).re

abbrev Cochain (r m q : ℕ) (X : Type) := (Fin (q + 1) → Fin m) → X → E r

def Cover {m : ℕ} (U : Fin m → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ ∀ x, ∃ i, x ∈ U i

def HolomorphicTop {m q : ℕ} (A : Atlas n X) (G : Frames r X)
    (U : Fin m → Set X) (c : Cochain r m q X) : Prop :=
  ∀ I i x, x ∈ (A i).source → (∀ j, x ∈ U (I j)) →
    DifferentiableAt ℂ (fun z =>
      let y := (A i).symm z
      let T := fun w => A y ((A i).symm w)
      LinearMap.det (fderiv ℂ T z).toLinearMap • (G y i y).mulVec (c I y)) (A i x)

noncomputable def coboundary {m q : ℕ} (c : Cochain r m q X) : Cochain r m (q + 1) X :=
  fun I x => ∑ j : Fin (q + 2), ((-1 : ℂ) ^ j.val) • c (I ∘ j.succAbove) x

def TopCohomologyVanishes (A : Atlas n X) (G : Frames r X) (q : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X), Cover U →
    ∀ c : Cochain r m (q + 1) X, HolomorphicTop A G U c →
      (∀ I x, (∀ j, x ∈ U (I j)) → coboundary c I x = 0) →
        ∃ (l : ℕ) (V : Fin l → Set X) (a : Fin l → Fin m),
          Cover V ∧ (∀ i, V i ⊆ U (a i)) ∧
          ∃ b : Cochain r l q X, HolomorphicTop A G V b ∧
            ∀ I x, (∀ j, x ∈ V (I j)) → c (a ∘ I) x = coboundary b I x

theorem main :
    ∀ (n r k : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (A : Atlas n X) (G : Frames r X) (h : HermitianData n r X),
      1 ≤ k → k ≤ r → ComplexAtlas A → HasKahlerForm A → BundleData A G →
      BundleMetric A G h → ExteriorNakanoPositive k A h →
      ∀ q : ℕ, k ≤ q + 1 → TopCohomologyVanishes A G q := by
  sorry

end OMA.S_mo_41155
