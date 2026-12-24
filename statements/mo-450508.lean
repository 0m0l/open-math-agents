import Mathlib

/-!
# Irrational Fano threefold whose intermediate Jacobian is Jacobian of curve

Source: https://mathoverflow.net/questions/450508
Credit: @qadmium
Use the edited smooth Fano question, also arXiv:2611.37782, Question 1.2 and Remark 1.5.
An anticanonical power embeds X; a generically injective rational parametrization is birational over ℂ.
Ordered Čech cochains on a good cover compute integral cohomology with its cup product. Complex coboundaries test equality modulo torsion. Local de Rham primitives descend via successive differences to the constant cocycle; insertion of i in each slot detects type (2,1) in degree three. On curves use holomorphic primitives.
ProductTest compares the two integral generating families. Cup duality identifies their relations. The top generators allow either sign; Hodge positivity fixes the relative signs on each nonzero factor. This compares principal polarizations as well as complex structures: see Benoist–Wittenberg arXiv:1903.08015, pp. 7 and 10–11, and arXiv:1412.8499, Theorem 3.
-/

namespace OMA.S_mo_450508

open scoped ContDiff

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coord n)
abbrev LocalFunctions (n : ℕ) (X : Type) := X → Coord n → ℂ

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ x : X, x ∈ (A x).source) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)

def AnticanonicalSection (A : Atlas n X) (m : ℕ) (s : LocalFunctions n X) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (A i).target) ∧
  (∀ i z, z ∉ (A i).target → s i z = 0) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    let T := fun z => A j ((A i).symm z)
    s j (A j x) = s i (A i x) * LinearMap.det (fderiv ℂ T (A i x)).toLinearMap ^ m

def ProjectiveModel (A : Atlas n X) (m r : ℕ) (s : Fin (r + 1) → LocalFunctions n X) : Prop :=
  0 < m ∧ (∀ j, AnticanonicalSection A m (s j)) ∧
  (∀ x y : X, ∀ a : ℂ, a ≠ 0 →
    (∀ j, s j x (A x x) = a * s j y (A y y)) → x = y) ∧
  ∀ x : X, ∃ j : Fin (r + 1), s j x (A x x) ≠ 0 ∧
    Function.Injective (fderiv ℂ
      (fun z : Coord n => fun k => s k x z / s j x z) (A x x))

def RationalModel (A : Atlas 3 X) {r : ℕ} (s : Fin (r + 1) → LocalFunctions 3 X) : Prop :=
  ∃ (p : Fin (r + 1) → MvPolynomial (Fin 3) ℂ) (h : MvPolynomial (Fin 3) ℂ),
    (∃ u, MvPolynomial.eval u h ≠ 0) ∧
    (∀ u, MvPolynomial.eval u h ≠ 0 →
      ∃ (x : X) (a : ℂ), a ≠ 0 ∧ ∀ j, MvPolynomial.eval u (p j) = a * s j x (A x x)) ∧
    ∀ u v, MvPolynomial.eval u h ≠ 0 → MvPolynomial.eval v h ≠ 0 →
      ∀ a : ℂ, a ≠ 0 → (∀ j, MvPolynomial.eval u (p j) = a * MvPolynomial.eval v (p j)) → u = v

def overlap (A : Atlas n X) {m : ℕ} (I : Fin m → X) : Set X :=
  {x | ∀ i, x ∈ (A (I i)).source}

def Good (A : Atlas n X) : Prop :=
  ComplexAtlas A ∧ ∀ (k : ℕ) (I : Fin (k + 1) → X),
    (overlap A I).Nonempty → ContractibleSpace (overlap A I)

abbrev Cech (X : Type) (k : ℕ) (R : Type) := (Fin (k + 1) → X) → R

def ClosedZ (A : Atlas n X) {k : ℕ} (z : Cech X k ℤ) : Prop :=
  ∀ I : Fin (k + 2) → X, (overlap A I).Nonempty →
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val * z (I ∘ i.succAbove) = 0

def ZeroClass (A : Atlas n X) {k : ℕ} (z : Cech X (k + 1) ℤ) : Prop :=
  ∃ b : Cech X k ℂ, ∀ I : Fin (k + 2) → X, (overlap A I).Nonempty →
    ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * b (I ∘ i.succAbove) = (z I : ℂ)

def Generator (A : Atlas n X) {k : ℕ} (u : Cech X (k + 1) ℤ) : Prop :=
  ClosedZ A u ∧ ∀ z : Cech X (k + 1) ℤ, ClosedZ A z →
    ∃ t : ℤ, ZeroClass A (k := k) (fun I => z I - t * u I)

def Pairing (A : Atlas n X) {k : ℕ} (u : Cech X (k + 1) ℤ)
    (a b : Cech X n ℤ) (t : ℤ) : Prop :=
  ∃ _h : k + 1 = 2 * n, ZeroClass A (k := k) (fun I =>
    a (fun j => I ⟨j.val, by omega⟩) * b (fun j => I ⟨n + j.val, by omega⟩) - t * u I)

def HasType10 (A : Atlas 1 X) (z : Cech X 1 ℂ) : Prop :=
  ∃ b : LocalFunctions 1 X, (∀ i, DifferentiableOn ℂ (b i) (A i).target) ∧
    ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      b j (A j x) - b i (A i x) = z ![i, j]

abbrev V := Coord 3
abbrev Form (k : ℕ) := V → V [⋀^Fin k]→L[ℝ] ℂ

def HasType21 (A : Atlas 3 X) (z : Cech X 3 ℂ) : Prop :=
  let W := fun i j : X => (A i).target ∩ (A i).symm ⁻¹' (A j).source
  let D := fun i j x : X => fderiv ℝ (fun w => A j ((A i).symm w)) (A i x)
  ∃ (b : X → Form 2) (c : X → X → Form 1) (h : X → X → X → V → ℂ),
    (∀ i, ContDiffOn ℝ ∞ (b i) (A i).target) ∧
    (∀ i j, ContDiffOn ℝ ∞ (c i j) (W i j)) ∧
    (∀ i j k, ContDiffOn ℝ ∞ (h i j k) (W i j ∩ W i k)) ∧
    (∀ i x, x ∈ (A i).target → ∀ v : Fin 3 → V,
      let a := extDeriv (b i) x
      (∑ l, a (Function.update v l (Complex.I • v l))) = Complex.I * a v) ∧
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      extDeriv (c i j) (A i x) =
        (b j (A j x)).compContinuousLinearMap (D i j x) - b i (A i x)) ∧
    (∀ i j k x, x ∈ (A i).source → x ∈ (A j).source → x ∈ (A k).source → ∀ v : V,
      fderiv ℝ (h i j k) (A i x) v =
        c j k (A j x) ![D i j x v] - c i k (A i x) ![v] + c i j (A i x) ![v]) ∧
    (∀ i j k l x, x ∈ (A i).source → x ∈ (A j).source → x ∈ (A k).source →
      x ∈ (A l).source → h j k l (A j x) - h i k l (A i x) +
        h i j l (A i x) - h i j k (A i x) = z ![i, j, k, l])

def combined {m k : ℕ} (L : Fin m → Cech X k ℤ)
    (v : Fin m → ℂ) : Cech X k ℂ :=
  fun I => ∑ j, v j * (L j I : ℂ)

def ProductTest (A : Atlas 3 X) {r : ℕ} (Y : Fin r → Type)
    [∀ i, TopologicalSpace (Y i)] (B : ∀ i, Atlas 1 (Y i)) : Prop :=
  (∀ i, CompactSpace (Y i) ∧ T2Space (Y i) ∧ ConnectedSpace (Y i) ∧ Good (B i)) ∧
  ∃ (m : ℕ) (L : Fin m → Cech X 3 ℤ) (K : ∀ i, Fin m → Cech (Y i) 1 ℤ)
    (u : Cech X 6 ℤ) (v : ∀ i, Cech (Y i) 2 ℤ),
    (∀ j, ClosedZ A (L j)) ∧ (∀ i j, ClosedZ (B i) (K i j)) ∧
    (∀ z : Cech X 3 ℤ, ClosedZ A z → ∃ b : Fin m → ℤ,
      ZeroClass A (k := 2) (fun I => z I - ∑ j, b j * L j I)) ∧
    (∀ z : ∀ i, Cech (Y i) 1 ℤ, (∀ i, ClosedZ (B i) (z i)) → ∃ b : Fin m → ℤ,
      ∀ i, ZeroClass (B i) (k := 0) (fun I => z i I - ∑ j, b j * K i j I)) ∧
    Generator A u ∧ (∀ i, Generator (B i) (v i)) ∧
    (∀ j k, ∃ t : Fin r → ℤ, Pairing A u (L j) (L k) (∑ i, t i) ∧
      ∀ i, Pairing (B i) (v i) (K i j) (K i k) (t i)) ∧
    ∀ z : Fin m → ℂ, HasType21 A (combined L z) ↔
      ∀ i, HasType10 (B i) (combined (K i) z)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      ∃ (A : Atlas 3 X) (m r : ℕ) (s : Fin (r + 1) → LocalFunctions 3 X),
        Good A ∧ ProjectiveModel A m r s ∧ ¬ RationalModel A s ∧
        ∃ (l : ℕ) (Y : Fin l → Type) (T : ∀ i, TopologicalSpace (Y i)),
          letI : ∀ i, TopologicalSpace (Y i) := T
          ∃ B : ∀ i, Atlas 1 (Y i), ProductTest A Y B := by
  sorry

end OMA.S_mo_450508
