import Mathlib

/-!
# Causality of Killing vector fields in a Lorentzian Ricci flat spacetime

Source: https://mathoverflow.net/questions/483282
Credit: @qadmium
Conventions: the revised question includes Ricci flatness. The two named
regularity and causality hypotheses are smoothness and global hyperbolicity.
Spacetime dimension is unrestricted (at least two), signature (-,+,...,+).
Use Bernal and Sánchez, https://arxiv.org/abs/gr-qc/0611138, Theorem 3.2:
causality and compact causal diamonds. Smooth causal arcs in charts generate
causal reachability by piecewise replacement in convex normal neighborhoods.
The Killing field is globally defined; completeness of its flow is not required.
-/

namespace OMA.S_mo_483282

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ
noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def christoffel {n : ℕ} (g : Coefficients n) (x : Point n)
    (l i j : Fin n) : ℝ :=
  (∑ k, (g x)⁻¹ l k *
    (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
      partialAt (fun y => g y i j) x k)) / 2

abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Point n)

def SmoothAtlas {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      ContDiffAt ℝ ∞ (fun u => A b ((A a).symm u)) (A a x)

def IndexOne (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  ∃ B : Point (d + 1) ≃ₗ[ℝ] Point (d + 1), ∀ v w,
    (∑ i, ∑ j, g i j * v i * w j) =
      -(B v 0) * B w 0 + ∑ i : Fin d, B v i.succ * B w i.succ

def LorentzMetric {X : Type} [TopologicalSpace X] (d : ℕ)
    (A : Atlas (d + 1) X) (g : X → Coefficients (d + 1)) : Prop :=
  (∀ a i j, ContDiffOn ℝ ∞ (fun u => g a u i j) (A a).target) ∧
  (∀ a, ∀ u ∈ (A a).target, IndexOne d (g a u)) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    ∀ i j, g a (A a x) i j =
      ∑ k, ∑ l, g b (A b x) k l *
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def VectorField (A : Atlas n X) (V : X → Point n → Point n) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (V a) (A a).target) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    V b (A b x) = fderiv ℝ (fun u => A b ((A a).symm u)) (A a x) (V a (A a x))

noncomputable def pairing (G : Matrix (Fin n) (Fin n) ℝ) (u v : Point n) : ℝ :=
  ∑ i, ∑ j, G i j * u i * v j

noncomputable def normSq (A : Atlas n X) (g : X → Coefficients n)
    (V : X → Point n → Point n) (p : X) : ℝ :=
  pairing (g p (A p p)) (V p (A p p)) (V p (A p p))

def FutureArc (A : Atlas n X) (g : X → Coefficients n)
    (T : X → Point n → Point n) (p q : X) : Prop :=
  ∃ a : X, ∃ c : ℝ → Point n,
    (A a).symm (c 0) = p ∧ (A a).symm (c 1) = q ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ (A a).target ∧ ContDiffAt ℝ ∞ c t ∧
      pairing (g a (c t)) (deriv c t) (deriv c t) ≤ 0 ∧
      pairing (g a (c t)) (deriv c t) (T a (c t)) < 0

def GloballyHyperbolic (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  ∃ T, VectorField A T ∧ (∀ p, normSq A g T p < 0) ∧
    let J := Relation.ReflTransGen (FutureArc A g T)
    (∀ p q, J p q → J q p → p = q) ∧
    ∀ p q, IsCompact {z | J p z ∧ J z q}

def RicciFlat (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  ∀ a, ∀ x ∈ (A a).target, ∀ i j : Fin n,
    let Γ := christoffel (g a)
    (∑ k, (partialAt (fun y => Γ y k i j) x k -
      partialAt (fun y => Γ y k k j) x i +
      ∑ l, (Γ x k k l * Γ x l i j - Γ x k i l * Γ x l k j))) = 0

def Killing (A : Atlas n X) (g : X → Coefficients n) (V : X → Point n → Point n) : Prop :=
  VectorField A V ∧
  ∀ a, ∀ x ∈ (A a).target, ∀ i j : Fin n,
    (∑ k, (V a x k * partialAt (fun y => g a y i j) x k +
      g a x k j * partialAt (fun y => V a y k) x i +
      g a x i k * partialAt (fun y => V a y k) x j)) = 0

theorem main :
    ∃ (d : ℕ) (_ : 0 < d) (M : Type) (_t : TopologicalSpace M),
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      ∃ (A : Atlas (d + 1) M) (g : M → Coefficients (d + 1))
        (V : M → Point (d + 1) → Point (d + 1)),
        SmoothAtlas A ∧ LorentzMetric d A g ∧ RicciFlat A g ∧
        GloballyHyperbolic A g ∧ Killing A g V ∧
        ∃ U W : Set M, IsOpen U ∧ U.Nonempty ∧ IsOpen W ∧ W.Nonempty ∧
          (∀ p ∈ U, V p (A p p) ≠ 0 ∧ normSq A g V p = 0) ∧
          ((∀ p ∈ W, normSq A g V p < 0) ∨ (∀ p ∈ W, 0 < normSq A g V p)) := by
  sorry

end OMA.S_mo_483282
