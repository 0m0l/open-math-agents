import Mathlib

/-!
# Simplicial volume of singular 3-manifolds

Source: https://mathoverflow.net/questions/496403
Credit: @qadmium
Conventions: oriented simplicial face pairings and vertex truncation as in Petri and Raimbault, arXiv:2009.11923, §§2.1–2.2. Each handlebody is a rectangle with g open square holes times a closed interval. Its entire boundary is attached. Use the real singular norm of the fundamental class (Bucher, Frigerio and Pagliantini, arXiv:1208.0545, Definition 1.1).
-/

namespace OMA.S_mo_496403

open scoped Classical Manifold ContDiff

noncomputable section

abbrev Truncated :=
  {x : ↥(stdSimplex ℝ (Fin 4)) // ∀ j, x.val j ≤ 2 / 3}

abbrev Face (n : ℕ) := Fin n × Fin 4

variable {n : ℕ}

def Oriented (p : Face n → Face n) (v : Face n → Equiv.Perm (Fin 4)) : Prop :=
  Function.Involutive p ∧ ∀ f, p f ≠ f ∧ v f f.2 = (p f).2 ∧
    v (p f) = (v f)⁻¹ ∧ Equiv.Perm.sign (v f) = -1

def Across (p : Face n → Face n) (v : Face n → Equiv.Perm (Fin 4))
    (x y : Fin n × Truncated) : Prop :=
  ∃ j : Fin 4, x.2.val.val j = 0 ∧ y.1 = (p (x.1, j)).1 ∧
    y.2.val = stdSimplex.map (v (x.1, j)) x.2.val

def cutFaces (n : ℕ) : Set (Fin n × Truncated) :=
  {x | ∃ j, x.2.val.val j = 2 / 3}

abbrev V := Fin 3 → ℝ

def handlebody (g : ℕ) : Set V :=
  {x | x 0 ∈ Set.Icc 0 (3 * (g : ℝ) + 1) ∧ x 1 ∈ Set.Icc 0 3 ∧ x 2 ∈ Set.Icc 0 1 ∧
    ∀ i : Fin g, ¬ (x 0 ∈ Set.Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ∧
      x 1 ∈ Set.Ioo 1 2)}

abbrev Caps {m : ℕ} (g : Fin m → ℕ) :=
  {a : Fin m × V // a.2 ∈ handlebody (g a.1)}

def capBoundary {m : ℕ} (g : Fin m → ℕ) : Set (Caps g) :=
  {a | a.val.2 ∈ frontier (handlebody (g a.val.1))}

def Filling (p : Face n → Face n) (v : Face n → Equiv.Perm (Fin 4))
    (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (q : C(Fin n × Truncated, M)) (m : ℕ) (g : Fin m → ℕ) (h : C(Caps g, M)),
    (∀ x y, q x = q y ↔ Relation.EqvGen (Across p v) x y) ∧ Function.Injective h ∧
    Set.range q ∪ Set.range h = Set.univ ∧
    Set.range q ∩ Set.range h = q '' cutFaces n ∧ q '' cutFaces n = h '' capBoundary g

abbrev Simplex (X : Type) [TopologicalSpace X] (d : ℕ) :=
  C(↥(stdSimplex ℝ (Fin (d + 1))), X)

abbrev Chains (R X : Type) [Zero R] [TopologicalSpace X] (d : ℕ) :=
  Simplex X d →₀ R

variable {X : Type} [TopologicalSpace X] {d : ℕ}

def face (σ : Simplex X (d + 1)) (i : Fin (d + 2)) : Simplex X d :=
  σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

def boundary {R : Type} [CommRing R] : Chains R X (d + 1) →ₗ[R] Chains R X d :=
  Finsupp.linearCombination R fun σ =>
    ∑ i : Fin (d + 2), Finsupp.single (face σ i) ((-1 : R) ^ i.val)

def Avoids (x : X) (c : Chains ℤ X d) : Prop :=
  ∀ σ ∈ c.support, x ∉ Set.range σ

def Fundamental (z : Chains ℤ X 3) : Prop :=
  boundary z = 0 ∧ ∀ (x : X) (w : Chains ℤ X 3), Avoids x (boundary w) →
    ∃! a : ℤ, ∃ b : Chains ℤ X 4, Avoids x (w - a • z - boundary b)

def VolumeAtMost (M : Type) [TopologicalSpace M] (r : ℝ) : Prop :=
  ∃ z : Chains ℤ M 3, Fundamental z ∧
    ∀ ε : ℝ, 0 < ε → ∃ b : Chains ℝ M 4,
      let c := Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero z + boundary b
      (∑ σ ∈ c.support, |c σ|) < r + ε

theorem main :
    ∀ (N : ℕ) (p : Face N → Face N) (v : Face N → Equiv.Perm (Fin 4)),
      Oriented p v →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
        (_ : CompactSpace M) (_ : ChartedSpace V M),
        IsManifold 𝓘(ℝ, V) ∞ M ∧ Filling p v M ∧ VolumeAtMost M N := by
  sorry

end

end OMA.S_mo_496403
