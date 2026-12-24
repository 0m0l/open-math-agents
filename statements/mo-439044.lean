import Mathlib

/-!
# Intersection of orbits of earthquake flow on Teichmüller space

Source: https://mathoverflow.net/questions/439044
Credit: @qadmium
Conventions: a marking is a free, proper, cocompact action on the oriented hyperboloid.
These give exactly the closed oriented surfaces of genus at least two with a marking by G.
Compare points by their full marked length spectra. Primitive simple axes are coded by unit
spacelike normals. Intersection counts minimize the number of separating lifts; the strict
signs select one normal per lift. Fill uses the closed-curve test (Bonsante–Schlenker,
arXiv:0812.3471 §1.1). Weighted single curves are dense (arXiv:2004.01550 p.13).
Use intersection-coordinate convergence and the continuous extensions of length and twist:
Wright, arXiv:1810.07571, Remark 2.9 and pp.11–12. In crossing order the relative map
is the product of translations along the original lifts, since each new axis is moved
by the preceding product. The normal points across the wall; positive time slides left.
-/

namespace OMA.S_mo_439044

open Filter Topology

abbrev V := Fin 3 → ℝ
abbrev Motion := V ≃ₗ[ℝ] V

def lorentz (u v : V) : ℝ := u 1 * v 1 + u 2 * v 2 - u 0 * v 0

def Plane : Set V := {x | lorentz x x = -1 ∧ 0 < x 0}

noncomputable def translationLength (A : Motion) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ Plane, r = Real.arcosh (-lorentz x (A x))}

variable {G : Type} [Group G]

def Marked (P : G →* Motion) : Prop :=
  (∀ g, LinearMap.det (P g).toLinearMap = 1 ∧
    Set.MapsTo (P g) Plane Plane ∧
    (∀ u v, lorentz (P g u) (P g v) = lorentz u v) ∧
    (∀ x ∈ Plane, P g x = x → g = 1)) ∧
  (∀ r : ℝ, {g : G | ∃ x ∈ Plane, x 0 ≤ r ∧ P g x 0 ≤ r}.Finite) ∧
  ∃ r : ℝ, ∀ x ∈ Plane, ∃ g, P g x 0 ≤ r

def Wall (P : G →* Motion) (a n : V) : Prop :=
  ∃ g, n = P g a ∨ n = -P g a

def Simple (P : G →* Motion) (c : G) (a : V) : Prop :=
  c ≠ 1 ∧ (∀ (b : G) (k : ℕ), b ^ k = c → k = 1) ∧
  lorentz a a = 1 ∧ P c a = a ∧
  ∀ n, Wall P a n → ∀ x ∈ Plane, lorentz x a = 0 → lorentz x n = 0 →
    n = a ∨ n = -a

def Off (P : G →* Motion) (a x : V) : Prop :=
  x ∈ Plane ∧ ∀ n, Wall P a n → lorentz x n ≠ 0

def Crossings (P : G →* Motion) (a x : V) (g : G) : Set V :=
  {n | Wall P a n ∧ lorentz x n < 0 ∧ 0 < lorentz (P g x) n}

noncomputable def intersection (P : G →* Motion) (a : V) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ x, Off P a x ∧ (Crossings P a x g).ncard = k}

structure Approximation (G : Type) where
  curve : ℕ → G
  normal : ℕ → V
  weight : ℕ → ℝ

noncomputable def crossingMass (P : G →* Motion) (a : Approximation G) (g : G) (i : ℕ) : ℝ :=
  a.weight i * intersection P (a.normal i) g

def Lamination (P : G →* Motion) (a : Approximation G) : Prop :=
  (∀ i, 0 < a.weight i ∧ Simple P (a.curve i) (a.normal i)) ∧
  ∀ g : G, ∃ r : ℝ, Tendsto (crossingMass P a g) atTop (𝓝 r)

def Fill (P : G →* Motion) (a b : Approximation G) : Prop :=
  ∀ g : G, g ≠ 1 → ∃ r : ℝ, 0 < r ∧
    Tendsto (fun i => crossingMass P a g i + crossingMass P b g i) atTop (𝓝 r)

def LengthAt (a : Approximation G) (Q : G →* Motion) (l : ℝ) : Prop :=
  Tendsto (fun i => a.weight i * translationLength (Q (a.curve i))) atTop (𝓝 l)

def Before (n m : V) : Prop :=
  ∀ x ∈ Plane, lorentz x n = 0 → lorentz x m < 0

def Slide (n : V) (s : ℝ) (A : Motion) : Prop :=
  ∃ x ∈ Plane, ∃ u : V,
    lorentz x n = 0 ∧ lorentz u u = 1 ∧ lorentz u x = 0 ∧ lorentz u n = 0 ∧
    0 < x 0 * (n 1 * u 2 - n 2 * u 1) - x 1 * (n 0 * u 2 - n 2 * u 0)
      + x 2 * (n 0 * u 1 - n 1 * u 0) ∧
    A n = n ∧ A x = Real.cosh s • x + Real.sinh s • u ∧
    A u = Real.sinh s • x + Real.cosh s • u

def TwistedLength (P : G →* Motion) (a : V) (s : ℝ) (g : G) (r : ℝ) : Prop :=
  ∃ x, Off P a x ∧ ∃ L : List V, L.Pairwise Before ∧
    (∀ n, n ∈ L ↔ n ∈ Crossings P a x g) ∧
    ∃ T : V → Motion, (∀ n ∈ L, Slide n s (T n)) ∧
      r = translationLength ((L.map T).prod * P g)

def Earthquake (P : G →* Motion) (a : Approximation G) (t : ℝ) (Q : G →* Motion) : Prop :=
  ∀ g : G, ∃ h : ℕ → ℝ,
    (∀ i, TwistedLength P (a.normal i) (t * a.weight i) g (h i)) ∧
    Tendsto h atTop (𝓝 (translationLength (Q g)))

theorem main :
    ∀ (G : Type) [Group G] (P : G →* Motion) (μ ν : Approximation G),
      Marked P → Lamination P μ → Lamination P ν → Fill P μ ν →
      ∀ c : ℝ, 0 < c → LengthAt μ P c →
        (∃ Q, Marked Q ∧ Earthquake P μ 1 Q ∧ Earthquake P ν (-1) Q) →
        ∃ (t : ℝ) (M : G →* Motion) (m : ℝ),
          Marked M ∧ Earthquake P μ t M ∧ LengthAt μ M c ∧ LengthAt ν M m ∧
          ∀ (Y : G →* Motion) (y : ℝ), Marked Y → LengthAt μ Y c → LengthAt ν Y y → m ≤ y := by
  sorry

end OMA.S_mo_439044
