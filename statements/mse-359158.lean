import Mathlib.Algebra.Group.Int.Defs

/-!
# Classification of Principal `G`-Bundles over 2-Dimensional Surfaces

Formalization of `mse-359158` (*How to classify principal bundles over a 2 dimensional surface?*):
For a connected 2-dimensional surface `S` and a Lie (or topological) group `G` with
fundamental group `A = π₁(G)` (an abelian group) and component group `Q = π₀(G)`:
1. When `G` is connected, obstruction theory / clutching on the unique 2-cell identifies
   isomorphism classes of principal `G`-bundles over `S` with `H²(S; π₁(G)) = C² / im(δ¹)`.
   - Over a closed orientable surface `Σ_g` (`g ≥ 0`), `δ¹ = 0`, so `Prin_G(Σ_g) ≅ π₁(G)`
     (independent of genus `g`; trivial whenever `G` is simply connected).
   - Over a closed non-orientable surface `N_c` (`c ≥ 1`), `im(δ¹) = 2 π₁(G)`, so
     `Prin_G(N_c) ≅ π₁(G) / 2 π₁(G)` (trivial when `2` is surjective on `π₁(G)`, and
     strictly 2 classes `ℤ/2ℤ` for `G = U(n)` where `π₁(G) = ℤ`).
   - Over any punctured surface `Σ_{g, k}` (`k ≥ 1`), `δ¹` is surjective, so every
     principal `G`-bundle is trivial.
2. For a general (possibly disconnected) group `G`, the 1-skeleton / `π₀(G)`-reduction
   over `Σ_g` is classified by surface group representations
   `Hom(π₁(Σ_g), π₀(G)) / π₀(G)`: conjugation is an equivalence relation preserving the
   surface commutator relation, trivial for `g = 0` (`S²`), and when `π₀(G)` is abelian
   every `2g`-tuple defines a unique class (`H¹(Σ_g; π₀(G)) ≅ π₀(G)^{2g}`).
-/

namespace OMA.S_mse_359158

/-- Finite sum `∑_{i = 0}^{n - 1} f i` in an additive commutative group `A`. -/
def addSum {A : Type} [AddCommGroup A] (f : Nat → A) : Nat → A
  | 0 => 0
  | n + 1 => addSum f n + f n

/-- Cellular coboundary `δ¹ : C¹(Σ_g; A) → C²(Σ_g; A)` for a closed orientable surface `Σ_g`
of genus `g` (gluing word `∏_{i=0}^{g-1} [a_i, b_i]`). -/
def orientCoboundary {A : Type} [AddCommGroup A] (g : Nat) (α : Nat → A) : A :=
  addSum (fun i => (α (2 * i) + α (2 * i + 1)) - α (2 * i) - α (2 * i + 1)) g

/-- Cellular coboundary `δ¹ : C¹(N_c; A) → C²(N_c; A)` for a closed non-orientable surface
`N_c` of demigenus `c` (gluing word `∏_{i=0}^{c-1} a_i²`). -/
def nonOrientCoboundary {A : Type} [AddCommGroup A] (c : Nat) (α : Nat → A) : A :=
  addSum (fun i => α i + α i) c

/-- Cellular coboundary `δ¹ : C¹(Σ_{g, k}; A) → C²(Σ_{g, k}; A)` for a `k`-punctured
orientable surface `Σ_{g, k}` (gluing word `∏ [a_i, b_i] ∏_{j=0}^{k-1} d_j`). -/
def puncCoboundary {A : Type} [AddCommGroup A] (g k : Nat) (α : Nat → A) : A :=
  orientCoboundary g α + addSum (fun j => α (2 * g + j)) k

/-- Bundle isomorphism equivalence in `H²(Σ_g; A)` between clutching classes `c₁, c₂ ∈ A`. -/
def OrientBundleEq (A : Type) [AddCommGroup A] (g : Nat) (c1 c2 : A) : Prop :=
  ∃ α : Nat → A, c1 - c2 = orientCoboundary g α

/-- Bundle isomorphism equivalence in `H²(N_c; A)` between clutching classes `c₁, c₂ ∈ A`. -/
def NonOrientBundleEq (A : Type) [AddCommGroup A] (c : Nat) (c1 c2 : A) : Prop :=
  ∃ α : Nat → A, c1 - c2 = nonOrientCoboundary c α

/-- Bundle isomorphism equivalence in `H²(Σ_{g, k}; A)` between clutching classes `c₁, c₂ ∈ A`. -/
def PuncBundleEq (A : Type) [AddCommGroup A] (g k : Nat) (c1 c2 : A) : Prop :=
  ∃ α : Nat → A, c1 - c2 = puncCoboundary g k α

/-- Product of commutators `∏_{i = 0}^{g - 1} (a_i b_i a_i⁻¹ b_i⁻¹)` in `Q = π₀(G)`. -/
def surfaceCommProd {Q : Type} [Group Q] (a b : Nat → Q) : Nat → Q
  | 0 => 1
  | g + 1 => surfaceCommProd a b g * (a g * b g * (a g)⁻¹ * (b g)⁻¹)

/-- A `2g`-tuple `(a, b)` defines a homomorphism `π₁(Σ_g) → Q` iff the product of its
commutators equals `1` in `Q`. -/
def IsSurfaceRep (Q : Type) [Group Q] (g : Nat) (a b : Nat → Q) : Prop :=
  surfaceCommProd a b g = 1

/-- Equivalence of surface group representations `π₁(Σ_g) → Q` under global conjugation. -/
def SurfaceRepConj (Q : Type) [Group Q] (g : Nat) (a b a' b' : Nat → Q) : Prop :=
  ∃ q : Q, ∀ i : Nat, i < g → a' i = q * a i * q⁻¹ ∧ b' i = q * b i * q⁻¹

/-- Complete classification of principal `G`-bundles over closed orientable, closed
non-orientable, and punctured 2-dimensional surfaces (for both connected and general `G`). -/
theorem main :
    (∀ (A : Type) [AddCommGroup A] (g : Nat),
      (∀ c1 c2 : A, OrientBundleEq A g c1 c2 ↔ c1 = c2) ∧
      ((∀ x : A, x = 0) → ∀ c : A, OrientBundleEq A g c 0)) ∧
    (∀ (A : Type) [AddCommGroup A] (c : Nat), 1 ≤ c →
      (∀ c1 c2 : A, NonOrientBundleEq A c c1 c2 ↔ ∃ x : A, c1 - c2 = x + x) ∧
      (∀ x : A, NonOrientBundleEq A c x x) ∧
      (∀ x y : A, NonOrientBundleEq A c x y → NonOrientBundleEq A c y x) ∧
      (∀ x y z : A, NonOrientBundleEq A c x y → NonOrientBundleEq A c y z →
        NonOrientBundleEq A c x z) ∧
      ((∀ y : A, ∃ x : A, y = x + x) → ∀ c0 : A, NonOrientBundleEq A c c0 0)) ∧
    (∀ c : Nat, 1 ≤ c →
      (∀ z : Int, NonOrientBundleEq Int c z 0 ∨ NonOrientBundleEq Int c z 1) ∧
      ¬ NonOrientBundleEq Int c 0 1) ∧
    (∀ (A : Type) [AddCommGroup A] (g k : Nat), 1 ≤ k →
      ∀ c1 c2 : A, PuncBundleEq A g k c1 c2) ∧
    (∀ (Q : Type) [Group Q] (g : Nat),
      (∀ a b : Nat → Q, SurfaceRepConj Q g a b a b) ∧
      (∀ a b a' b' : Nat → Q, SurfaceRepConj Q g a b a' b' → SurfaceRepConj Q g a' b' a b) ∧
      (∀ a b a' b' a'' b'' : Nat → Q,
        SurfaceRepConj Q g a b a' b' → SurfaceRepConj Q g a' b' a'' b'' →
        SurfaceRepConj Q g a b a'' b'') ∧
      (∀ a b a' b' : Nat → Q,
        IsSurfaceRep Q g a b → SurfaceRepConj Q g a b a' b' → IsSurfaceRep Q g a' b') ∧
      (g = 0 → ∀ a b a' b' : Nat → Q, IsSurfaceRep Q g a b ∧ SurfaceRepConj Q g a b a' b') ∧
      ((∀ x y : Q, x * y = y * x) →
        (∀ a b : Nat → Q, IsSurfaceRep Q g a b) ∧
        (∀ a b a' b' : Nat → Q,
          SurfaceRepConj Q g a b a' b' ↔ ∀ i : Nat, i < g → a' i = a i ∧ b' i = b i))) := by
  sorry

end OMA.S_mse_359158
