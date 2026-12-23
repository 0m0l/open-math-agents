import Mathlib

/-!
# Hypersurfaces of Euclidean space and the Gauss map
Source: https://mathoverflow.net/questions/57165

The asker wonders whether the tangent bundle of a hypersurface `M ⊂ ℝ^{n+1}` is the bundle induced from
the tangent bundle of the unit sphere by the Gauss map `ν`, and when the connection induced on `M` by the
Levi-Civita connection of the sphere is the Levi-Civita connection of `M`.

We work in a local parametrisation `X : U → ℝ^{n+1}` (a `C²` immersion of an open set `U ⊂ ℝ^n`) with a
pointwise unit normal `ν`.  The claim proved is, for every point `p ∈ U`:

1. `dX_p(ℝ^n) = ν(p)^⊥`, i.e. the tangent space of `M` at `X p` equals the tangent space `T_{ν p} S^n = ν(p)^⊥`
   of the sphere at `ν p` (as subspaces of `ℝ^{n+1}`), so `TM = ν^* TS^n`;
2. the connection on `ν^* TS^n` pulled back from the Levi-Civita connection of the sphere (the sphere's
   connection is the tangential projection onto `ν(p)^⊥` of the ordinary derivative) applied to the
   coordinate field `∂_j X` in the direction `∂_i` equals `∑_k Γ^k_{ij} ∂_k X`, where `Γ^k_{ij}` are the
   Christoffel symbols of the induced metric `g_{ab} = ⟪∂_a X, ∂_b X⟫` (Koszul formula).

Hence the two connections coincide for every hypersurface, with no extra condition.
-/

namespace OMA.S_mo_57165

open scoped RealInnerProductSpace

/-- Partial derivative of a vector-valued map on `ℝ^n` in the coordinate direction `i`. -/
noncomputable def pd {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

/-- Partial derivative of a scalar function in the coordinate direction `i`. -/
noncomputable def pdr {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

/-- The induced metric `g_{ab} = ⟪∂_a X, ∂_b X⟫`. -/
noncomputable def metric {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a b : Fin n) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪pd X a p, pd X b p⟫

/-- Christoffel symbols `Γ^k_{ij} = ½ g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})` of the induced metric. -/
noncomputable def christoffel {n : ℕ}
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (k i j : Fin n) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ l, (Matrix.of fun a b => metric X a b p)⁻¹ k l *
    ((pdr (metric X j l) i p + pdr (metric X i l) j p - pdr (metric X i j) l p) / 2)

/-- The connection on `ν^* TS^n` pulled back by the Gauss map `ν` from the Levi-Civita connection of the unit
sphere: derivative of a section `Y` (a map with `Y p ⊥ ν p`) followed by orthogonal projection onto
`(ν p)^⊥ = T_{ν p} S^n`. -/
noncomputable def gaussConn {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  pd Y i p - ⟪pd Y i p, ν p⟫ • ν p

theorem main : ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (X ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
    IsOpen U → ContDiffOn ℝ 2 X U →
    (∀ p ∈ U, Function.Injective (fderiv ℝ X p)) →
    (∀ p ∈ U, ‖ν p‖ = 1 ∧ ∀ v, ⟪ν p, fderiv ℝ X p v⟫ = 0) →
    ∀ p ∈ U,
      LinearMap.range (fderiv ℝ X p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (ℝ ∙ ν p)ᗮ ∧
      ∀ i j : Fin n, gaussConn ν (pd X j) i p = ∑ k, christoffel X k i j p • pd X k p := by
  sorry

end OMA.S_mo_57165
