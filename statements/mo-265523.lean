import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_265523

/-- A graded-commutative differential algebra with an `S^1`-contraction `(E, d, ι, ε)` over a
commutative ring `R`, modeling the de Rham complex `Ω*(P × X)` of a product with an `S^1`-action. -/
structure S1DGA (R E : Type) [CommRing R] [Ring E] [Algebra R E] where
  d : E →ₗ[R] E
  ι : E →ₗ[R] E
  ε : E →ₗ[R] E
  d_sq : ∀ x : E, d (d x) = 0
  ι_sq : ∀ x : E, ι (ι x) = 0
  ε_invol : ∀ x : E, ε (ε x) = x
  ε_mul : ∀ x y : E, ε (x * y) = ε x * ε y
  ε_one : ε 1 = 1
  ε_d : ∀ x : E, ε (d x) = -d (ε x)
  ε_ι : ∀ x : E, ε (ι x) = -ι (ε x)
  d_leibniz : ∀ x y : E, d (x * y) = d x * y + ε x * d y
  ι_leibniz : ∀ x y : E, ι (x * y) = ι x * y + ε x * ι y

/-- An `S^1`-connection `θ` in an `S^1`-DGA `E`: an odd element with `ι θ = 1` and
horizontal curvature `Ω = d θ` (`ι (d θ) = 0`). -/
structure S1Connection {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) where
  θ : E
  ε_θ : D.ε θ = -θ
  ι_θ : D.ι θ = 1
  ι_curv : D.ι (D.d θ) = 0

/-- The Lie derivative `L = d ∘ ι + ι ∘ d` of an `S^1`-DGA. -/
def lieDeriv {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) : E →ₗ[R] E :=
  D.d.comp D.ι + D.ι.comp D.d

/-- The `S^1`-invariant subcomplex `E^{S^1} = ker L`. -/
def invSubmodule {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) : Submodule R E :=
  LinearMap.ker (lieDeriv D)

/-- The basic subcomplex `E_bas = ker ι ⊓ ker L`, modeling `Ω*(P ×_{S^1} X)`. -/
def basicSubmodule {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) : Submodule R E :=
  LinearMap.ker D.ι ⊓ invSubmodule D

/-- Degree-bounded Cartan complex `C_{S^1}^{\le N}(A) = (Fin (N+1) → A)` representing polynomials
`∑_{k ≤ N} u^k ⊗ a_k` with coefficients in an `S^1`-invariant submodule `A ≤ E^{S^1}`. -/
def cartanDiff {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (N : ℕ) : (Fin (N + 1) → E) →ₗ[R] (Fin (N + 1) → E) where
  toFun f k :=
    if h : k.val = 0 then D.d (f k)
    else D.d (f k) - D.ι (f ⟨k.val - 1, by omega⟩)
  map_add' f g := by
    ext k
    simp only [Pi.add_apply]
    split_ifs
    · exact map_add D.d (f k) (g k)
    · rw [map_add, map_add, sub_add_sub_comm]
  map_smul' r f := by
    ext k
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact map_smul D.d r (f k)
    · rw [map_smul, map_smul, smul_sub]

/-- The Cartan-Chern-Weil homomorphism `Φ_θ(∑ u^k ⊗ f_k) = ∑ (Ω^k f_k - Ω^k θ ι(f_k))`
mapping Cartan equivariant cochains into the basic subcomplex `E_bas` of the associated bundle. -/
def chernWeilMap {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (N : ℕ) : (Fin (N + 1) → E) →ₗ[R] E where
  toFun f := ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.add_apply, map_add, mul_add, sub_add_sub_comm]
  map_smul' r f := by
    simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← smul_sub, ← Finset.smul_sum,
      RingHom.id_apply]

/-- The Cartan equivariant cohomology `H*(C_{S^1}^{\le N}(A))` of an `S^1`-invariant,
`(d, ι)`-closed submodule `A ≤ E^{S^1}`. -/
abbrev CartanCohomology {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (N : ℕ) (A : Submodule R E) : Type :=
  let subA : Submodule R (Fin (N + 1) → E) := Submodule.pi Set.univ (fun _ => A)
  let Z : Submodule R (Fin (N + 1) → E) := subA ⊓ LinearMap.ker (cartanDiff D N)
  ↥Z ⧸ (LinearMap.range ((cartanDiff D N).domRestrict subA)).comap Z.subtype

/-- The basic cohomology `H*(E_bas)` modeling the de Rham cohomology `H*(P ×_{S^1} X)`. -/
abbrev BasicCohomology {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) : Type :=
  let Z : Submodule R E := basicSubmodule D ⊓ LinearMap.ker D.d
  ↥Z ⧸ (LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap Z.subtype

/-- Main theorem for MO 265523:
1. For any `S^1`-DGA `E`, any `S^1`-connection `θ` with nilpotent curvature `Ω^{N+1} = 0`, and
   any `(d, ι)`-invariant subcomplex `A ≤ E^{S^1}`:
   - `d_{S^1}^2 = 0` on `C_{S^1}^{\le N}(A)`,
   - `Φ_θ` lands in `E_bas = ker ι ⊓ ker L`,
   - `d_E ∘ Φ_θ = Φ_θ ∘ d_{S^1}` on `C_{S^1}^{\le N}(A)`,
   - `Φ_θ` descends to a canonical `R`-linear Chern-Weil pullback `H*(C_{S^1}^{\le N}(A)) → H*(E_bas)`.
2. Refutation of `H*(P ×_G X) = f^* H*_G(X)` (Ben Webster's counterexample): over any field `K`,
   for the trivial `S^1`-bundle over a surface with nontrivial `H^1` (e.g. `T^2`) and trivial
   action on `X = pt`, the induced Chern-Weil pullback `H*(C_{S^1}^{\le 2}(pt)) → H*(E_bas)`
   is NEITHER surjective NOR injective.
3. Contrast with the nontrivial Hopf bundle `S^3 → S^2` (`Ω = vol_{S^2} ≠ 0`, `Ω^2 = 0`):
   the induced Chern-Weil pullback `H*(C_{S^1}^{\le 2}(pt)) → H*(S^2)` maps `1 ↦ [1]` and
   `u ↦ [Ω] ≠ 0`, so it IS surjective onto `H*(S^2)` while still failing injectivity (`u^2 ↦ 0`). -/
theorem main :
    (∀ (R E : Type) [CommRing R] [Ring E] [Algebra R E]
        (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E),
      A ≤ invSubmodule D →
      (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) →
      (D.d C.θ) ^ (N + 1) = 0 →
      (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
        cartanDiff D N (cartanDiff D N f) = 0 ∧
        chernWeilMap D C N f ∈ basicSubmodule D ∧
        D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
      (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
        ∀ (f : Fin (N + 1) → E)
          (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
          (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
          HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
            Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩)) ∧
    (∀ (K : Type) [Field K],
      ∃ (E : Type) (instR : Ring E) (instA : Algebra K E)
        (D : @S1DGA K E _ instR instA) (C : S1Connection D) (A : Submodule K E),
        A ≤ invSubmodule D ∧
        (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧
        (D.d C.θ) ^ 3 = 0 ∧
        ∃ HΦ : CartanCohomology D 2 A →ₗ[K] BasicCohomology D,
          (∀ (f : Fin 3 → E)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
            (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
          ¬ Function.Surjective HΦ ∧
          ¬ Function.Injective HΦ) ∧
    (∀ (K : Type) [Field K],
      ∃ (E : Type) (instR : Ring E) (instA : Algebra K E)
        (D : @S1DGA K E _ instR instA) (C : S1Connection D) (A : Submodule K E),
        A ≤ invSubmodule D ∧
        (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧
        (D.d C.θ) ^ 3 = 0 ∧
        ∃ HΦ : CartanCohomology D 2 A →ₗ[K] BasicCohomology D,
          (∀ (f : Fin 3 → E)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
            (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
          Function.Surjective HΦ ∧
          ¬ Function.Injective HΦ) := by
  sorry

end OMA.S_mo_265523
