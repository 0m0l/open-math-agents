import Mathlib

/-!
# Compactly supported equivariant cellular cochains for local systems

Source: https://mathoverflow.net/questions/471283 (question body and comment [0]).

The question asks for the analogue of the equivariant cellular cochain complex
Hom_{Z[pi_1]}(C_i(\tilde X), G) that computes sheaf cohomology with compact support
H^*_c(X, G_rho) for a connected CW complex X and a representation rho : pi_1(X) -> Aut(G).
Comment [0] proposes the subcomplex of pi_1-equivariant cochains phi that vanish on all
cells except those projecting to a finite collection C of cells of X.

This formalization models the universal cover's cellular chain groups as free Z-modules
(Gamma x B i) ->_0 Z with free left Gamma-action, a Gamma-equivariant boundary map d with
d_i o d_{i+1} = 0, and a G-valued Gamma-module (local system). It states:

1. Under local finiteness (star-finiteness: each base i-cell appears in the boundary of
   only finitely many base (i+1)-cells), a Gamma-equivariant cochain vanishes outside the
   Gamma-orbit of a finite set of base cells iff its restriction to {1} x B i has finite
   support; these cochains form an additive subgroup isomorphic to B i ->_0 G, form a
   subcomplex closed under the coboundary phi |-> phi o d_i (with delta^2 = 0), and equal
   all Gamma-equivariant cochains when B i is finite.
2. Under local finiteness, this subcomplex equals the directed union (over cofinite
   subcomplexes L, where L is closed under boundary and each (L i)^c is finite) of the
   relative equivariant cochains vanishing on L i. Moreover, any two cofinite subcomplexes
   have a cofinite subcomplex intersection.
3. Counterexample without local finiteness: for Gamma = 1, G = Z, two 0-cells v_0, v_1,
   and countably many edges e_n with d_0(e_n) = v_1 - v_0, the comment's subset is not
   closed under coboundary.
4. For any connected locally finite 1-skeleton with nonempty base 0-cells B 0, every
   Gamma-equivariant 0-cocycle has either empty or full support on B 0; hence H^0_c = 0
   whenever B 0 is infinite, and evaluation at any base vertex embeds H^0_c into G.
5. For the standard cellular decomposition of the real line (Gamma = 1, G = Z,
   B 0 = B 1 = Z, d_0(e_n) = v_{n+1} - v_n, higher degrees empty), H^0_c = 0 and
   H^1_c = (Z ->_0 Z) / range(delta_0) is additively isomorphic to Z via summing values,
   contrasting with ordinary cellular cohomology H^0 = Z and H^1 = 0.

Not formalized: the general comparison isomorphism between the cohomology of this cellular
subcomplex and sheaf cohomology with compact support H^*_c(X, G_rho) for arbitrary CW
complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_471283

theorem main :
    (∀ (Gamma : Type) [Group Gamma] (G : Type) [AddCommGroup G] [DistribMulAction Gamma G]
      (B : ℕ → Type) (d : ∀ i, (Gamma × B (i + 1) →₀ ℤ) →+ (Gamma × B i →₀ ℤ)),
      (∀ i (g h : Gamma) (b : B (i + 1)),
        d i (Finsupp.single (g * h, b) 1) =
          (d i (Finsupp.single (h, b) 1)).mapDomain (fun p => (g * p.1, p.2))) →
      (∀ i x, d i (d (i + 1) x) = 0) →
      (∀ i (b : B i), {e : B (i + 1) | ∃ g : Gamma, d i (Finsupp.single (1, e) 1) (g, b) ≠ 0}.Finite) →
      (∀ i,
        let isEquiv (φ : (Gamma × B i →₀ ℤ) →+ G) : Prop :=
          ∀ (g h : Gamma) (b : B i),
            φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)
        let hasFinSupp (φ : (Gamma × B i →₀ ℤ) →+ G) : Prop :=
          ∃ C : Set (B i), C.Finite ∧ ∀ (g : Gamma) (b : B i), b ∉ C → φ (Finsupp.single (g, b) 1) = 0
        (∀ φ, isEquiv φ → (hasFinSupp φ ↔ {b : B i | φ (Finsupp.single (1, b) 1) ≠ 0}.Finite)) ∧
        (∃ Hc : AddSubgroup ((Gamma × B i →₀ ℤ) →+ G),
          (∀ φ, φ ∈ Hc ↔ isEquiv φ ∧ hasFinSupp φ) ∧
          Nonempty (Hc ≃+ (B i →₀ G)) ∧
          (Finite (B i) → ∀ φ, φ ∈ Hc ↔ isEquiv φ))) ∧
      (∀ i (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B i),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        (∃ C : Set (B i), C.Finite ∧ ∀ (g : Gamma) (b : B i), b ∉ C → φ (Finsupp.single (g, b) 1) = 0) →
        (∀ (g h : Gamma) (e : B (i + 1)),
          (φ.comp (d i)) (Finsupp.single (g * h, e) 1) = g • (φ.comp (d i)) (Finsupp.single (h, e) 1)) ∧
        (∃ C' : Set (B (i + 1)), C'.Finite ∧
          ∀ (g : Gamma) (e : B (i + 1)), e ∉ C' → (φ.comp (d i)) (Finsupp.single (g, e) 1) = 0) ∧
        (φ.comp (d i)).comp (d (i + 1)) = 0) ∧
      (let isSubcx (L : ∀ j, Set (B j)) : Prop :=
        ∀ j (e : B (j + 1)) (p : Gamma × B j),
          e ∈ L (j + 1) → d j (Finsupp.single (1, e) 1) p ≠ 0 → p.2 ∈ L j
      (∀ L₁ L₂, isSubcx L₁ → isSubcx L₂ →
        (∀ j, (L₁ j)ᶜ.Finite) → (∀ j, (L₂ j)ᶜ.Finite) →
        isSubcx (fun j => L₁ j ∩ L₂ j) ∧ (∀ j, (L₁ j ∩ L₂ j)ᶜ.Finite)) ∧
      (∀ i (φ : (Gamma × B i →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B i),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        ((∃ C : Set (B i), C.Finite ∧ ∀ (g : Gamma) (b : B i), b ∉ C → φ (Finsupp.single (g, b) 1) = 0) ↔
          ∃ L : ∀ j, Set (B j),
            isSubcx L ∧ (∀ j, (L j)ᶜ.Finite) ∧
            ∀ (g : Gamma) (b : B i), b ∈ L i → φ (Finsupp.single (g, b) 1) = 0)))) ∧
    (∃ (B : ℕ → Type) (d : ∀ i, (PUnit × B (i + 1) →₀ ℤ) →+ (PUnit × B i →₀ ℤ))
      (φ : (PUnit × B 0 →₀ ℤ) →+ ℤ),
      (∀ i x, d i (d (i + 1) x) = 0) ∧
      (∃ C : Set (B 0), C.Finite ∧ ∀ (g : PUnit) (b : B 0), b ∉ C → φ (Finsupp.single (g, b) 1) = 0) ∧
      ¬ ∃ C' : Set (B 1), C'.Finite ∧
        ∀ (g : PUnit) (e : B 1), e ∉ C' → (φ.comp (d 0)) (Finsupp.single (g, e) 1) = 0) ∧
    (∀ (Gamma : Type) [Group Gamma] (G : Type) [AddCommGroup G] [DistribMulAction Gamma G]
      (B : ℕ → Type) (d0 : (Gamma × B 1 →₀ ℤ) →+ (Gamma × B 0 →₀ ℤ)),
      (∀ (e : B 1), ∃ (p q : Gamma × B 0),
        d0 (Finsupp.single (1, e) 1) = Finsupp.single q 1 - Finsupp.single p 1) →
      (∀ (b₁ b₂ : B 0), Relation.ReflTransGen
        (fun x y => ∃ (e : B 1) (g₁ g₂ : Gamma),
          d0 (Finsupp.single (1, e) 1) = Finsupp.single (g₂, y) 1 - Finsupp.single (g₁, x) 1 ∨
          d0 (Finsupp.single (1, e) 1) = Finsupp.single (g₁, x) 1 - Finsupp.single (g₂, y) 1)
        b₁ b₂) →
      ∀ (φ : (Gamma × B 0 →₀ ℤ) →+ G),
        (∀ (g h : Gamma) (b : B 0),
          φ (Finsupp.single (g * h, b) 1) = g • φ (Finsupp.single (h, b) 1)) →
        (φ.comp d0 = 0) →
        ((∀ b : B 0, φ (Finsupp.single (1, b) 1) = 0) ∨
          (∀ b : B 0, φ (Finsupp.single (1, b) 1) ≠ 0)) ∧
        (Infinite (B 0) →
          (∃ C : Set (B 0), C.Finite ∧
            ∀ (g : Gamma) (b : B 0), b ∉ C → φ (Finsupp.single (g, b) 1) = 0) →
          φ = 0) ∧
        (∀ b₀ : B 0, φ (Finsupp.single (1, b₀) 1) = 0 → φ = 0)) ∧
    (let δc : (ℤ →₀ ℤ) →+ (ℤ →₀ ℤ) :=
      { toFun := fun f =>
          f.comapDomain (fun n => n + 1) (Set.injOn_of_injective (add_left_injective 1)) - f
        map_zero' := by simp
        map_add' := fun f g => by ext n; simp; ring }
     let δ : (ℤ → ℤ) →+ (ℤ → ℤ) :=
      { toFun := fun f n => f (n + 1) - f n
        map_zero' := by ext n; simp
        map_add' := fun f g => by ext n; simp; ring }
     δc.ker = ⊥ ∧
     Nonempty (((ℤ →₀ ℤ) ⧸ δc.range) ≃+ ℤ) ∧
     Nonempty (δ.ker ≃+ ℤ) ∧
     δ.range = ⊤) := by sorry

end OMA.S_mo_471283
