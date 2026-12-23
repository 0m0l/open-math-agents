import Mathlib.Algebra.Group.Defs

/-!
# Euler Class of Vertical Tangent Bundle of a Surface Bundle over S^1 (MathOverflow 446089)

Formalization of the Poincaré dual `P.D. e(xi)` of the vertical tangent bundle
`xi` of a genus-`g` (`g > 1`) surface bundle `M -> S^1` with monodromy
`h : Sigma -> Sigma` fixing a point `p` (MathOverflow 446089), in the Wang /
Mayer-Vietoris splitting
`H_1(M; Z) ≅ Z [S_p] ⊕ H_1(Sigma; Z) / (h_* - Id)`:

1. **Exact Point-Pushing Shear and Refutation for All `g > 1`**:
   For the point-pushing monodromy `h = Push(gamma)` along a loop `gamma` with
   homology class `[gamma] in H_1(Sigma; Z) ≅ Z^{2g}`, `h_* = Id` on
   `H_1(Sigma; Z)`, and the bundle isomorphism `M_{Push(gamma)} ≅ Sigma x S^1`
   induces the homology shear `(n, v) |-> (n, v + n * [gamma])` on
   `Z ⊕ Z^{2g}`. Pulling back the product vertical Euler class
   `P.D. e(xi_0) = (2 - 2g, 0)` along the inverse shear yields
   `P.D. e(xi) = (2 - 2g)[S_p] + (2g - 2)[gamma]`.
   For every genus `g > 1`, choosing a non-zero homology class `[gamma]`
   yields a strictly non-zero horizontal component `(2g - 2)[gamma] ≠ 0`,
   proving that `P.D. e(xi)` is NOT purely `(2 - 2g)[S_p]`.
2. **Morita 1-Cocycle Invariance in Coinvariants and Non-Triviality in `H^1`**:
   For any `G`-module `H` and 1-cocycle `k in Z^1(G, H)`, modifying `k` by any
   1-coboundary `h |-> h . v - v` preserves the class `[k(h)]` in the
   coinvariants `H / (h_* - Id)`. Moreover, any 1-coboundary vanishes on every
   element `h` acting trivially on `H` (such as `Push(gamma)`), so any
   1-cocycle `k` with `k(h) ≠ 0` on a homology-trivial element `h` defines a
   non-trivial cohomology class `[k] ≠ 0 in H^1(G, H)`.
3. **Hyperelliptic Vanishing (`h_* = -Id`)**:
   When the monodromy acts by `h_* = -Id` on `Z^{2g}`, the coinvariant relation
   subgroup `im(h_* - Id)` equals `2 * Z^{2g}`; because `2g - 2` is always even,
   the point-pushing Morita contribution `(2g - 2) * gamma` always vanishes in
   `Z^{2g} / (h_* - Id)`.
-/

namespace OMA.S_mo_446089

/-- First homology `H_1(Sigma_g; Z) = Z^{2g}` of a closed oriented genus-`g` surface. -/
abbrev SurfHom (g : Nat) : Type := Fin (2 * g) → Int

/-- First homology `Z [S_p] ⊕ Z^{2g}` of the trivial product `Sigma_g x S^1`
    (and of any homology-trivial mapping torus `M_{Push(gamma)}`). -/
abbrev BundleHom (g : Nat) : Type := Int × SurfHom g

/-- Homology shear automorphism `Phi_{gamma, *} : Z ⊕ Z^{2g} -> Z ⊕ Z^{2g}`
    induced by the bundle isomorphism `M_{Push(gamma)} -> Sigma_g x S^1`,
    sending the section `[S_p] = (1, 0)` to `(1, gamma)` and fixing fiber classes
    `(0, v)`. -/
def pushShear {g : Nat} (γ : SurfHom g) (x : BundleHom g) : BundleHom g :=
  (x.1, fun i => x.2 i + x.1 * γ i)

/-- Pointwise addition on `BundleHom g = Z ⊕ Z^{2g}`. -/
def bundleAdd {g : Nat} (x y : BundleHom g) : BundleHom g :=
  (x.1 + y.1, fun i => x.2 i + y.2 i)

/-- Poincaré dual of the vertical Euler class on the trivial product `Sigma_g x S^1`:
    `P.D. e(xi_0) = (2 - 2g, 0)`. -/
def trivVerticalEuler (g : Nat) : BundleHom g :=
  (2 - 2 * (g : Int), fun _ => 0)

/-- A left `G`-module structure on an additive abelian group `H`. -/
structure GroupMod (G : Type) [Group G] (H : Type) [AddCommGroup H] where
  act : G → H → H
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  act_add : ∀ g v₁ v₂, act g (v₁ + v₂) = act g v₁ + act g v₂

/-- 1-cocycle (crossed homomorphism) condition `k(g * h) = k(g) + g . k(h)`. -/
def IsCrossedHom {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (k : G → H) : Prop :=
  ∀ g h, k (g * h) = k g + M.act g (k h)

/-- 1-coboundary condition `k(g) = g . v - v`. -/
def IsPrincipalCrossedHom {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (k : G → H) : Prop :=
  ∃ v : H, ∀ g, k g = M.act g v - v

/-- Equality of two elements `x, y in H` modulo the coinvariant relation
    subgroup `im(h_* - Id)`. -/
def CoinvEq {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (h : G) (x y : H) : Prop :=
  ∃ w : H, x - y = M.act h w - w

/-- Main theorem (MathOverflow 446089):
    1. Point-pushing shear is an additive automorphism pulling back
       `(2 - 2g, 0)` to `(2 - 2g, (2g - 2) * gamma)`, which is strictly non-pure
       (`≠ (2 - 2g, 0)`) for every genus `g > 1` and suitable `gamma`.
    2. Coboundary invariance in `H / (h_* - Id)` and non-triviality of any
       1-cocycle non-vanishing on a homology-trivial monodromy element.
    3. Exact vanishing of `(2g - 2) * gamma` in `Z^{2g} / ((-Id) - Id)`. -/
theorem main :
    -- Part 1: Point-pushing shear formula and refutation for every genus g > 1
    (∀ (g : Nat) (γ : SurfHom g),
      (∀ x y, pushShear γ (bundleAdd x y) = bundleAdd (pushShear γ x) (pushShear γ y)) ∧
      (∀ x, pushShear (fun i => -γ i) (pushShear γ x) = x) ∧
      (∀ x, pushShear γ (pushShear (fun i => -γ i) x) = x) ∧
      pushShear (fun i => -γ i) (trivVerticalEuler g) =
        (2 - 2 * (g : Int), fun i => (2 * (g : Int) - 2) * γ i)) ∧
    (∀ g : Nat, 1 < g →
      ∃ γ : SurfHom g,
        pushShear (fun i => -γ i) (trivVerticalEuler g) ≠ trivVerticalEuler g) ∧
    -- Part 2: Coinvariant invariance under coboundaries and non-triviality in H^1
    (∀ {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
      (k : G → H) (v : H),
      IsCrossedHom M k →
      (IsCrossedHom M (fun g => k g + (M.act g v - v)) ∧
       ∀ h : G, CoinvEq M h (k h + (M.act h v - v)) (k h))) ∧
    (∀ {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
      (k : G → H) (h : G),
      (∀ v : H, M.act h v = v) → k h ≠ 0 → ¬ IsPrincipalCrossedHom M k) ∧
    -- Part 3: Hyperelliptic monodromy h_* = -Id kills (2g - 2) * gamma in coinvariants
    (∀ (g : Nat) (γ : SurfHom g),
      ∃ w : SurfHom g, ∀ i, (2 * (g : Int) - 2) * γ i = (-w i) - w i) := by
  sorry

end OMA.S_mo_446089
