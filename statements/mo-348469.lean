import Mathlib

/-!
# Picard group of a tetrahedron (boundary of a 3-simplex in P^3)

Source: https://mathoverflow.net/questions/348469
Claim location: Question body and comment [3] (confirmed by OP in comment [0]).

The question asks for explicit normal crossing schemes (proper over a field) where the rank of
the Neron-Severi group differs from the rank of ker(NS(X^(0)) -> NS(X^(1))), and specifically
asks how to compute the Neron-Severi / Picard group of a tetrahedron T (four coordinate planes
P_i = V(x_i) in P^3 in general position). Comment [3] observes that restricting a line bundle L
on T to each plane P_i gives O_{P_i}(k_i), compatibility on P_i cap P_j gives k_i = k_j, and
the restriction Pic(P^3) -> Pic(T) is an isomorphism.

Conventions mapped to Mathlib:
- `CompatDeg n` is the additive group of degree tuples `d : Fin (n + 1) -> Z` matching on all
  pairwise intersections (`i != j -> d i = d j`), modeling ker(Pic(X^(0)) -> Pic(X^(1))).
- `Cocycle1 n G` is the multiplicative group of Cech 1-cocycles on the n-simplex boundary
  (gluing automorphisms `g i j : G` on pairwise intersections P_i cap P_j satisfying
  `g i i = 1`, `g j i = (g i j)^(-1)`, and `g i j * g j l = g i l` on every nonempty triple
  intersection, i.e., every distinct triple `(i, j, l)` omitted by at least one index `m`).
- `Cobound1 n G` is the subgroup of coboundaries `g i j = beta j * (beta i)^(-1)`, and
  `H1Bdry n G` is the quotient `Cocycle1 n G / Cobound1 n G`.
- `resMap n G` models the restriction `Pic(P^n) -> Pic(dDelta^n)` sending `m` to `(const m, 1)`.
- `evalFace k i` models restriction of homogeneous polynomials in `MvPolynomial (Fin 4) k`
  to the coordinate plane `V(x_i)`.

What is formalized:
1. For all `n >= 1`, `CompatDeg n` is isomorphic to `Z` via the constant-degree map (rank 1).
2. For all `n >= 3` (including the tetrahedron `n = 3`) and every commutative group `G`,
   `H1Bdry n G` is trivial, the global-units map `G -> {beta | forall i j, beta i = beta j}`
   is bijective, and the restriction map `resMap n G` is bijective (giving an isomorphism
   `Multiplicative Z ≃* Multiplicative (CompatDeg 3) × H1Bdry 3 kˣ` for every field `k`).
3. Sharp contrast with the triangle (`n = 2`, three lines in `P^2`): for every commutative
   group `G`, the holonomy map induces an isomorphism `H1Bdry 2 G ≃* G`, so over `Q` the
   restriction map `resMap 2 Qˣ` is not surjective.
4. Algebraic justification on `P^3_k`: the coordinate-plane restriction maps `evalFace k i`
   commute pairwise (giving compatible restrictions to `P_i cap P_j`), and the units of any
   polynomial ring `MvPolynomial sigma k` over a field `k` are precisely the nonzero constants
   `kˣ` (justifying why gluing automorphisms on planes, lines, and points take values in `kˣ`).

Not formalized: constructing the tetrahedron as a `Scheme` in `AlgebraicGeometry`, identifying
`Pic(T)` with the Mayer-Vietoris / normalization-conductor sequence, or answering the general
question asking for cdh-descent counterexamples.

Credit: @yhay81
-/

namespace OMA.S_mo_348469

/-- Degree tuples on the `n + 1` hyperplane faces agreeing on all pairwise intersections. -/
def CompatDeg (n : ℕ) : AddSubgroup (Fin (n + 1) → ℤ) where
  carrier := {d | ∀ i j : Fin (n + 1), i ≠ j → d i = d j}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  neg_mem' := fun ha i j h => by simp [ha i j h]

/-- Multiplicative Cech 1-cocycles on the boundary of the `n`-simplex with coefficients in `G`. -/
structure Cocycle1 (n : ℕ) (G : Type) [CommGroup G] where
  g : Fin (n + 1) → Fin (n + 1) → G
  diag : ∀ i : Fin (n + 1), g i i = 1
  symm : ∀ i j : Fin (n + 1), g j i = (g i j)⁻¹
  cocycle : ∀ i j l : Fin (n + 1), i ≠ j → j ≠ l → i ≠ l →
    (∃ m : Fin (n + 1), m ≠ i ∧ m ≠ j ∧ m ≠ l) → g i j * g j l = g i l

instance instCommGroupCocycle1 (n : ℕ) (G : Type) [CommGroup G] : CommGroup (Cocycle1 n G) where
  mul a b :=
    { g := fun i j => a.g i j * b.g i j
      diag := fun i => by simp [a.diag i, b.diag i]
      symm := fun i j => by rw [a.symm i j, b.symm i j, mul_inv]
      cocycle := fun i j l hij hjl hil hm => by
        rw [← a.cocycle i j l hij hjl hil hm, ← b.cocycle i j l hij hjl hil hm]
        ac_rfl }
  one :=
    { g := fun _ _ => 1
      diag := fun _ => rfl
      symm := fun _ _ => by simp
      cocycle := fun _ _ _ _ _ _ _ => by simp }
  inv a :=
    { g := fun i j => (a.g i j)⁻¹
      diag := fun i => by simp [a.diag i]
      symm := fun i j => by rw [a.symm i j, inv_inv]
      cocycle := fun i j l hij hjl hil hm => by
        rw [← mul_inv, a.cocycle i j l hij hjl hil hm] }
  mul_assoc a b c := by cases a; cases b; cases c; simp only [HMul.hMul, Mul.mul, Cocycle1.mk.injEq]; funext i j; exact mul_assoc _ _ _
  one_mul a := by cases a; simp only [HMul.hMul, Mul.mul, OfNat.ofNat, One.one, Cocycle1.mk.injEq]; funext i j; exact one_mul _
  mul_one a := by cases a; simp only [HMul.hMul, Mul.mul, OfNat.ofNat, One.one, Cocycle1.mk.injEq]; funext i j; exact mul_one _
  inv_mul_cancel a := by cases a; simp only [HMul.hMul, Mul.mul, OfNat.ofNat, One.one, Cocycle1.mk.injEq]; funext i j; exact inv_mul_cancel _
  mul_comm a b := by cases a; cases b; simp only [HMul.hMul, Mul.mul, Cocycle1.mk.injEq]; funext i j; exact mul_comm _ _

/-- Subgroup of Cech 1-coboundaries on the boundary of the `n`-simplex. -/
def Cobound1 (n : ℕ) (G : Type) [CommGroup G] : Subgroup (Cocycle1 n G) where
  carrier := {c | ∃ β : Fin (n + 1) → G, ∀ i j : Fin (n + 1), i ≠ j → c.g i j = β j * (β i)⁻¹}
  one_mem' := ⟨fun _ => 1, fun _ _ _ => by change (1 : G) = 1 * 1⁻¹; simp⟩
  mul_mem' := by
    rintro a b ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
    refine ⟨fun i => β₁ i * β₂ i, fun i j hij => ?_⟩
    change a.g i j * b.g i j = (β₁ j * β₂ j) * (β₁ i * β₂ i)⁻¹
    rw [h₁ i j hij, h₂ i j hij, mul_inv]; ac_rfl
  inv_mem' := by
    rintro a ⟨β, h⟩
    refine ⟨fun i => (β i)⁻¹, fun i j hij => ?_⟩
    change (a.g i j)⁻¹ = (β j)⁻¹ * ((β i)⁻¹)⁻¹
    rw [h i j hij, mul_inv]

/-- First Cech cohomology `H^1(dDelta^n, G)` of the `n`-simplex boundary. -/
abbrev H1Bdry (n : ℕ) (G : Type) [CommGroup G] := Cocycle1 n G ⧸ Cobound1 n G

/-- Constant degree tuple homomorphism `Z ->+ CompatDeg n`. -/
def constDeg (n : ℕ) : ℤ →+ CompatDeg n where
  toFun m := ⟨fun _ => m, fun _ _ _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction homomorphism `Pic(P^n) -> CompatDeg n × H^1(dDelta^n, G)`. -/
def resMap (n : ℕ) (G : Type) [CommGroup G] :
    Multiplicative ℤ →* Multiplicative (CompatDeg n) × H1Bdry n G where
  toFun m := (Multiplicative.ofAdd (constDeg n (Multiplicative.toAdd m)), 1)
  map_one' := by simp
  map_mul' a b := by
    apply Prod.ext
    · simp
    · simp

/-- Coordinate-plane restriction endomorphism `x_i ↦ 0` on `k[x_0, x_1, x_2, x_3]`. -/
noncomputable def evalFace (k : Type) [CommRing k] (i : Fin 4) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval fun j : Fin 4 => if j = i then 0 else MvPolynomial.X j

theorem main : (∀ n : ℕ, 1 ≤ n → Function.Bijective (constDeg n) ∧ Nonempty (CompatDeg n ≃+ ℤ)) ∧ (∀ (n : ℕ) (G : Type) [CommGroup G], 3 ≤ n → Cobound1 n G = ⊤ ∧ Subsingleton (H1Bdry n G) ∧ Function.Bijective (resMap n G) ∧ Function.Bijective (fun (u : G) => (⟨fun _ => u, fun _ _ => rfl⟩ : {β : Fin (n + 1) → G // ∀ i j : Fin (n + 1), β i = β j}))) ∧ (∀ (k : Type) [Field k], Nonempty (Multiplicative ℤ ≃* Multiplicative (CompatDeg 3) × H1Bdry 3 kˣ)) ∧ (∀ (G : Type) [CommGroup G], Nonempty (H1Bdry 2 G ≃* G)) ∧ ¬ Function.Surjective (resMap 2 ℚˣ) ∧ (∀ (k : Type) [Field k], (∀ i j : Fin 4, (evalFace k i).comp (evalFace k j) = (evalFace k j).comp (evalFace k i)) ∧ (∀ (σ : Type) (p : MvPolynomial σ k), IsUnit p ↔ ∃ c : kˣ, p = MvPolynomial.C (c : k))) := by sorry

end OMA.S_mo_348469
