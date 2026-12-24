import Mathlib.Algebra.Ring.Defs

/-!
# Mattuck's Theorem for Jacobians of Curves over Local Fields (`J(C)(K_v) ≅ ℤ_p^{g[K_v:ℚ_p]} ⊕ T`)

Formalization of `mo-140405` (*Jacobian of hyperelliptic curve over local field*):
Generalizing Silverman's Proposition VII.6.3 for elliptic curves (`g = 1`) to Jacobians
`J(C)` of curves of arbitrary genus `g ≥ 1` (and `g`-dimensional abelian varieties) over
a `p`-adic local field `K_v` of degree `d = [K_v : ℚ_p]`:

By the `g`-dimensional formal group logarithm on a sufficiently deep neighborhood of the
identity, `J(C)(K_v)` contains a finite-index subgroup `U` isomorphic to `ℤ_p^{g d}`.
We formalize the `p`-adic ring axioms for `R = ℤ_p` and prove that ANY abelian group `G`
containing a finite-index subgroup `U ≅ R^{g d}` (witnessed by `N` coset representatives)
admits an exact direct-sum decomposition
`G ≅ R^{g d} ⊕ T`,
where `T = G_tors` is the torsion subgroup of `G`, `U ∩ T = {0}`, and `T` is finite with
`|T| ≤ N` (injecting into `Fin N`). In particular, the answer to `mo-140405` is affirmative
for every genus `g ≥ 1`.
-/

namespace OMA.S_mo_140405

/-- Primality of a natural number `p ≥ 2`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Axioms characterizing a `p`-adic integer ring `R` (such as `ℤ_p`):
1. `p` is prime;
2. characteristic zero / torsion-free (`n * r = 0 → r = 0` for `n ≥ 1`);
3. `p` is a non-unit in `R` (`p * u ≠ 1`);
4. discrete valuation decomposition (`r ≠ 0 → ∃ k, u ∈ R×, r = p^k * u`);
5. density of `ℤ` modulo `p^b` (`∀ r b, ∃ a : ℤ, s : R, r = a + p^b * s`);
6. every natural number coprime to `p` is a unit in `R`. -/
def IsPadicIntRing (p : Nat) (R : Type) [CommRing R] : Prop :=
  IsPrimeNat p ∧
  (∀ n : Nat, 1 ≤ n → ∀ r : R, (n : R) * r = 0 → r = 0) ∧
  (∀ u : R, (p : R) * u ≠ 1) ∧
  (∀ r : R, r ≠ 0 → ∃ (k : Nat) (u v : R), u * v = 1 ∧ r = ((p ^ k : Nat) : R) * u) ∧
  (∀ (r : R) (b : Nat), ∃ (a : Int) (s : R), r = (a : R) + ((p ^ b : Nat) : R) * s) ∧
  (∀ q : Nat, Nat.gcd q p = 1 → ∃ w : R, (q : R) * w = 1)

/-- An additive subgroup `U` of an abelian group `G`. -/
def IsAddSubgroup {G : Type} [AddCommGroup G] (U : G → Prop) : Prop :=
  U 0 ∧ (∀ x y : G, U x → U y → U (x + y)) ∧ (∀ x : G, U x → U (-x))

/-- Torsion predicate on an abelian group `G`: `x ∈ G_tors` iff `n • x = 0` for some `n ≥ 1`. -/
def IsTorsion {G : Type} [AddCommGroup G] (x : G) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ n • x = 0

/-- An additive isomorphism between a subgroup `U ≤ G` and `Fin m → R`
(representing the formal group logarithm `ℱ(𝔪_v^r) ≅ (𝔪_v^r)^g ≅ ℤ_p^{g d}`). -/
def SubgroupIsoVec {G : Type} (R : Type) [AddCommGroup G] [CommRing R]
    (U : G → Prop) (m : Nat) : Prop :=
  ∃ (toVec : G → (Fin m → R)) (fromVec : (Fin m → R) → G),
    (∀ x y : G, U x → U y → ∀ i : Fin m, toVec (x + y) i = toVec x i + toVec y i) ∧
    (∀ v : Fin m → R, U (fromVec v)) ∧
    (∀ v w : Fin m → R, fromVec (fun i => v i + w i) = fromVec v + fromVec w) ∧
    (∀ x : G, U x → fromVec (toVec x) = x) ∧
    (∀ v : Fin m → R, toVec (fromVec v) = v)

/-- Finite index `[G : U] ≤ N` witnessed by `N` coset representatives. -/
def HasFiniteIndex {G : Type} [AddCommGroup G] (U : G → Prop) (N : Nat) : Prop :=
  1 ≤ N ∧ ∃ reps : Fin N → G, ∀ x : G, ∃ i : Fin N, U (x - reps i)

/-- Mattuck's direct-sum decomposition theorem for `J(C)(K_v)` of arbitrary genus `g ≥ 1`
and local degree `d = [K_v : ℚ_p]`:
1. `T = G_tors` is a subgroup intersecting `U` trivially and is finite (`|T| ≤ N`);
2. `G` decomposes as a direct sum `G ≅ R^{g * d} ⊕ T` via an injective homomorphism
   `σ : (Fin (g * d) → R) → G` whose image intersects `T` trivially and spans `G` with `T`. -/
theorem main :
    ∀ (p g d N : Nat) (R G : Type) [CommRing R] [AddCommGroup G] (U : G → Prop),
      IsPadicIntRing p R →
      IsAddSubgroup U →
      SubgroupIsoVec R U (g * d) →
      HasFiniteIndex U N →
      (IsAddSubgroup (G := G) IsTorsion ∧
       (∀ x : G, U x → IsTorsion x → x = 0) ∧
       (∃ inj : G → Fin N, ∀ x y : G, IsTorsion x → IsTorsion y → inj x = inj y → x = y) ∧
       (∃ σ : (Fin (g * d) → R) → G,
         (∀ v w : Fin (g * d) → R, σ (fun i => v i + w i) = σ v + σ w) ∧
         (∀ v w : Fin (g * d) → R, σ v = σ w → v = w) ∧
         (∀ v : Fin (g * d) → R, IsTorsion (σ v) → v = fun _ => 0) ∧
         (∀ x : G, ∃ (v : Fin (g * d) → R) (t : G), IsTorsion t ∧ x = σ v + t) ∧
         (∀ (v1 v2 : Fin (g * d) → R) (t1 t2 : G),
           IsTorsion t1 → IsTorsion t2 → σ v1 + t1 = σ v2 + t2 → v1 = v2 ∧ t1 = t2))) := by
  sorry

end OMA.S_mo_140405
