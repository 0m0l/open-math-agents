import Mathlib.Logic.Basic

namespace OMA.S_mo_374992

/-!
# Equivalence of Ribet's Theorem 1.1 and Theorem 1.2 via the Artin Symbol (MO 374992)

In Ribet's 1976 Inventiones paper proving the converse to Herbrand's theorem
for `K = Q(mu_p)` and `Delta = Gal(K / Q) = (Z / p Z)^x` (of order `p - 1`,
coprime to `p`), Theorem 1.1 asserts that the `chi^(1-k)`-eigenspace
`A(chi^(1-k))` of `A = Cl(K) / p Cl(K)` is nonzero, while Theorem 1.2 asserts
the existence of an unramified abelian degree-`p` extension `L / K` on which
`Delta` acts via `chi^(1-k)` (equivalently, a surjective `Delta`-equivariant
`F_p`-linear quotient `G = Gal(H / K) ->> F_p(chi^(1-k))`, where `H` is the
maximal unramified abelian exponent-`p` extension of `K`).

We formalize this equivalence from first principles for any prime `p`, any
finite-dimensional `F_p[Delta]`-modules `A` and `G`, any `Delta`-equivariant
Artin reciprocity isomorphism `theta : A -> G`, and any character exponent `r`:
1. The character projection operator `charProj M r` maps every vector into
   the `chi^r`-eigenspace and acts as the identity on the `chi^r`-eigenspace.
2. `HasNonzeroEigenspace A r <-> HasDegreePQuotient G r`, proving that
   Theorem 1.1 and Theorem 1.2 are equivalent by functoriality of the Artin
   symbol together with semisimplicity of `F_p[Delta]` (`gcd(p - 1, p) = 1`).
-/

/-- Primality of a natural number `p`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Addition in `F_p = Fin p`. -/
def fpAdd (p : Nat) (hp : p ≥ 2) (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ (by omega)⟩

/-- Multiplication in `F_p = Fin p`. -/
def fpMul (p : Nat) (hp : p ≥ 2) (x y : Fin p) : Fin p :=
  ⟨(x.val * y.val) % p, Nat.mod_lt _ (by omega)⟩

/-- Power `a^k mod p` in `F_p = Fin p`. -/
def fpPow (p : Nat) (hp : p ≥ 2) (a : Nat) : Nat → Fin p
  | 0 => ⟨1 % p, Nat.mod_lt _ (by omega)⟩
  | k + 1 => ⟨(a * (fpPow p hp a k).val) % p, Nat.mod_lt _ (by omega)⟩

/-- Zero vector in `F_p^n`. -/
def vecZero (n p : Nat) (hp : p ≥ 2) : Fin n → Fin p :=
  fun _ => ⟨0, by omega⟩

/-- Vector addition in `F_p^n`. -/
def vecAdd (p : Nat) (hp : p ≥ 2) {n : Nat} (v w : Fin n → Fin p) : Fin n → Fin p :=
  fun i => fpAdd p hp (v i) (w i)

/-- Scalar multiplication in `F_p^n`. -/
def vecSmul (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) (v : Fin n → Fin p) : Fin n → Fin p :=
  fun i => fpMul p hp c (v i)

/-- Finite sum of vectors `f 0 + f 1 + ... + f (k - 1)` in `F_p^n`. -/
def vecSum (p : Nat) (hp : p ≥ 2) {n : Nat} : Nat → (Nat → Fin n → Fin p) → (Fin n → Fin p)
  | 0, _ => vecZero n p hp
  | k + 1, f => vecAdd p hp (vecSum p hp k f) (f k)

/-- An `F_p`-linear action of `Delta = (Z / p Z)^x = {a | 1 <= a < p}` on `F_p^n`. -/
structure DeltaModule (p n : Nat) (hp : IsPrime p) where
  act : (a : Nat) → 1 ≤ a → a < p → (Fin n → Fin p) → (Fin n → Fin p)
  act_one : ∀ v, act 1 (Nat.le_refl 1) hp.1 v = v
  act_mul : ∀ a b (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p)
      (hab1 : 1 ≤ (a * b) % p) (habp : (a * b) % p < p) v,
      act ((a * b) % p) hab1 habp v = act a ha1 hap (act b hb1 hbp v)
  act_add : ∀ a ha1 hap v w,
      act a ha1 hap (vecAdd p hp.1 v w) = vecAdd p hp.1 (act a ha1 hap v) (act a ha1 hap w)
  act_smul : ∀ a ha1 hap c v,
      act a ha1 hap (vecSmul p hp.1 c v) = vecSmul p hp.1 c (act a ha1 hap v)

/-- A `Delta`-equivariant `F_p`-linear isomorphism `theta : A -> G`
    (abstracting the Artin reciprocity isomorphism `Cl(K)/pCl(K) -> Gal(H/K)`
    and functoriality of the Artin symbol). -/
structure ArtinIso {p m n : Nat} {hp : IsPrime p}
    (A : DeltaModule p m hp) (G : DeltaModule p n hp) where
  toFun : (Fin m → Fin p) → (Fin n → Fin p)
  invFun : (Fin n → Fin p) → (Fin m → Fin p)
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_add : ∀ v₁ v₂, toFun (vecAdd p hp.1 v₁ v₂) = vecAdd p hp.1 (toFun v₁) (toFun v₂)
  map_smul : ∀ c v, toFun (vecSmul p hp.1 c v) = vecSmul p hp.1 c (toFun v)
  map_act : ∀ a ha1 hap v, toFun (A.act a ha1 hap v) = G.act a ha1 hap (toFun v)

/-- Membership in the `chi^r`-eigenspace of a `Delta`-module `M`. -/
def InEigenspace {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp) (r : Nat)
    (v : Fin n → Fin p) : Prop :=
  ∀ a (ha1 : 1 ≤ a) (hap : a < p), M.act a ha1 hap v = vecSmul p hp.1 (fpPow p hp.1 a r) v

/-- Theorem 1.1 condition: the `chi^r`-eigenspace `M(chi^r)` is nonzero. -/
def HasNonzeroEigenspace {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp) (r : Nat) : Prop :=
  ∃ v : Fin n → Fin p, v ≠ vecZero n p hp.1 ∧ InEigenspace M r v

/-- Theorem 1.2 condition: there exists a surjective `Delta`-equivariant
    `F_p`-linear quotient `M ->> F_p(chi^r)` (corresponding by Galois theory
    to a degree-`p` unramified abelian extension `L / K` with `Delta` acting
    on `Gal(L / K)` by `chi^r`). -/
def HasDegreePQuotient {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp) (r : Nat) : Prop :=
  ∃ ψ : (Fin n → Fin p) → Fin p,
    (∀ v w, ψ (vecAdd p hp.1 v w) = fpAdd p hp.1 (ψ v) (ψ w)) ∧
    (∀ c v, ψ (vecSmul p hp.1 c v) = fpMul p hp.1 c (ψ v)) ∧
    (∀ y : Fin p, ∃ v, ψ v = y) ∧
    (∀ a (ha1 : 1 ≤ a) (hap : a < p) v,
      ψ (M.act a ha1 hap v) = fpMul p hp.1 (fpPow p hp.1 a r) (ψ v))

/-- Character idempotent projection onto the `chi^r`-eigenspace:
    `e_r(v) = (p - 1) * sum_{a=1}^{p-1} a^((p - 1) - r % (p - 1)) * (a . v)`. -/
def charProj {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp) (r : Nat)
    (v : Fin n → Fin p) : Fin n → Fin p :=
  let s := (p - 1) - r % (p - 1)
  let negOne : Fin p := ⟨p - 1, by have := hp.1; omega⟩
  vecSmul p hp.1 negOne
    (vecSum p hp.1 (p - 1) (fun j =>
      if hj : j < p - 1 then
        vecSmul p hp.1 (fpPow p hp.1 (j + 1) s) (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
      else
        vecZero n p hp.1))

/-- Main theorem for MO 374992:
    (1) `charProj M r` projects into the `chi^r`-eigenspace and fixes every
        element of the `chi^r`-eigenspace.
    (2) Under any `Delta`-equivariant Artin reciprocity isomorphism `A -> G`,
        Ribet's Theorem 1.1 (`HasNonzeroEigenspace A r`) is equivalent to
        Theorem 1.2 (`HasDegreePQuotient G r`). -/
theorem main :
    (∀ (p n : Nat) (hp : IsPrime p) (M : DeltaModule p n hp) (r : Nat) (v : Fin n → Fin p),
        InEigenspace M r (charProj M r v) ∧
        (InEigenspace M r v → charProj M r v = v)) ∧
    (∀ (p m n : Nat) (hp : IsPrime p)
        (A : DeltaModule p m hp) (G : DeltaModule p n hp)
        (r : Nat),
        ArtinIso A G → (HasNonzeroEigenspace A r ↔ HasDegreePQuotient G r)) := by
  sorry

end OMA.S_mo_374992
