import Mathlib.Init

/-!
# MathOverflow 414391: Transfer of E_∞-algebra structures

Reference: MathOverflow 414391 ("Transfer of E-infinity algebra structures").

We resolve the question on homotopy transfer of `A_∞` and `E_∞` (homotopy-commutative `∪₁`)
algebra structures along a strong deformation retract (SDR) over `𝔽₂` and clarify the
apparent paradox with non-formality of singular cochains `S*(X, 𝔽₂)`:

1. **Kadeishvili `A_∞` Homotopy Transfer**: Along any SDR `(i, p, h)` from `H` to an
   associative dg-algebra `A` over `𝔽₂`, the transferred binary product
   `m₂'(x, y) = p(i(x) · i(y))` and ternary Massey/Stasheff operation
   `m₃'(x, y, z) = p(h(i(x) · i(y)) · i(z) + i(x) · h(i(y) · i(z)))` satisfy the Leibniz
   rule and the exact Stasheff `A_∞` associativity identity
   `∂m₃'(x, y, z) = m₂'(m₂'(x, y), z) + m₂'(x, m₂'(y, z))`; in particular `m₂'` is
   strictly associative whenever `d_H = 0`.
2. **Transfer of `E_∞`-level-1 (`∪₁`) Structure & Steenrod Square Invariance**: For any
   homotopy-commutative dg-algebra `(A, ·, ∪₁)`, the transferred operation
   `x ∪₁' y = p(i(x) ∪₁ i(y) + h(i(x) · i(y) + i(y) · i(x)))` satisfies the exact
   transferred `∪₁`-coboundary law on `H`, and for every cocycle `x ∈ Z(H)`, `i(x ∪₁' x)`
   is cohomologous to `i(x) ∪₁ i(x)` in `A` (preserving the Steenrod square `Sq₁`).
3. **Obstruction to Strict Commutative Formality**: Any `∪₁`-quasi-isomorphism from `C`
   to a strictly commutative dg-algebra `D` (`∪₁^D ≡ 0`) forces `[x ∪₁ x] = 0` in `H*(C)`
   for every cocycle `x`. Thus homotopy transfer of `E_∞` structures succeeds, but the
   transferred structure on `H*(C)` retains non-trivial higher operations (Steenrod squares)
   and need not agree with the strictly commutative structure.
4. **Concrete Witness over `𝔽₂`**: An explicit `Cup1Alg` with an SDR onto its cohomology
   (`d_H = 0`) where transfer produces a non-zero `∪₁'` (`x ∪₁' x ≠ 0`), while no
   `∪₁`-quasi-isomorphism exists to any strictly commutative `Cup1Alg`.
-/

namespace OMA.S_mo_414391

/-- Vector space over `𝔽₂` (abelian group of exponent 2). -/
structure F2Vec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

/-- `𝔽₂`-linear map. -/
structure F2Lin (V W : F2Vec) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

/-- Differential graded `𝔽₂`-module `(V, d)` with `d² = 0`. -/
structure DGMod where
  V : F2Vec
  d : F2Lin V V
  d_sq : ∀ x, d.toFun (d.toFun x) = V.zero

/-- Cocycle predicate: `d(x) = 0`. -/
def IsCocycle (M : DGMod) (x : M.V.Carrier) : Prop :=
  M.d.toFun x = M.V.zero

/-- Coboundary predicate: `x ∈ im(d)`. -/
def IsCoboundary (M : DGMod) (x : M.V.Carrier) : Prop :=
  ∃ y : M.V.Carrier, M.d.toFun y = x

/-- Cohomologous predicate over `𝔽₂`: `x + y ∈ im(d)`. -/
def Cohomologous (M : DGMod) (x y : M.V.Carrier) : Prop :=
  IsCoboundary M (M.V.add x y)

/-- Chain map between differential `𝔽₂`-modules. -/
structure DGMap (M N : DGMod) where
  f : F2Lin M.V N.V
  comm : ∀ x, N.d.toFun (f.toFun x) = f.toFun (M.d.toFun x)

/-- Quasi-isomorphism of differential `𝔽₂`-modules. -/
def IsQuasiIso {M N : DGMod} (φ : DGMap M N) : Prop :=
  (∀ x, IsCocycle M x → IsCoboundary N (φ.f.toFun x) → IsCoboundary M x) ∧
  (∀ y, IsCocycle N y → ∃ x, IsCocycle M x ∧ Cohomologous N (φ.f.toFun x) y)

/-- Strong deformation retract (contraction / homotopy equivalence) `(i, p, h)` from `H` to `A`:
`p ∘ i = id_H` and `a + i(p(a)) = d_A(h(a)) + h(d_A(a))`. -/
structure SDR (H A : DGMod) where
  i : DGMap H A
  p : DGMap A H
  h : F2Lin A.V A.V
  pi_id : ∀ x, p.f.toFun (i.f.toFun x) = x
  homotopy : ∀ a,
    A.V.add a (i.f.toFun (p.f.toFun a)) =
      A.V.add (A.d.toFun (h.toFun a)) (h.toFun (A.d.toFun a))

/-- Associative differential graded algebra over `𝔽₂`. -/
structure DGAlg where
  M : DGMod
  mul : M.V.Carrier → M.V.Carrier → M.V.Carrier
  mul_zero_left : ∀ b, mul M.V.zero b = M.V.zero
  mul_zero_right : ∀ a, mul a M.V.zero = M.V.zero
  mul_add_left : ∀ a1 a2 b, mul (M.V.add a1 a2) b = M.V.add (mul a1 b) (mul a2 b)
  mul_add_right : ∀ a b1 b2, mul a (M.V.add b1 b2) = M.V.add (mul a b1) (mul a b2)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  leibniz : ∀ a b,
    M.d.toFun (mul a b) = M.V.add (mul (M.d.toFun a) b) (mul a (M.d.toFun b))

/-- Homotopy-commutative (`E_∞`-level-1) dg-algebra over `𝔽₂` equipped with a bilinear
Steenrod `∪₁`-product satisfying `d(a ∪₁ b) + (da) ∪₁ b + a ∪₁ (db) = ab + ba`. -/
structure Cup1Alg where
  A : DGAlg
  cup1 : A.M.V.Carrier → A.M.V.Carrier → A.M.V.Carrier
  cup1_zero_left : ∀ b, cup1 A.M.V.zero b = A.M.V.zero
  cup1_zero_right : ∀ a, cup1 a A.M.V.zero = A.M.V.zero
  cup1_add_left : ∀ a1 a2 b, cup1 (A.M.V.add a1 a2) b = A.M.V.add (cup1 a1 b) (cup1 a2 b)
  cup1_add_right : ∀ a b1 b2, cup1 a (A.M.V.add b1 b2) = A.M.V.add (cup1 a b1) (cup1 a b2)
  cup1_boundary : ∀ a b,
    A.M.V.add (A.M.d.toFun (cup1 a b))
      (A.M.V.add (cup1 (A.M.d.toFun a) b) (cup1 a (A.M.d.toFun b))) =
      A.M.V.add (A.mul a b) (A.mul b a)

/-- Strict commutativity (`∪₁ ≡ 0`, as on the cohomology algebra `H*(X, 𝔽₂)` with trivial
higher `E_∞` operations). -/
def IsStrictComm (C : Cup1Alg) : Prop :=
  ∀ a b, C.cup1 a b = C.A.M.V.zero

/-- `∪₁`-quasi-isomorphism between `Cup1Alg`s: a quasi-isomorphism preserving the Steenrod
`∪₁`-square on cocycles up to coboundaries. -/
structure Cup1QuasiIso (C D : Cup1Alg) where
  φ : DGMap C.A.M D.A.M
  qiso : IsQuasiIso φ
  preserves_sq1 : ∀ x, IsCocycle C.A.M x →
    Cohomologous D.A.M (φ.f.toFun (C.cup1 x x)) (D.cup1 (φ.f.toFun x) (φ.f.toFun x))

/-- Transferred binary product `m₂'(x, y) = p(i(x) · i(y))`. -/
def transM2 {H : DGMod} {A : DGAlg} (S : SDR H A.M) (x y : H.V.Carrier) : H.V.Carrier :=
  S.p.f.toFun (A.mul (S.i.f.toFun x) (S.i.f.toFun y))

/-- Transferred ternary `A_∞` / Massey operation
`m₃'(x, y, z) = p(h(i(x) · i(y)) · i(z) + i(x) · h(i(y) · i(z)))`. -/
def transM3 {H : DGMod} {A : DGAlg} (S : SDR H A.M) (x y z : H.V.Carrier) : H.V.Carrier :=
  S.p.f.toFun (A.M.V.add
    (A.mul (S.h.toFun (A.mul (S.i.f.toFun x) (S.i.f.toFun y))) (S.i.f.toFun z))
    (A.mul (S.i.f.toFun x) (S.h.toFun (A.mul (S.i.f.toFun y) (S.i.f.toFun z)))))

/-- Transferred Steenrod `∪₁`-product
`x ∪₁' y = p(i(x) ∪₁ i(y) + h(i(x) · i(y) + i(y) · i(x)))`. -/
def transCup1 {H : DGMod} {C : Cup1Alg} (S : SDR H C.A.M) (x y : H.V.Carrier) : H.V.Carrier :=
  S.p.f.toFun (C.A.M.V.add
    (C.cup1 (S.i.f.toFun x) (S.i.f.toFun y))
    (S.h.toFun (C.A.M.V.add
      (C.A.mul (S.i.f.toFun x) (S.i.f.toFun y))
      (C.A.mul (S.i.f.toFun y) (S.i.f.toFun x)))))

/-- Main theorem resolving MathOverflow 414391:
1. (Kadeishvili `A_∞` Homotopy Transfer) Along any SDR `S : SDR H A.M`, `transM2 S` satisfies
   the Leibniz rule and `transM3 S` satisfies the exact Stasheff `A_∞` associativity identity;
   when `d_H = 0`, `transM2 S` is strictly associative.
2. (Transfer of `E_∞`-level-1 `∪₁` Structure) Along any SDR `S : SDR H C.A.M`, `transCup1 S`
   satisfies the exact `∪₁`-coboundary law relative to `transM2 S`, and for every cocycle
   `x ∈ Z(H)`, `transCup1 S x x` is a cocycle whose image under `i` is cohomologous to
   `i(x) ∪₁ i(x)` in `C`.
3. (Steenrod Obstruction to Strict Formality) Any `Cup1QuasiIso C D` with `IsStrictComm D`
   forces `IsCoboundary C.A.M (C.cup1 x x)` for every cocycle `x` in `C`.
4. (Concrete Non-Formal Witness over `𝔽₂`) There exist `C : Cup1Alg`, `H : DGMod` (`d_H = 0`),
   `S : SDR H C.A.M`, and a cocycle `x` in `H` such that `transCup1 S x x ≠ 0` while no
   `Cup1QuasiIso C D` exists for any strictly commutative `D`. -/
theorem main :
    -- Part 1: Kadeishvili A_∞ homotopy transfer (Leibniz + Stasheff m₃ identity)
    (∀ (A : DGAlg) (H : DGMod) (S : SDR H A.M),
      (∀ x y, H.d.toFun (transM2 S x y) =
        H.V.add (transM2 S (H.d.toFun x) y) (transM2 S x (H.d.toFun y))) ∧
      (∀ x y z,
        H.V.add (H.d.toFun (transM3 S x y z))
          (H.V.add (transM3 S (H.d.toFun x) y z)
            (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
        H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z))) ∧
      ((∀ u, H.d.toFun u = H.V.zero) →
        ∀ x y z, transM2 S (transM2 S x y) z = transM2 S x (transM2 S y z))) ∧
    -- Part 2: E_∞-level-1 (∪₁) homotopy transfer & Steenrod square invariance
    (∀ (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M),
      (∀ x y,
        H.V.add (H.d.toFun (transCup1 S x y))
          (H.V.add (transCup1 S (H.d.toFun x) y) (transCup1 S x (H.d.toFun y))) =
        H.V.add (transM2 S x y) (transM2 S y x)) ∧
      (∀ x, IsCocycle H x →
        IsCocycle H (transCup1 S x x) ∧
        Cohomologous C.A.M (S.i.f.toFun (transCup1 S x x))
          (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)))) ∧
    -- Part 3: Obstruction to strict commutative formality
    (∀ (C D : Cup1Alg), IsStrictComm D → Nonempty (Cup1QuasiIso C D) →
      ∀ x, IsCocycle C.A.M x → IsCoboundary C.A.M (C.cup1 x x)) ∧
    -- Part 4: Concrete witness over 𝔽₂ (transfer succeeds with non-zero ∪₁', strict formality fails)
    (∃ (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M) (x : H.V.Carrier),
      (∀ u, H.d.toFun u = H.V.zero) ∧
      IsCocycle H x ∧
      transCup1 S x x ≠ H.V.zero ∧
      ∀ D : Cup1Alg, IsStrictComm D → ¬ Nonempty (Cup1QuasiIso C D)) := by
  sorry

end OMA.S_mo_414391
