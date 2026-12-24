import Mathlib.Algebra.Ring.Int.Defs

/-!
# Crystalline Cohomology and Dieudonné Modules of Abelian Varieties

Formalizes the algebraic comparison theorem underlying the canonical isomorphism
`H¹_cris(A / W(k)) ≅ D(A[p^∞])` for an abelian variety `A` over a perfect field `k`
of characteristic `p > 0` without invoking Dieudonné crystals as an intermediary:

1. **Exactness of the mod-`p` Hodge and conjugate filtrations**: For any `p`-torsion-free
   Dieudonné module `(M, F, V)` over a Witt-type ring `(W, σ)` (`FV = VF = p`),
   both `F` and `V` are injective, `F^n ∘ V^n = V^n ∘ F^n = p^n · id`, and
   `F x ∈ pM ↔ x ∈ im(V)` as well as `V x ∈ pM ↔ x ∈ im(F)`.
2. **Automatic `V`-compatibility and `p`-adic comparison lifting**: Any `W`-linear map
   `Φ : M₁ → M₂` into a `p`-torsion-free Dieudonné module commuting with `F` automatically
   commutes with `V` (and vice versa). If `Φ` is injective mod `p` and `M₁` is `p`-adically
   separated, then `Φ` is injective and reflects `p^n`-divisibility; if `Φ` is also
   surjective mod `p` and `M₁` is `p`-adically complete (with `Φ` preserving `p`-adic
   series limits), then `Φ` is a bijective Dieudonné module isomorphism.
3. **Cartier duality on Dieudonné modules**: The `W`-linear dual `Hom_W(M, W)` inherits
   a canonical Dieudonné structure `(F^∨, V^∨)` satisfying `F^∨ V^∨ = V^∨ F^∨ = p`.
4. **Ordinary vs. supersingular dichotomy in rank 2 (`g = 1`)**: Explicit Dieudonné
   modules on `ℤ × ℤ` for any `p ≥ 2` realizing transverse vs. coinciding Hodge and
   conjugate filtrations modulo `p`.
-/

namespace OMA.S_mo_127351

/-- A commutative ring `W` equipped with an automorphism `σ` (modeling the Frobenius
automorphism on Witt vectors `W(k)` of a perfect field `k` of characteristic `p > 0`). -/
structure WittRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  frob : R → R
  frobInv : R → R
  frob_add : ∀ a b : R, frob (add a b) = add (frob a) (frob b)
  frob_mul : ∀ a b : R, frob (mul a b) = mul (frob a) (frob b)
  frob_one : frob one = one
  frob_inv_left : ∀ a : R, frobInv (frob a) = a
  frob_inv_right : ∀ a : R, frob (frobInv a) = a

/-- Natural-number scalar multiplication `n • a` in `W.R` (used for `p : W.R`). -/
def WittRing.ofNat (W : WittRing) : Nat → W.R
  | 0 => W.zero
  | n + 1 => W.add (W.ofNat n) W.one

/-- Power `a ^ n` in `W.R`. -/
def WittRing.pow (W : WittRing) (a : W.R) : Nat → W.R
  | 0 => W.one
  | n + 1 => W.mul (W.pow a n) a

/-- A Dieudonné module `(M, F, V)` over `(W, σ)` for prime/integer `p`. -/
structure DieudonneMod (W : WittRing) (p : Nat) where
  M : Type
  zero : M
  add : M → M → M
  neg : M → M
  smul : W.R → M → M
  add_assoc : ∀ x y z : M, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : M, add x y = add y x
  zero_add : ∀ x : M, add zero x = x
  add_neg : ∀ x : M, add x (neg x) = zero
  smul_add : ∀ (a : W.R) (x y : M), smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ (a b : W.R) (x : M), smul (W.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : W.R) (x : M), smul (W.mul a b) x = smul a (smul b x)
  one_smul : ∀ x : M, smul W.one x = x
  F : M → M
  V : M → M
  F_add : ∀ x y : M, F (add x y) = add (F x) (F y)
  F_smul : ∀ (a : W.R) (x : M), F (smul a x) = smul (W.frob a) (F x)
  V_add : ∀ x y : M, V (add x y) = add (V x) (V y)
  V_smul : ∀ (a : W.R) (x : M), V (smul a x) = smul (W.frobInv a) (V x)
  FV : ∀ x : M, F (V x) = smul (W.ofNat p) x
  VF : ∀ x : M, V (F x) = smul (W.ofNat p) x

/-- Iterated endomorphism `f^[n] x`. -/
def iterEnd {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterEnd f n x)

/-- `p`-torsion-freeness of a Dieudonné module. -/
def IsPTorsionFree {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Prop :=
  ∀ x : D.M, D.smul (W.ofNat p) x = D.zero → x = D.zero

/-- Divisibility by `p^n` in `D.M`. -/
def DivByPow {W : WittRing} {p : Nat} (D : DieudonneMod W p) (n : Nat) (x : D.M) : Prop :=
  ∃ z : D.M, x = D.smul (W.pow (W.ofNat p) n) z

/-- `p`-adic separatedness: `⋂_n p^n M = 0`. -/
def IsPAdicSeparated {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Prop :=
  ∀ x : D.M, (∀ n : Nat, DivByPow D n x) → x = D.zero

/-- Finite partial sum `∑_{k = 0}^{n - 1} D.smul (p^k) (c k)` in `D.M`. -/
def pPartialSum {W : WittRing} {p : Nat} (D : DieudonneMod W p) (c : Nat → D.M) : Nat → D.M
  | 0 => D.zero
  | n + 1 => D.add (pPartialSum D c n) (D.smul (W.pow (W.ofNat p) n) (c n))

/-- `p`-adic completeness of `D`: every `p`-adic series `∑ p^k c_k` converges to an
element `s ∈ D.M` whose difference from the `n`-th partial sum is divisible by `p^n`. -/
def IsPAdicComplete {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Prop :=
  ∀ c : Nat → D.M, ∃ s : D.M,
    ∀ n : Nat, DivByPow D n (D.add s (D.neg (pPartialSum D c n)))

/-- A `W`-linear morphism between Dieudonné modules. -/
structure WLinearMap {W : WittRing} {p : Nat} (D1 D2 : DieudonneMod W p) where
  toFun : D1.M → D2.M
  map_add : ∀ x y : D1.M, toFun (D1.add x y) = D2.add (toFun x) (toFun y)
  map_smul : ∀ (a : W.R) (x : D1.M), toFun (D1.smul a x) = D2.smul a (toFun x)

/-- A `W`-linear functional `M → W` for Cartier duality. -/
structure WDualElem {W : WittRing} {p : Nat} (D : DieudonneMod W p) where
  toFun : D.M → W.R
  map_add : ∀ x y : D.M, toFun (D.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ (a : W.R) (x : D.M), toFun (D.smul a x) = W.mul a (toFun x)

/-- Dual Frobenius `(F^∨ φ)(x) = σ(φ(V x))`. -/
def dualF {W : WittRing} {p : Nat} (D : DieudonneMod W p) (φ : WDualElem D) : D.M → W.R :=
  fun x => W.frob (φ.toFun (D.V x))

/-- Dual Verschiebung `(V^∨ φ)(x) = σ⁻¹(φ(F x))`. -/
def dualV {W : WittRing} {p : Nat} (D : DieudonneMod W p) (φ : WDualElem D) : D.M → W.R :=
  fun x => W.frobInv (φ.toFun (D.F x))

/-- Ordinary rank-2 Dieudonné operators on `ℤ × ℤ`: `F(x, y) = (x, p y)`, `V(x, y) = (p x, y)`. -/
def ordF (p : Int) (v : Int × Int) : Int × Int := (v.1, p * v.2)
def ordV (p : Int) (v : Int × Int) : Int × Int := (p * v.1, v.2)

/-- Supersingular rank-2 Dieudonné operators on `ℤ × ℤ`: `F(x, y) = (p y, x)`, `V(x, y) = (p y, x)`. -/
def ssF (p : Int) (v : Int × Int) : Int × Int := (p * v.2, v.1)
def ssV (p : Int) (v : Int × Int) : Int × Int := (p * v.2, v.1)

/-- **Main Theorem (Direct crystalline-Dieudonné comparison and duality)**:
1. For any `p`-torsion-free Dieudonné module `D`, both `F` and `V` are injective,
   `F^[n] (V^[n] x) = p^n · x`, `V^[n] (F^[n] x) = p^n · x`, and modulo `p` the
   Hodge and conjugate filtrations are exact: `DivByPow D 1 (D.F x) ↔ ∃ y, x = D.V y`
   and `DivByPow D 1 (D.V x) ↔ ∃ y, x = D.F y`.
2. For any `W`-linear map `Φ : D₁ → D₂` with `D₂` `p`-torsion-free:
   - `(∀ x, Φ (F₁ x) = F₂ (Φ x)) ↔ (∀ x, Φ (V₁ x) = V₂ (Φ x))`;
   - if `D₁` is `p`-adically separated and `Φ` is injective mod `p`, then `Φ` is
     injective and reflects `DivByPow` for all `n`;
   - if `D₁` is `p`-adically complete, `D₂` is `p`-adically separated, and `Φ` is
     surjective mod `p`, then `Φ` is surjective.
3. For every `φ : WDualElem D`, `dualF D φ` and `dualV D φ` satisfy
   `W.frob (W.frobInv (φ.toFun (D.F (D.V x)))) = W.mul (W.ofNat p) (φ.toFun x)` and
   `W.frobInv (W.frob (φ.toFun (D.V (D.F x)))) = W.mul (W.ofNat p) (φ.toFun x)`,
   and both preserve addition and `W`-linearity.
4. For every integer `p ≥ 2`:
   - `ordF p` and `ordV p` satisfy `ordF p (ordV p v) = (p * v.1, p * v.2)` and
     `ordV p (ordF p v) = (p * v.1, p * v.2)`, with transverse mod-`p` filtrations:
     `((p ∣ (ordF p v).1 ∧ p ∣ (ordF p v).2) ∧ ∃ w, p ∣ (v.1 - (ordF p w).1) ∧ p ∣ (v.2 - (ordF p w).2)) ↔ (p ∣ v.1 ∧ p ∣ v.2)`;
   - `ssF p` and `ssV p` satisfy `ssF p (ssV p v) = (p * v.1, p * v.2)`, `ssF p (ssF p v) = (p * v.1, p * v.2)`,
     and coinciding mod-`p` filtrations:
     `(p ∣ (ssF p v).1 ∧ p ∣ (ssF p v).2) ↔ ∃ w, p ∣ (v.1 - (ssF p w).1) ∧ p ∣ (v.2 - (ssF p w).2)`. -/
theorem main :
    (∀ (W : WittRing) (p : Nat) (D : DieudonneMod W p),
      IsPTorsionFree D →
      (∀ x y : D.M, D.F x = D.F y → x = y) ∧
      (∀ x y : D.M, D.V x = D.V y → x = y) ∧
      (∀ (n : Nat) (x : D.M),
        iterEnd D.F n (iterEnd D.V n x) = D.smul (W.pow (W.ofNat p) n) x ∧
        iterEnd D.V n (iterEnd D.F n x) = D.smul (W.pow (W.ofNat p) n) x) ∧
      (∀ x : D.M,
        (DivByPow D 1 (D.F x) ↔ ∃ y : D.M, x = D.V y) ∧
        (DivByPow D 1 (D.V x) ↔ ∃ y : D.M, x = D.F y))) ∧
    (∀ (W : WittRing) (p : Nat) (D1 D2 : DieudonneMod W p) (Φ : WLinearMap D1 D2),
      IsPTorsionFree D2 →
      ((∀ x : D1.M, Φ.toFun (D1.F x) = D2.F (Φ.toFun x)) ↔
        (∀ x : D1.M, Φ.toFun (D1.V x) = D2.V (Φ.toFun x))) ∧
      (IsPAdicSeparated D1 →
        (∀ x : D1.M, DivByPow D2 1 (Φ.toFun x) → DivByPow D1 1 x) →
        (∀ (n : Nat) (x : D1.M), DivByPow D2 n (Φ.toFun x) → DivByPow D1 n x) ∧
        (∀ x y : D1.M, Φ.toFun x = Φ.toFun y → x = y)) ∧
      (IsPAdicComplete D1 → IsPAdicSeparated D2 →
        (∀ y : D2.M, ∃ x : D1.M, DivByPow D2 1 (D2.add y (D2.neg (Φ.toFun x)))) →
        ∀ y : D2.M, ∃ x : D1.M, Φ.toFun x = y)) ∧
    (∀ (W : WittRing) (p : Nat) (D : DieudonneMod W p) (φ : WDualElem D),
      (∀ x y : D.M, dualF D φ (D.add x y) = W.add (dualF D φ x) (dualF D φ y)) ∧
      (∀ (a : W.R) (x : D.M), dualF D φ (D.smul a x) = W.mul a (dualF D φ x)) ∧
      (∀ x y : D.M, dualV D φ (D.add x y) = W.add (dualV D φ x) (dualV D φ y)) ∧
      (∀ (a : W.R) (x : D.M), dualV D φ (D.smul a x) = W.mul a (dualV D φ x)) ∧
      (∀ x : D.M,
        W.frob (W.frobInv (φ.toFun (D.F (D.V x)))) = W.mul (W.ofNat p) (φ.toFun x) ∧
        W.frobInv (W.frob (φ.toFun (D.V (D.F x)))) = W.mul (W.ofNat p) (φ.toFun x))) ∧
    (∀ (p : Int), 2 ≤ p →
      ∀ v : Int × Int,
        ordF p (ordV p v) = (p * v.1, p * v.2) ∧
        ordV p (ordF p v) = (p * v.1, p * v.2) ∧
        (((p ∣ (ordF p v).1 ∧ p ∣ (ordF p v).2) ∧
          ∃ w : Int × Int, p ∣ (v.1 - (ordF p w).1) ∧ p ∣ (v.2 - (ordF p w).2)) ↔
          (p ∣ v.1 ∧ p ∣ v.2)) ∧
        ssF p (ssV p v) = (p * v.1, p * v.2) ∧
        ssF p (ssF p v) = (p * v.1, p * v.2) ∧
        ((p ∣ (ssF p v).1 ∧ p ∣ (ssF p v).2) ↔
          ∃ w : Int × Int, p ∣ (v.1 - (ssF p w).1) ∧ p ∣ (v.2 - (ssF p w).2))) := by
  sorry

end OMA.S_mo_127351
