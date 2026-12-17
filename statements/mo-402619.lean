import Mathlib.Logic.Basic

namespace OMA.S_mo_402619

/-- Exact Gaussian rationals `ℚ(i)` used to express the complexification of
real semisimple Lie algebras (`sl₂(ℝ)` and `su(2)`) and their finite-dimensional
representations without floating-point or non-constructive real numbers. -/
structure RatC where
  re : Rat
  im : Rat

def ratCAdd (x y : RatC) : RatC := ⟨x.re + y.re, x.im + y.im⟩
def ratCSub (x y : RatC) : RatC := ⟨x.re - y.re, x.im - y.im⟩
def ratCMul (x y : RatC) : RatC := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def ratCConj (x : RatC) : RatC := ⟨x.re, -x.im⟩
def ratCOfInt (k : Int) : RatC := ⟨(k : Rat), 0⟩
def ratCI : RatC := ⟨0, 1⟩

/-- Pointwise vector operations on `Fin (m + 1) → RatC`. -/
def vecAdd {n : Nat} (u v : Fin n → RatC) : Fin n → RatC :=
  fun k => ratCAdd (u k) (v k)

def vecSub {n : Nat} (u v : Fin n → RatC) : Fin n → RatC :=
  fun k => ratCSub (u k) (v k)

def vecSmul {n : Nat} (c : RatC) (v : Fin n → RatC) : Fin n → RatC :=
  fun k => ratCMul c (v k)

/-- Lie bracket `[A, B](v) = A(B(v)) - B(A(v))` of two linear operators. -/
def opBracket {n : Nat} (A B : (Fin n → RatC) → (Fin n → RatC)) (v : Fin n → RatC) :
    Fin n → RatC :=
  vecSub (A (B v)) (B (A v))

/-- Weight `m - 2k` of the `k`-th basis vector in the `(m + 1)`-dimensional
irreducible `sl₂`-representation `V_m`. -/
def sl2Weight (m : Nat) (k : Fin (m + 1)) : Int :=
  (m : Int) - 2 * (k.val : Int)

/-- Cartan generator `H_m` on `V_m`: `(H_m v)_k = (m - 2k) v_k`. -/
def sl2H (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  fun k => ratCMul (ratCOfInt (sl2Weight m k)) (v k)

/-- Raising generator `E_m` on `V_m`: `(E_m v)_k = (k + 1) v_{k+1}` for `k < m`,
and `0` for `k = m`. -/
def sl2E (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  fun k =>
    if h : k.val < m then
      ratCMul (ratCOfInt ((k.val + 1 : Nat) : Int)) (v ⟨k.val + 1, Nat.succ_lt_succ h⟩)
    else
      ratCOfInt 0

/-- Lowering generator `F_m` on `V_m`: `(F_m v)_k = (m - k + 1) v_{k-1}` for `k > 0`,
and `0` for `k = 0`. -/
def sl2F (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  fun k =>
    if h : 0 < k.val then
      ratCMul (ratCOfInt ((m - k.val + 1 : Nat) : Int))
        (v ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) k.isLt⟩)
    else
      ratCOfInt 0

/-- Compact real form `su(2)` generators on `V_m`:
`X₁ = i(E + F)`, `X₂ = F - E`, `X₃ = iH`, satisfying
`[X₁, X₂] = 2 X₃`, `[X₂, X₃] = 2 X₁`, `[X₃, X₁] = 2 X₂`. -/
def su2X1 (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  vecSmul ratCI (vecAdd (sl2E m v) (sl2F m v))

def su2X2 (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  vecSub (sl2F m v) (sl2E m v)

def su2X3 (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  vecSmul ratCI (sl2H m v)

/-- Coordinatewise complex conjugation on `V_m`, defining the invariant real
structure for the split real form `sl₂(ℝ)`. -/
def splitConj (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  fun k => ratCConj (v k)

/-- The canonical conjugate-linear `su(2)`-equivariant structure map `J_m` on `V_m`:
`(J_m v)_k = (-1)^k * conj(v_{m - k})`. It satisfies `J_m² = +id` for even `m`
(real/orthogonal type) and `J_m² = -id` for odd `m` (quaternionic/symplectic type). -/
def su2Struct (m : Nat) (v : Fin (m + 1) → RatC) : Fin (m + 1) → RatC :=
  fun k =>
    let sign : Int := if k.val % 2 = 0 then 1 else -1
    ratCMul (ratCOfInt sign) (ratCConj (v ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩))

/-- Number of indices `i : Fin n` satisfying `p i = true`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      finCount (fun i : Fin n => p i.castSucc) +
      (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Sum of an integer-valued function on `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Formal character of the concrete `(m + 1)`-dimensional representation `V_m`,
defined directly as the multiplicity of weight `k` in the spectrum of `sl2H m`. -/
def weightMult (m : Nat) (k : Int) : Int :=
  (finCount (fun j : Fin (m + 1) => decide (sl2Weight m j = k)) : Int)

/-- Weyl denominator `Δ(q) = q - q⁻¹` as a formal Laurent polynomial `Int → Int`. -/
def weylDenom (k : Int) : Int :=
  (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)

/-- Weyl numerator `q^{m+1} - q^{-(m+1)}` as a formal Laurent polynomial `Int → Int`. -/
def weylNum (m : Nat) (k : Int) : Int :=
  (if k = (m : Int) + 1 then 1 else 0) - (if k = -((m : Int) + 1) then 1 else 0)

/-- Convolution product `(f * g)_k = ∑_{j = -B}^{B} f(j) g(k - j)` of formal
Laurent polynomials where `f` is supported in `[-B, B]`. -/
def laurentMul (B : Nat) (f g : Int → Int) (k : Int) : Int :=
  finSumInt (fun j : Fin (2 * B + 1) =>
    let e : Int := (j.val : Int) - (B : Int)
    f e * g (k - e))

/-- Evaluation at `q = 1` (dimension) of a Laurent polynomial supported in `[-B, B]`. -/
def evalOne (B : Nat) (f : Int → Int) : Int :=
  finSumInt (fun j : Fin (2 * B + 1) => f ((j.val : Int) - (B : Int)))

/-- Cartan–Iwahori / Frobenius–Schur type of an irreducible real representation
determined by its complexification:
- `realType`: `W_ℂ ≅ V` with `J² = +id` (`χ^ℝ = χ_V`)
- `quaternionicType`: `W_ℂ ≅ V ⊕ V` with `J² = -id` (`χ^ℝ = 2 χ_V`) -/
inductive SelfConjRealType where
  | realType
  | quaternionicType

/-- Real Weyl character of a self-conjugate irreducible representation `V_m`
of real or quaternionic type. -/
def selfConjRealChar (t : SelfConjRealType) (m : Nat) (k : Int) : Int :=
  match t with
  | .realType => weightMult m k
  | .quaternionicType => 2 * weightMult m k

/-- Real character of an irreducible real representation of Complex type
(`W_ℂ ≅ (V_a ⊠ V_b) ⊕ (V_b ⊠ V_a)` with `a ≠ b`, e.g. for `sl₂(ℂ)` as a real
Lie algebra or `su(2) × su(2)` with factor-swap conjugation):
`χ^ℝ(q₁, q₂) = χ_a(q₁) χ_b(q₂) + χ_b(q₁) χ_a(q₂)`. -/
def complexPairChar (a b : Nat) (k1 k2 : Int) : Int :=
  weightMult a k1 * weightMult b k2 + weightMult b k1 * weightMult a k2

/-- Two-variable Laurent multiplication by `(f₁ ⊗ f₂)` supported in `[-B, B]²`. -/
def laurentMul2D (B : Nat) (f1 f2 : Int → Int) (g : Int → Int → Int) (k1 k2 : Int) : Int :=
  finSumInt (fun j1 : Fin (2 * B + 1) =>
    finSumInt (fun j2 : Fin (2 * B + 1) =>
      let e1 : Int := (j1.val : Int) - (B : Int)
      let e2 : Int := (j2.val : Int) - (B : Int)
      f1 e1 * f2 e2 * g (k1 - e1) (k2 - e2)))

/-- Evaluation at `(q₁, q₂) = (1, 1)` (real dimension) of a two-variable Laurent
polynomial supported in `[-B, B]²`. -/
def evalOne2D (B : Nat) (g : Int → Int → Int) : Int :=
  finSumInt (fun j1 : Fin (2 * B + 1) =>
    finSumInt (fun j2 : Fin (2 * B + 1) =>
      g ((j1.val : Int) - (B : Int)) ((j2.val : Int) - (B : Int))))

/-- Main theorem for `mo-402619` (Weyl character formula for irreducible real
representations of real semisimple Lie algebras via their complexifications):

1. **Concrete `sl₂` and `su(2)` representations `V_m` (`m ∈ ℕ`)**:
   - The operators `sl2H m`, `sl2E m`, `sl2F m` on `Fin (m + 1) → RatC` satisfy
     the exact `sl₂` commutation relations `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`.
   - The compact real form generators `su2X1 m`, `su2X2 m`, `su2X3 m` satisfy
     the exact `su(2)` commutation relations `[X₁, X₂] = 2 X₃`, `[X₂, X₃] = 2 X₁`,
     `[X₃, X₁] = 2 X₂`.
2. **Real vs. Quaternionic structures on the two real forms of `sl₂(ℂ)`**:
   - **Split real form `sl₂(ℝ)`**: for every `m : Nat`, `splitConj m` commutes
     with `sl2H m, sl2E m, sl2F m` and satisfies `(splitConj m)² = +id`
     (every `V_m` is of Real type).
   - **Compact real form `su(2)`**: for every `m : Nat`, `su2Struct m` commutes
     with `su2X1 m, su2X2 m, su2X3 m` and satisfies:
     - `(su2Struct (2 * r))² = +id` (Real/Orthogonal type for even `m = 2r`),
     - `(su2Struct (2 * r + 1))² = -id` (Quaternionic/Symplectic type for odd
       `m = 2r + 1`), and consequently `su2Struct (2 * r + 1)` admits no nonzero
       fixed vector (`su2Struct (2 * r + 1) v = v → v = 0`).
3. **Exact Real Weyl Character Formulas across the Cartan–Iwahori trichotomy**:
   - The concrete weight multiplicity `weightMult m` of `sl2H m` satisfies Weyl
     symmetry `weightMult m (-k) = weightMult m k`, dimension formula
     `evalOne m (weightMult m) = m + 1`, and the exact Weyl character identity
     `laurentMul 1 weylDenom (weightMult m) k = weylNum m k`.
   - **Real type** (`sl₂(ℝ)` for all `m`, and `su(2)` for even `m`):
     `evalOne m (selfConjRealChar .realType m) = m + 1` and
     `laurentMul 1 weylDenom (selfConjRealChar .realType m) k = weylNum m k`.
   - **Quaternionic type** (`su(2)` for odd `m`):
     `evalOne m (selfConjRealChar .quaternionicType m) = 2 * (m + 1)` and
     `laurentMul 1 weylDenom (selfConjRealChar .quaternionicType m) k = 2 * weylNum m k`.
   - **Complex type** (conjugate pair `(V_a ⊠ V_b) ⊕ (V_b ⊠ V_a)` with `a ≠ b`):
     `complexPairChar a b` is swap-symmetric, strictly distinct from the single
     complex character `weightMult a k1 * weightMult b k2` whenever `a ≠ b`,
     has real dimension `evalOne2D (Nat.max a b) (complexPairChar a b) = 2 * ((a + 1) * (b + 1))`,
     and satisfies the exact two-variable real Weyl character formula
     `laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) k1 k2 =
      weylNum a k1 * weylNum b k2 + weylNum b k1 * weylNum a k2`. -/
theorem main :
    (∀ (m : Nat) (v : Fin (m + 1) → RatC),
      opBracket (sl2H m) (sl2E m) v = vecSmul (ratCOfInt 2) (sl2E m v) ∧
      opBracket (sl2H m) (sl2F m) v = vecSmul (ratCOfInt (-2)) (sl2F m v) ∧
      opBracket (sl2E m) (sl2F m) v = sl2H m v ∧
      opBracket (su2X1 m) (su2X2 m) v = vecSmul (ratCOfInt 2) (su2X3 m v) ∧
      opBracket (su2X2 m) (su2X3 m) v = vecSmul (ratCOfInt 2) (su2X1 m v) ∧
      opBracket (su2X3 m) (su2X1 m) v = vecSmul (ratCOfInt 2) (su2X2 m v)) ∧
    ((∀ (m : Nat) (v : Fin (m + 1) → RatC),
        splitConj m (sl2H m v) = sl2H m (splitConj m v) ∧
        splitConj m (sl2E m v) = sl2E m (splitConj m v) ∧
        splitConj m (sl2F m v) = sl2F m (splitConj m v) ∧
        splitConj m (splitConj m v) = v) ∧
      (∀ (m : Nat) (v : Fin (m + 1) → RatC),
        su2Struct m (su2X1 m v) = su2X1 m (su2Struct m v) ∧
        su2Struct m (su2X2 m v) = su2X2 m (su2Struct m v) ∧
        su2Struct m (su2X3 m v) = su2X3 m (su2Struct m v)) ∧
      (∀ (r : Nat) (v : Fin (2 * r + 1) → RatC),
        su2Struct (2 * r) (su2Struct (2 * r) v) = v) ∧
      (∀ (r : Nat) (v : Fin (2 * r + 1 + 1) → RatC),
        su2Struct (2 * r + 1) (su2Struct (2 * r + 1) v) = vecSmul (ratCOfInt (-1)) v ∧
        (su2Struct (2 * r + 1) v = v → ∀ k : Fin (2 * r + 1 + 1), v k = ratCOfInt 0))) ∧
    ((∀ (m : Nat),
        (∀ k : Int, weightMult m (-k) = weightMult m k) ∧
        evalOne m (weightMult m) = (m : Int) + 1 ∧
        (∀ k : Int, laurentMul 1 weylDenom (weightMult m) k = weylNum m k)) ∧
      (∀ (m : Nat),
        evalOne m (selfConjRealChar .realType m) = (m : Int) + 1 ∧
        (∀ k : Int, laurentMul 1 weylDenom (selfConjRealChar .realType m) k = weylNum m k) ∧
        evalOne m (selfConjRealChar .quaternionicType m) = 2 * ((m : Int) + 1) ∧
        (∀ k : Int, laurentMul 1 weylDenom (selfConjRealChar .quaternionicType m) k = 2 * weylNum m k)) ∧
      (∀ (a b : Nat),
        (∀ k1 k2 : Int, complexPairChar a b k1 k2 = complexPairChar a b k2 k1) ∧
        (a ≠ b → ∃ k1 k2 : Int,
          weightMult a k1 * weightMult b k2 ≠ weightMult b k1 * weightMult a k2) ∧
        evalOne2D (Nat.max a b) (complexPairChar a b) = 2 * (((a : Int) + 1) * ((b : Int) + 1)) ∧
        (∀ k1 k2 : Int,
          laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) k1 k2 =
          weylNum a k1 * weylNum b k2 + weylNum b k1 * weylNum a k2))) := by
  sorry

end OMA.S_mo_402619
