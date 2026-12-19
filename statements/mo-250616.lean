import Mathlib.Logic.Basic

/-!
# Galois Action on the Diamond Parameter of Mazur's Local Deformation Ring (mo-250616)

Let `p` and `q` be distinct primes, `I_p = Gal(Q̄_p / Q_p^{ur})` the inertia subgroup of
`G_{Q_p} = Gal(Q̄_p / Q_p)`, `rhoBar : G_{Q_p} → GL_2(F_q)` an irreducible residual representation,
and `ρ : I_p → GL_2(R)` Mazur's universal deformation of `rhoBar|_{I_p}` over `Z_q`.
For a lift `sigmaTilde ∈ G_{Q_p}` of the arithmetic Frobenius `σ ∈ Gal(Q_p^{ur} / Q_p)` and a
conjugating matrix `h ∈ GL_2(R)` lifting `rhoBar(sigmaTilde)`, universality produces a `Z_q`-algebra
endomorphism `sigmaSharp : R → R` satisfying
`GL_2(sigmaSharp)(ρ(g)) = h⁻¹ ρ(sigmaTilde g sigmaTilde⁻¹) h` for all `g ∈ I_p`.

Does the Diamond parameter `S ∈ R` (encoding the tame inertia character on a topological
generator `τ` of tame inertia) satisfy `sigmaSharp(S) = S^p`?

The answer is **yes** (for the arithmetic Frobenius convention `sigmaTilde τ sigmaTilde⁻¹ ≡ τ^p (mod P_p)`).
We formalize this from first principles in four parts:

1. **Main theorem (Diamond parameter & trace)**: From the tame inertia relation
   `conj_σ(τ) = τ^p · w` (with `det(ρ(w)) = 1`, as holds for wild inertia `w ∈ P_p`) and
   the universality identity `GL_2(sigmaSharp)(ρ(g)) = h⁻¹ ρ(conj_σ(g)) h`, we prove:
   - `sigmaSharp(det(ρ(τ))) = (det(ρ(τ)))^p`,
   - for any factorization `det(ρ(τ)) = ζ · S` where `ζ ∈ R^×` is a unit fixed by `sigmaSharp`
     with `ζ^p = ζ` (the Teichmüller lift of `det(rhoBar(τ))`), the Diamond parameter satisfies
     `sigmaSharp(S) = S^p`, and
   - when `w = 1`, `sigmaSharp(tr(ρ(τ))) = tr(ρ(τ)^p)`.
2. **Residual compatibility**: Extending `rhoBar` to `G_{Q_p}` automatically forces
   `(det(rhoBar(τ)))^p = det(rhoBar(τ))`.
3. **Geometric Frobenius convention**: Under the inverse relation `conj_σ(τ^p) = τ`,
   `(sigmaSharp(det(ρ(τ))))^p = det(ρ(τ))`.
4. **Concrete non-vacuous realization**: For every `p ≥ 2`, there is an explicit commutative
   ring `R`, inertia group `I`, representation `ρ : I → GL_2(R)`, and Frobenius endomorphism
   `sigmaSharp : R → R` satisfying universality with `sigmaSharp(S) = S^p` and `sigmaSharp(S) ≠ S`.
-/

namespace OMA.S_mo_250616

/-- A commutative ring defined from first principles. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring endomorphism `R → R`. -/
structure RingEndo (R : CommRingData) where
  toFun : R.carrier → R.carrier
  map_one : toFun R.one = R.one
  map_add : ∀ x y, toFun (R.add x y) = R.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (R.mul x y) = R.mul (toFun x) (toFun y)

/-- Natural-number powers in a commutative ring. -/
def rpow (R : CommRingData) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (rpow R x n) x

/-- Multiplicative invertibility in a commutative ring. -/
def IsUnit (R : CommRingData) (x : R.carrier) : Prop :=
  ∃ y : R.carrier, R.mul x y = R.one

/-- `2 × 2` matrices over a commutative ring `R`. -/
structure Mat2 (R : CommRingData) where
  a : R.carrier
  b : R.carrier
  c : R.carrier
  d : R.carrier

/-- Identity `2 × 2` matrix. -/
def Mat2.one (R : CommRingData) : Mat2 R :=
  ⟨R.one, R.zero, R.zero, R.one⟩

/-- Multiplication of `2 × 2` matrices. -/
def Mat2.mul (R : CommRingData) (X Y : Mat2 R) : Mat2 R :=
  ⟨R.add (R.mul X.a Y.a) (R.mul X.b Y.c),
   R.add (R.mul X.a Y.b) (R.mul X.b Y.d),
   R.add (R.mul X.c Y.a) (R.mul X.d Y.c),
   R.add (R.mul X.c Y.b) (R.mul X.d Y.d)⟩

/-- Determinant `a*d - b*c` of a `2 × 2` matrix. -/
def Mat2.det (R : CommRingData) (X : Mat2 R) : R.carrier :=
  R.add (R.mul X.a X.d) (R.neg (R.mul X.b X.c))

/-- Trace `a + d` of a `2 × 2` matrix. -/
def Mat2.tr (R : CommRingData) (X : Mat2 R) : R.carrier :=
  R.add X.a X.d

/-- Entrywise action of a ring endomorphism on `Mat2 R`. -/
def Mat2.map {R : CommRingData} (φ : RingEndo R) (X : Mat2 R) : Mat2 R :=
  ⟨φ.toFun X.a, φ.toFun X.b, φ.toFun X.c, φ.toFun X.d⟩

/-- The general linear group `GL_2(R)` of invertible `2 × 2` matrices over `R`. -/
structure GL2 (R : CommRingData) where
  mat : Mat2 R
  inv : Mat2 R
  mul_inv : Mat2.mul R mat inv = Mat2.one R
  inv_mul : Mat2.mul R inv mat = Mat2.one R

/-- Inverse in `GL_2(R)`. -/
def GL2.invElem {R : CommRingData} (X : GL2 R) : GL2 R :=
  ⟨X.inv, X.mat, X.inv_mul, X.mul_inv⟩

/-- Natural-number powers of a `2 × 2` matrix. -/
def Mat2.pow (R : CommRingData) (X : Mat2 R) : Nat → Mat2 R
  | 0 => Mat2.one R
  | n + 1 => Mat2.mul R (Mat2.pow R X n) X

/-- A group defined from first principles. -/
structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- Natural-number powers in a group. -/
def gpow (G : GroupData) (g : G.carrier) : Nat → G.carrier
  | 0 => G.one
  | n + 1 => G.mul (gpow G g n) g

/-- A `2`-dimensional representation `G → GL_2(R)`. -/
structure GL2Rep (G : GroupData) (R : CommRingData) where
  toFun : G.carrier → GL2 R
  map_one : (toFun G.one).mat = Mat2.one R
  map_mul : ∀ g1 g2, (toFun (G.mul g1 g2)).mat = Mat2.mul R (toFun g1).mat (toFun g2).mat

theorem main :
    (∀ (R : CommRingData) (I : GroupData) (p : Nat)
      (τ w : I.carrier) (conjSigma : I.carrier → I.carrier)
      (ρ : GL2Rep I R) (h : GL2 R) (sigmaSharp : RingEndo R),
      conjSigma τ = I.mul (gpow I τ p) w →
      Mat2.det R (ρ.toFun w).mat = R.one →
      (∀ g : I.carrier,
        Mat2.map sigmaSharp (ρ.toFun g).mat =
          Mat2.mul R (Mat2.mul R (GL2.invElem h).mat (ρ.toFun (conjSigma g)).mat) h.mat) →
      sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) = rpow R (Mat2.det R (ρ.toFun τ).mat) p ∧
      (∀ ζ S : R.carrier,
        Mat2.det R (ρ.toFun τ).mat = R.mul ζ S →
        IsUnit R ζ →
        sigmaSharp.toFun ζ = ζ →
        rpow R ζ p = ζ →
        sigmaSharp.toFun S = rpow R S p) ∧
      (w = I.one →
        sigmaSharp.toFun (Mat2.tr R (ρ.toFun τ).mat) = Mat2.tr R (Mat2.pow R (ρ.toFun τ).mat p))) ∧
    (∀ (k : CommRingData) (G : GroupData) (p : Nat)
      (sigmaTilde τ w : G.carrier) (rhoBar : GL2Rep G k),
      G.mul (G.mul sigmaTilde τ) (G.inv sigmaTilde) = G.mul (gpow G τ p) w →
      Mat2.det k (rhoBar.toFun w).mat = k.one →
      rpow k (Mat2.det k (rhoBar.toFun τ).mat) p = Mat2.det k (rhoBar.toFun τ).mat) ∧
    (∀ (R : CommRingData) (I : GroupData) (p : Nat)
      (τ : I.carrier) (conjSigma : I.carrier → I.carrier)
      (ρ : GL2Rep I R) (h : GL2 R) (sigmaSharp : RingEndo R),
      conjSigma (gpow I τ p) = τ →
      (∀ g : I.carrier,
        Mat2.map sigmaSharp (ρ.toFun g).mat =
          Mat2.mul R (Mat2.mul R (GL2.invElem h).mat (ρ.toFun (conjSigma g)).mat) h.mat) →
      rpow R (sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat)) p = Mat2.det R (ρ.toFun τ).mat) ∧
    (∀ p : Nat, 2 ≤ p →
      ∃ (R : CommRingData) (I : GroupData) (τ : I.carrier)
        (conjSigma : I.carrier → I.carrier) (ρ : GL2Rep I R) (sigmaSharp : RingEndo R),
        conjSigma τ = gpow I τ p ∧
        (∀ g : I.carrier, Mat2.map sigmaSharp (ρ.toFun g).mat = (ρ.toFun (conjSigma g)).mat) ∧
        sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) = rpow R (Mat2.det R (ρ.toFun τ).mat) p ∧
        sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) ≠ Mat2.det R (ρ.toFun τ).mat) := by
  sorry

end OMA.S_mo_250616
