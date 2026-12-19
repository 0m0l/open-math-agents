import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_86248

/-- A field `k` has characteristic zero if every nonzero natural number maps to a nonzero element. -/
def CharZeroK (k : Type*) [Field k] : Prop :=
  ∀ n : ℕ, n ≠ 0 → (n : k) ≠ 0

/-- A cochain complex of `k`-vector spaces (with `k`-linear differentials). -/
structure CochainComplex (k : Type*) [Field k] where
  obj : ℕ → Type
  zero : ∀ i, obj i
  smul : ∀ i, k → obj i → obj i
  smul_zero : ∀ i (c : k), smul i c (zero i) = zero i
  smul_mul : ∀ i (a b : k) (x : obj i), smul i a (smul i b x) = smul i (a * b) x
  one_smul : ∀ i (x : obj i), smul i 1 x = x
  d : ∀ i, obj i → obj (i + 1)
  d_smul : ∀ i (c : k) (x : obj i), d i (smul i c x) = smul (i + 1) c (d i x)

/-- A morphism of cochain complexes over `k`. -/
structure CochainMap {k : Type*} [Field k] (C D : CochainComplex k) where
  map : ∀ i, C.obj i → D.obj i
  map_zero : ∀ i, map i (C.zero i) = D.zero i
  comm_d : ∀ i x, D.d i (map i x) = map (i + 1) (C.d i x)

/-- A cochain `x` in degree `i` is closed (a cocycle) if `d x = 0`. -/
def IsClosed {k : Type*} [Field k] (C : CochainComplex k) (i : ℕ) (x : C.obj i) : Prop :=
  C.d i x = C.zero (i + 1)

/-- A cochain `x` in degree `i` is exact (a coboundary). -/
def IsExact {k : Type*} [Field k] (C : CochainComplex k) : (i : ℕ) → C.obj i → Prop
  | 0, x => x = C.zero 0
  | i + 1, x => ∃ y : C.obj i, C.d i y = x

/-- A cochain map induces an injective map on degree-`i` cohomology `H^i(C) → H^i(D)`. -/
def InjectiveOnCohomology {k : Type*} [Field k] {C D : CochainComplex k}
    (f : CochainMap C D) (i : ℕ) : Prop :=
  ∀ x : C.obj i, IsClosed C i x → IsExact D i (f.map i x) → IsExact C i x

/-! ### Concrete Smooth Affine Variety 1: `𝔾_m = Spec k[t, t⁻¹]` and Finite Étale Coverings `t ↦ t^d` -/

/-- Laurent polynomials `k[t, t⁻¹]`, coordinate ring of the multiplicative group `𝔾_m`. -/
structure LaurentPoly (k : Type*) [Field k] where
  coeff : ℤ → k
  bound : ℕ
  zero_of_ge : ∀ n : ℤ, (bound : ℤ) ≤ n ∨ n ≤ -(bound : ℤ) → coeff n = 0

/-- Equality of Laurent polynomials as elements of `k[t, t⁻¹]`. -/
def LaurentEq {k : Type*} [Field k] (f g : LaurentPoly k) : Prop :=
  ∀ n : ℤ, f.coeff n = g.coeff n

/-- Exterior derivative `d : Ω⁰(𝔾_m) → Ω¹(𝔾_m)` sending `∑ a_n t^n` to `∑ (n + 1) a_{n+1} t^n dt`. -/
def gmD0 (k : Type*) [Field k] (f : LaurentPoly k) : LaurentPoly k where
  coeff n := ((n + 1 : ℤ) : k) * f.coeff (n + 1)
  bound := f.bound + 1
  zero_of_ge n hn := by
    have h1 : (f.bound : ℤ) ≤ n + 1 ∨ n + 1 ≤ -(f.bound : ℤ) := by omega
    rw [f.zero_of_ge (n + 1) h1, mul_zero]

/-- Pullback on `Ω⁰(𝔾_m)` along the finite étale degree-`d` covering `φ_d : t ↦ t^d`. -/
def gmPow0 (k : Type*) [Field k] (d : ℕ) (f : LaurentPoly k) : LaurentPoly k where
  coeff m := if (d : ℤ) ∣ m then f.coeff (m / (d : ℤ)) else 0
  bound := d * f.bound + 1
  zero_of_ge m hm := by
    split
    · next hdvd =>
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : m / (d : ℤ) = q := by
        cases d with
        | zero => omega
        | succ d => rw [hq, Int.mul_ediv_cancel_left q (by omega)]
      rw [hdiv]
      apply f.zero_of_ge
      rcases hm with h1 | h2
      · left
        have hmul : (d : ℤ) * (f.bound : ℤ) < (d : ℤ) * q := by omega
        rcases Decidable.em ((f.bound : ℤ) ≤ q) with hok | hlt
        · exact hok
        · have hle : q ≤ (f.bound : ℤ) := by omega
          have : (d : ℤ) * q ≤ (d : ℤ) * (f.bound : ℤ) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
      · right
        have hmul : (d : ℤ) * q < (d : ℤ) * -(f.bound : ℤ) := by
          have : -(d * f.bound : ℤ) = (d : ℤ) * -(f.bound : ℤ) := by
            rw [Int.mul_neg]
          omega
        rcases Decidable.em (q ≤ -(f.bound : ℤ)) with hok | hlt
        · exact hok
        · have hle : -(f.bound : ℤ) ≤ q := by omega
          have : (d : ℤ) * -(f.bound : ℤ) ≤ (d : ℤ) * q := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
    · rfl

/-- Pullback on `Ω¹(𝔾_m)` along `φ_d : u ↦ t^d` (since `du = d t^{d-1} dt`). -/
def gmPow1 (k : Type*) [Field k] (d : ℕ) (g : LaurentPoly k) : LaurentPoly k where
  coeff m := if (d : ℤ) ∣ (m + 1) then (d : k) * g.coeff ((m + 1) / (d : ℤ) - 1) else 0
  bound := d * (g.bound + 1) + 2
  zero_of_ge m hm := by
    split
    · next hdvd =>
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : (m + 1) / (d : ℤ) = q := by
        cases d with
        | zero => omega
        | succ d => rw [hq, Int.mul_ediv_cancel_left q (by omega)]
      rw [hdiv]
      have hzero : g.coeff (q - 1) = 0 := by
        apply g.zero_of_ge
        rcases hm with h1 | h2
        · left
          have hmul : (d : ℤ) * ((g.bound : ℤ) + 1) < (d : ℤ) * q := by
            have : ((d * (g.bound + 1) : ℕ) : ℤ) = (d : ℤ) * ((g.bound : ℤ) + 1) := by
              rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
            omega
          rcases Decidable.em ((g.bound : ℤ) ≤ q - 1) with hok | hlt
          · exact hok
          · have hle : q ≤ (g.bound : ℤ) + 1 := by omega
            have : (d : ℤ) * q ≤ (d : ℤ) * ((g.bound : ℤ) + 1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
            omega
        · right
          have hmul : (d : ℤ) * q < (d : ℤ) * (-(g.bound : ℤ) + 1) := by
            have : ((d * (g.bound + 1) : ℕ) : ℤ) = (d : ℤ) * ((g.bound : ℤ) + 1) := by
              rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
            have hneg : (d : ℤ) * (-(g.bound : ℤ) + 1) = -((d : ℤ) * (g.bound : ℤ)) + (d : ℤ) := by
              rw [Int.mul_add, Int.mul_neg, Int.mul_one]
            have hneg2 : (d : ℤ) * ((g.bound : ℤ) + 1) = (d : ℤ) * (g.bound : ℤ) + (d : ℤ) := by
              rw [Int.mul_add, Int.mul_one]
            omega
          rcases Decidable.em (q - 1 ≤ -(g.bound : ℤ)) with hok | hlt
          · exact hok
          · have hle : -(g.bound : ℤ) + 1 ≤ q := by omega
            have : (d : ℤ) * (-(g.bound : ℤ) + 1) ≤ (d : ℤ) * q := Int.mul_le_mul_of_nonneg_left hle (by omega)
            omega
      rw [hzero, mul_zero]
    · rfl

/-- The canonical logarithmic 1-form `dt / t` in `Ω¹(𝔾_m)`. -/
def gmLogForm (k : Type*) [Field k] : LaurentPoly k where
  coeff n := if n = -1 then 1 else 0
  bound := 2
  zero_of_ge n hn := by
    have : n ≠ -1 := by omega
    simp [this]

/-! ### Concrete Smooth Affine Variety 2: `S²_aff = Spec k[x,y,z]/(x²+y²+z²-1)` and Stereographic Open Immersion -/

/-- Finite sum `∑_{i=0}^{n-1} f i` in a field `k`. -/
def fieldSum {k : Type*} [Field k] : ℕ → (ℕ → k) → k
  | 0, _ => 0
  | n + 1, f => fieldSum n f + f n

/-- Bivariate polynomials `k[x, y]`. -/
structure Poly2 (k : Type*) [Field k] where
  coeff : ℕ → ℕ → k
  bound : ℕ
  zero_of_ge : ∀ i j : ℕ, bound ≤ i ∨ bound ≤ j → coeff i j = 0

/-- Equality of bivariate polynomials as elements of `k[x, y]`. -/
def Poly2Eq {k : Type*} [Field k] (p q : Poly2 k) : Prop :=
  ∀ i j : ℕ, p.coeff i j = q.coeff i j

/-- Zero bivariate polynomial. -/
def poly2Zero (k : Type*) [Field k] : Poly2 k where
  coeff _ _ := 0
  bound := 0
  zero_of_ge _ _ _ := rfl

/-- Constant bivariate polynomial. -/
def poly2Const {k : Type*} [Field k] (c : k) : Poly2 k where
  coeff i j := if i = 0 ∧ j = 0 then c else 0
  bound := 1
  zero_of_ge i j hij := by
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [this]

/-- Monomial `x^a y^b` in `k[x, y]`. -/
def poly2Monom (k : Type*) [Field k] (a b : ℕ) : Poly2 k where
  coeff i j := if i = a ∧ j = b then 1 else 0
  bound := max a b + 1
  zero_of_ge i j hij := by
    have : ¬ (i = a ∧ j = b) := by omega
    simp [this]

/-- Addition of bivariate polynomials. -/
def poly2Add {k : Type*} [Field k] (p q : Poly2 k) : Poly2 k where
  coeff i j := p.coeff i j + q.coeff i j
  bound := max p.bound q.bound
  zero_of_ge i j hij := by
    have hp : p.bound ≤ i ∨ p.bound ≤ j := by omega
    have hq : q.bound ≤ i ∨ q.bound ≤ j := by omega
    rw [p.zero_of_ge i j hp, q.zero_of_ge i j hq, add_zero]

/-- Negation of bivariate polynomials. -/
def poly2Neg {k : Type*} [Field k] (p : Poly2 k) : Poly2 k where
  coeff i j := -p.coeff i j
  bound := p.bound
  zero_of_ge i j hij := by rw [p.zero_of_ge i j hij, neg_zero]

/-- Subtraction of bivariate polynomials. -/
def poly2Sub {k : Type*} [Field k] (p q : Poly2 k) : Poly2 k :=
  poly2Add p (poly2Neg q)

/-- Scalar multiplication of bivariate polynomials. -/
def poly2Smul {k : Type*} [Field k] (c : k) (p : Poly2 k) : Poly2 k where
  coeff i j := c * p.coeff i j
  bound := p.bound
  zero_of_ge i j hij := by rw [p.zero_of_ge i j hij, mul_zero]

/-- Multiplication of bivariate polynomials. -/
def poly2Mul {k : Type*} [Field k] (p q : Poly2 k) : Poly2 k where
  coeff i j :=
    fieldSum (i + 1) fun a =>
      fieldSum (j + 1) fun b => p.coeff a b * q.coeff (i - a) (j - b)
  bound := p.bound + q.bound
  zero_of_ge i j hij := by
    have hsum0 : ∀ (n : ℕ) (f : ℕ → k), (∀ t < n, f t = 0) → fieldSum n f = 0 := by
      intro n f hf
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold fieldSum
        rw [ih fun t ht => hf t (Nat.lt_succ_of_lt ht), hf n (Nat.lt_succ_self n), add_zero]
    apply hsum0
    intro a ha
    apply hsum0
    intro b hb
    rcases hij with hi | hj
    · rcases Nat.lt_or_ge a p.bound with hap | hap
      · rw [q.zero_of_ge (i - a) (j - b) (Or.inl (by omega)), mul_zero]
      · rw [p.zero_of_ge a b (Or.inl hap), zero_mul]
    · rcases Nat.lt_or_ge b p.bound with hbp | hbp
      · rw [q.zero_of_ge (i - a) (j - b) (Or.inr (by omega)), mul_zero]
      · rw [p.zero_of_ge a b (Or.inr hbp), zero_mul]

/-- Natural-number power of a bivariate polynomial. -/
def poly2Pow {k : Type*} [Field k] (p : Poly2 k) : ℕ → Poly2 k
  | 0 => poly2Const 1
  | n + 1 => poly2Mul (poly2Pow p n) p

/-- Partial derivative `∂/∂x` on `k[x, y]`. -/
def poly2Dx {k : Type*} [Field k] (p : Poly2 k) : Poly2 k where
  coeff i j := ((i + 1 : ℕ) : k) * p.coeff (i + 1) j
  bound := p.bound
  zero_of_ge i j hij := by
    have : p.bound ≤ i + 1 ∨ p.bound ≤ j := by omega
    rw [p.zero_of_ge (i + 1) j this, mul_zero]

/-- Partial derivative `∂/∂y` on `k[x, y]`. -/
def poly2Dy {k : Type*} [Field k] (p : Poly2 k) : Poly2 k where
  coeff i j := ((j + 1 : ℕ) : k) * p.coeff i (j + 1)
  bound := p.bound
  zero_of_ge i j hij := by
    have : p.bound ≤ i ∨ p.bound ≤ j + 1 := by omega
    rw [p.zero_of_ge i (j + 1) this, mul_zero]

/-- The coordinate ring `A = k[x, y, z] / (x² + y² + z² - 1)` in normal form `even(x, y) + z · odd(x, y)`. -/
structure SphereRing (k : Type*) [Field k] where
  even : Poly2 k
  odd : Poly2 k

/-- Equality in `k[x, y, z] / (x² + y² + z² - 1)`. -/
def SphereEq {k : Type*} [Field k] (a b : SphereRing k) : Prop :=
  Poly2Eq a.even b.even ∧ Poly2Eq a.odd b.odd

/-- The polynomial `1 - x² - y²` representing `z²` on the affine 2-sphere. -/
def sphereZ2 (k : Type*) [Field k] : Poly2 k :=
  poly2Sub (poly2Sub (poly2Const 1) (poly2Monom k 2 0)) (poly2Monom k 0 2)

/-- Addition in `k[x, y, z] / (x² + y² + z² - 1)`. -/
def sphereAdd {k : Type*} [Field k] (a b : SphereRing k) : SphereRing k :=
  ⟨poly2Add a.even b.even, poly2Add a.odd b.odd⟩

/-- Subtraction in `k[x, y, z] / (x² + y² + z² - 1)`. -/
def sphereSub {k : Type*} [Field k] (a b : SphereRing k) : SphereRing k :=
  ⟨poly2Sub a.even b.even, poly2Sub a.odd b.odd⟩

/-- Multiplication in `k[x, y, z] / (x² + y² + z² - 1)` using `z² = 1 - x² - y²`. -/
def sphereMul {k : Type*} [Field k] (a b : SphereRing k) : SphereRing k :=
  ⟨poly2Add (poly2Mul a.even b.even) (poly2Mul (sphereZ2 k) (poly2Mul a.odd b.odd)),
   poly2Add (poly2Mul a.even b.odd) (poly2Mul a.odd b.even)⟩

/-- Coordinate functions `1, x, y, z` on the affine 2-sphere. -/
def sphereOne (k : Type*) [Field k] : SphereRing k := ⟨poly2Const 1, poly2Zero k⟩
def sphereX (k : Type*) [Field k] : SphereRing k := ⟨poly2Monom k 1 0, poly2Zero k⟩
def sphereY (k : Type*) [Field k] : SphereRing k := ⟨poly2Monom k 0 1, poly2Zero k⟩
def sphereZ (k : Type*) [Field k] : SphereRing k := ⟨poly2Zero k, poly2Const 1⟩

/-- Normal-form partial derivatives `∂_x, ∂_y, ∂_z` on `SphereRing k`. -/
def sphereDx {k : Type*} [Field k] (a : SphereRing k) : SphereRing k := ⟨poly2Dx a.even, poly2Dx a.odd⟩
def sphereDy {k : Type*} [Field k] (a : SphereRing k) : SphereRing k := ⟨poly2Dy a.even, poly2Dy a.odd⟩
def sphereDz {k : Type*} [Field k] (a : SphereRing k) : SphereRing k := ⟨a.odd, poly2Zero k⟩

/-- Exterior derivative `d⁰ : Ω⁰(S²_aff) → Ω¹(S²_aff)` (represented as triples `(f, g, h)` for `f dx + g dy + h dz`). -/
def sphereD0 {k : Type*} [Field k] (a : SphereRing k) :
    SphereRing k × SphereRing k × SphereRing k :=
  (sphereDx a, sphereDy a, sphereDz a)

/-- Exterior derivative `d¹ : Ω¹(S²_aff) → Ω²(S²_aff) ≅ A · ω`, where `ω = x dy∧dz + y dz∧dx + z dx∧dy`. -/
def sphereD1 {k : Type*} [Field k] (α : SphereRing k × SphereRing k × SphereRing k) :
    SphereRing k :=
  sphereAdd
    (sphereAdd
      (sphereMul (sphereX k) (sphereSub (sphereDy α.2.2) (sphereDz α.2.1)))
      (sphereMul (sphereY k) (sphereSub (sphereDz α.1) (sphereDx α.2.2))))
    (sphereMul (sphereZ k) (sphereSub (sphereDx α.2.1) (sphereDy α.1)))

/-- The denominator polynomial `R(u, v) = u² + v² + 1` defining `X = D(u² + v² + 1) ⊂ 𝔸²`. -/
def polyR (k : Type*) [Field k] : Poly2 k :=
  poly2Add (poly2Add (poly2Monom k 2 0) (poly2Monom k 0 2)) (poly2Const 1)

/-- Elements of `𝒪(X) = k[u, v][(u² + v² + 1)⁻¹]`, represented as `num / R^pow`. -/
structure FracR (k : Type*) [Field k] where
  num : Poly2 k
  pow : ℕ

/-- Localization equality in `k[u, v][(u² + v² + 1)⁻¹]`. -/
def FracREq {k : Type*} [Field k] (a b : FracR k) : Prop :=
  Poly2Eq (poly2Mul a.num (poly2Pow (polyR k) b.pow))
          (poly2Mul b.num (poly2Pow (polyR k) a.pow))

/-- Addition in `𝒪(X)`. -/
def fracRAdd {k : Type*} [Field k] (a b : FracR k) : FracR k :=
  ⟨poly2Add (poly2Mul a.num (poly2Pow (polyR k) b.pow))
            (poly2Mul b.num (poly2Pow (polyR k) a.pow)),
   a.pow + b.pow⟩

/-- Subtraction in `𝒪(X)`. -/
def fracRSub {k : Type*} [Field k] (a b : FracR k) : FracR k :=
  ⟨poly2Sub (poly2Mul a.num (poly2Pow (polyR k) b.pow))
            (poly2Mul b.num (poly2Pow (polyR k) a.pow)),
   a.pow + b.pow⟩

/-- Multiplication in `𝒪(X)`. -/
def fracRMul {k : Type*} [Field k] (a b : FracR k) : FracR k :=
  ⟨poly2Mul a.num b.num, a.pow + b.pow⟩

/-- Partial derivative `∂/∂u` on `𝒪(X)`. -/
def fracRDu {k : Type*} [Field k] (a : FracR k) : FracR k :=
  ⟨poly2Sub (poly2Mul (poly2Dx a.num) (polyR k))
            (poly2Smul (a.pow : k) (poly2Mul a.num (poly2Dx (polyR k)))),
   a.pow + 1⟩

/-- Partial derivative `∂/∂v` on `𝒪(X)`. -/
def fracRDv {k : Type*} [Field k] (a : FracR k) : FracR k :=
  ⟨poly2Sub (poly2Mul (poly2Dy a.num) (polyR k))
            (poly2Smul (a.pow : k) (poly2Mul a.num (poly2Dy (polyR k)))),
   a.pow + 1⟩

/-- Exterior derivative `d¹ : Ω¹(X) → Ω²(X)` sending `A du + B dv` to `(∂B/∂u - ∂A/∂v) du ∧ dv`. -/
def punctD1 {k : Type*} [Field k] (η : FracR k × FracR k) : FracR k :=
  fracRSub (fracRDu η.2) (fracRDv η.1)

/-- Finite sum of `Poly2 k` terms. -/
def poly2Sum {k : Type*} [Field k] : ℕ → (ℕ → Poly2 k) → Poly2 k
  | 0, _ => poly2Zero k
  | n + 1, f => poly2Add (poly2Sum n f) (f n)

/-- Pullback of a bivariate polynomial `p(x, y)` along stereographic projection `(x, y) = (2u/R, 2v/R)`. -/
def stereoPoly2 {k : Type*} [Field k] (p : Poly2 k) : FracR k :=
  ⟨poly2Sum p.bound fun i =>
     poly2Sum p.bound fun j =>
       poly2Smul (p.coeff i j)
         (poly2Mul (poly2Pow (poly2Smul (2 : k) (poly2Monom k 1 0)) i)
           (poly2Mul (poly2Pow (poly2Smul (2 : k) (poly2Monom k 0 1)) j)
             (poly2Pow (polyR k) (2 * p.bound - i - j)))),
   2 * p.bound⟩

/-- Stereographic projection coordinate `φ_z = (1 - u² - v²) / R`. -/
def stereoZ (k : Type*) [Field k] : FracR k :=
  ⟨poly2Sub (poly2Sub (poly2Const 1) (poly2Monom k 2 0)) (poly2Monom k 0 2), 1⟩

/-- Pullback `φ# : 𝒪(S²_aff) → 𝒪(X)` along stereographic projection `X = D(u² + v² + 1) ↪ S²_aff`. -/
def stereo0 {k : Type*} [Field k] (a : SphereRing k) : FracR k :=
  fracRAdd (stereoPoly2 a.even) (fracRMul (stereoZ k) (stereoPoly2 a.odd))

/-- Pullback `φ* : Ω²(S²_aff) → Ω²(X)` sending `f · ω` to `φ#(f) · (4 / R²) du ∧ dv`. -/
def stereo2 {k : Type*} [Field k] (f : SphereRing k) : FracR k :=
  fracRMul (stereo0 f) ⟨poly2Const (4 : k), 2⟩

/-- Main theorem answering MO-86248 on injectivity of the induced map
`φ* : H^i_dR(Y/k) → H^i_dR(X/k)` on algebraic de Rham cohomology in characteristic zero:
1. **Degree 0 (Dominance)**: For any cochain map `f` injective in degree `0` (dominant morphism),
   `f` is injective on `H⁰_dR`.
2. **Trace / Finite Étale Criterion**:
   (a) Any cochain map admitting a positive-degree cochain trace `tr ∘ f = d · id` (`d ≥ 1`) is
       injective on `H^i_dR` for every `i ≥ 0` in characteristic zero.
   (b) Concretely, for every `d ≥ 1`, the finite étale degree-`d` covering `φ_d : 𝔾_m → 𝔾_m`
       (`t ↦ t^d`) commutes with `d⁰`, is injective on both `H⁰_dR(𝔾_m)` and `H¹_dR(𝔾_m)`, and
       `[dt/t]` is a non-exact class in `H¹_dR(𝔾_m)`.
3. **Retract / Section Criterion**: Any cochain map admitting a cochain retraction `r ∘ f = id`
   is injective on `H^i_dR` for every `i ≥ 0`.
4. **Sharp Counterexample in Degree `i = 2` (Dominance / Open Immersion Is Not Sufficient)**:
   For the stereographic open immersion `φ : D(u² + v² + 1) ↪ Spec k[x, y, z]/(x² + y² + z² - 1)`:
   (a) `d¹ ∘ d⁰ = 0` on `S²_aff`, and `d¹` vanishes on the Kähler relation `a · (x dx + y dy + z dz)`;
   (b) `φ` is dominant (`stereo0` is injective modulo `SphereEq` and `FracREq`);
   (c) The area 2-form `ω = 1 · ω ∈ Ω²(S²_aff)` is not exact (`∀ α, ¬ SphereEq (sphereD1 α) (sphereOne k)`),
       yet its pullback `φ*(ω) = (4 / R²) du ∧ dv` is exact on `X = D(u² + v² + 1)`. -/
theorem main :
    ∀ (k : Type) [Field k], CharZeroK k →
      (∀ (C D : CochainComplex k) (f : CochainMap C D),
        (∀ x y : C.obj 0, f.map 0 x = f.map 0 y → x = y) →
        InjectiveOnCohomology f 0) ∧
      ((∀ (C D : CochainComplex k) (f : CochainMap C D) (tr : CochainMap D C) (d : ℕ),
          0 < d →
          (∀ i x, tr.map i (f.map i x) = C.smul i (d : k) x) →
          ∀ i, InjectiveOnCohomology f i) ∧
       (∀ d : ℕ, 0 < d →
          (∀ f : LaurentPoly k, LaurentEq (gmD0 k (gmPow0 k d f)) (gmPow1 k d (gmD0 k f))) ∧
          (∀ f : LaurentPoly k,
            LaurentEq (gmD0 k f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
            LaurentEq (gmPow0 k d f) ⟨fun _ => 0, 0, fun _ _ => rfl⟩ →
            LaurentEq f ⟨fun _ => 0, 0, fun _ _ => rfl⟩) ∧
          (∀ ω : LaurentPoly k,
            (∃ g : LaurentPoly k, LaurentEq (gmD0 k g) (gmPow1 k d ω)) →
            ∃ f : LaurentPoly k, LaurentEq (gmD0 k f) ω) ∧
          (∀ f : LaurentPoly k, ¬ LaurentEq (gmD0 k f) (gmLogForm k)))) ∧
      (∀ (C D : CochainComplex k) (f : CochainMap C D) (r : CochainMap D C),
        (∀ i x, r.map i (f.map i x) = x) →
        ∀ i, InjectiveOnCohomology f i) ∧
      ((∀ a : SphereRing k, SphereEq (sphereD1 (sphereD0 a)) ⟨poly2Zero k, poly2Zero k⟩) ∧
       (∀ a : SphereRing k,
          SphereEq (sphereD1 (sphereMul a (sphereX k), sphereMul a (sphereY k), sphereMul a (sphereZ k)))
            ⟨poly2Zero k, poly2Zero k⟩) ∧
       (∀ a b : SphereRing k, FracREq (stereo0 a) (stereo0 b) → SphereEq a b) ∧
       (∀ α : SphereRing k × SphereRing k × SphereRing k, ¬ SphereEq (sphereD1 α) (sphereOne k)) ∧
       (∃ η : FracR k × FracR k, FracREq (punctD1 η) (stereo2 (sphereOne k)))) := by
  sorry

end OMA.S_mo_86248
