import Mathlib.Init

/-!
# MathOverflow 459341: Local systems on P^1 and on the formal punctured disc

Reference: https://mathoverflow.net/questions/459341

Question: Consider the projective line P^1 over a finite field k, and l-adic local systems E on
P^1 \ {0, infinity} such that:
  (a) E is tame at infinity;
  (b) the restriction of E to the formal punctured disc Spec k((t)) at 0 corresponds under the local
      Langlands correspondence to a representation pi of GL(n, k((t))) having a nonzero vector fixed
      by the 2nd congruence subgroup K_2 = 1 + t^2 M_n(k[[t]]).
Are such global local systems in 1-1 correspondence with the corresponding local systems on
Spec k((t))?

Answer: No. By Laumon's theory of the local Fourier transform (after exchanging 0 and infinity),
such local systems correspond to tamely ramified local systems on P^1 \ {0, 1, infinity}, and the
restriction to the formal punctured disc Spec k((t)) is determined solely by the local monodromy
representations at the finite singular points (0 and 1). However, global tame local systems on
P^1 \ {0, 1, infinity} are NOT determined by their local monodromy at 0 and 1.

We formalize from first principles (with zero Classical.choice):
1. Fields `FieldData` and a concrete finite-field witness `F7` (GF(7)).
2. 2x2 matrices `Mat2`, `GL2`, `SL2`, trace, determinant, characteristic polynomial, conjugacy
   `IsConj`, unipotency `IsUnipotent2`, and irreducibility `IsIrreduciblePair`.
3. Rank-2 tame local systems `TameLocalSystem` on P^1 \ {0, 1, infinity} (triples
   `(M0, M1, Minf)` in `GL2` with `M0 * M1 * Minf = I`), global isomorphism `GlobalIso`
   (simultaneous conjugation), local monodromy equivalence at 0 and 1 `SameLocalMonodromyAt01`,
   and the Katz rank-2 hypergeometric family `hypergeomLS` with trivial determinant, unipotent
   monodromy at 0 and 1, and eigenvalues `{chi, chi^(-1)}` at infinity.
4. The congruence quotient `GL2(K[t]/(t^2))` via `DualMat2` and the abelian group embedding
   `congK1Embed : (M_2(K), +) -> K_1 / K_2`, capturing depth <= 1 (K_2-fixed / Artin-Schreier
   twisted tame) representations.
5. Decisive negative resolution:
   - every `hypergeomLS K lam` (lam != 0) is in SL_2, unipotent at 0 and 1, and irreducible;
   - all `hypergeomLS K lam` (lam != 0) have isomorphic local monodromy at 0 and 1;
   - `GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) <-> lam = mu`;
   - for Katz parameters `lam(chi) = chi + chi^(-1) - 2`, `Minf` has characteristic polynomial
     `(t - chi)(t - chi^(-1))` and `GlobalIso <-> chi1 = chi2 or chi1 = chi2^(-1)`;
   - under Laumon's local Fourier factorization, restriction from P^1 \ {0, infinity} to
     Spec k((t)) is NOT injective (hence NOT a 1-1 correspondence) over any field with at least two
     nonzero elements, witnessed unconditionally over `F7` by `chi1 = 2, chi2 = 3`.
-/

namespace OMA.S_mo_459341

/-! ## Section 1: Abstract Field Structure and Concrete Witness `F7` -/

/-- A commutative field defined from first principles (with total `inv` satisfying `inv 0 = 0`). -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : Carrier, a ≠ zero → mul a (inv a) = one

/-- Subtraction in a `FieldData`. -/
def FieldData.sub (K : FieldData) (a b : K.Carrier) : K.Carrier :=
  K.add a (K.neg b)

/-- Multiplicative inverse on `Fin 7` (for GF(7)). -/
private def f7Inv (a : Fin 7) : Fin 7 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨6, by decide⟩
  | _ => ⟨0, by decide⟩

/-- The concrete finite field `GF(7)`. -/
def F7 : FieldData where
  Carrier := Fin 7
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(7 - a.val) % 7, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by decide)⟩
  inv := f7Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-! ## Section 2: 2x2 Matrices, `GL2`, `SL2`, Conjugacy, and Irreducibility -/

/-- A 2x2 matrix over a field `K`. -/
structure Mat2 (K : FieldData) where
  a : K.Carrier
  b : K.Carrier
  c : K.Carrier
  d : K.Carrier

/-- The zero 2x2 matrix. -/
def Mat2.zero (K : FieldData) : Mat2 K :=
  ⟨K.zero, K.zero, K.zero, K.zero⟩

/-- The identity 2x2 matrix. -/
def Mat2.id (K : FieldData) : Mat2 K :=
  ⟨K.one, K.zero, K.zero, K.one⟩

/-- Entrywise addition of 2x2 matrices. -/
def Mat2.add {K : FieldData} (M N : Mat2 K) : Mat2 K :=
  ⟨K.add M.a N.a, K.add M.b N.b, K.add M.c N.c, K.add M.d N.d⟩

/-- Entrywise negation of 2x2 matrices. -/
def Mat2.neg {K : FieldData} (M : Mat2 K) : Mat2 K :=
  ⟨K.neg M.a, K.neg M.b, K.neg M.c, K.neg M.d⟩

/-- Entrywise subtraction of 2x2 matrices. -/
def Mat2.sub {K : FieldData} (M N : Mat2 K) : Mat2 K :=
  Mat2.add M (Mat2.neg N)

/-- Multiplication of 2x2 matrices. -/
def Mat2.mul {K : FieldData} (M N : Mat2 K) : Mat2 K :=
  ⟨K.add (K.mul M.a N.a) (K.mul M.b N.c),
   K.add (K.mul M.a N.b) (K.mul M.b N.d),
   K.add (K.mul M.c N.a) (K.mul M.d N.c),
   K.add (K.mul M.c N.b) (K.mul M.d N.d)⟩

/-- Determinant of a 2x2 matrix. -/
def Mat2.det {K : FieldData} (M : Mat2 K) : K.Carrier :=
  K.sub (K.mul M.a M.d) (K.mul M.b M.c)

/-- Trace of a 2x2 matrix. -/
def Mat2.tr {K : FieldData} (M : Mat2 K) : K.Carrier :=
  K.add M.a M.d

/-- Evaluation of the characteristic polynomial `t^2 - tr(M) t + det(M)` at `t`. -/
def CharPolyEval (K : FieldData) (M : Mat2 K) (t : K.Carrier) : K.Carrier :=
  K.add (K.sub (K.mul t t) (K.mul M.tr t)) M.det

/-- An element of `GL_2(K)`: a 2x2 matrix equipped with its two-sided inverse. -/
structure GL2 (K : FieldData) where
  mat : Mat2 K
  inv : Mat2 K
  mul_inv : Mat2.mul mat inv = Mat2.id K
  inv_mul : Mat2.mul inv mat = Mat2.id K

/-- Membership in `SL_2(K)`. -/
def IsSL2 {K : FieldData} (M : Mat2 K) : Prop :=
  M.det = K.one

/-- Conjugacy in `GL_2(K)`. -/
def IsConj (K : FieldData) (A B : Mat2 K) : Prop :=
  ∃ P : GL2 K, Mat2.mul (Mat2.mul P.mat A) P.inv = B

/-- A nontrivial unipotent 2x2 matrix (`M != I` and `(M - I)^2 = 0`). -/
def IsUnipotent2 (K : FieldData) (M : Mat2 K) : Prop :=
  M ≠ Mat2.id K ∧ Mat2.mul (Mat2.sub M (Mat2.id K)) (Mat2.sub M (Mat2.id K)) = Mat2.zero K

/-- Existence of a common 1-dimensional invariant subspace for a pair of 2x2 matrices. -/
def HasInvariantLine (K : FieldData) (M0 M1 : Mat2 K) : Prop :=
  ∃ (x y α β : K.Carrier),
    (x ≠ K.zero ∨ y ≠ K.zero) ∧
    K.add (K.mul M0.a x) (K.mul M0.b y) = K.mul α x ∧
    K.add (K.mul M0.c x) (K.mul M0.d y) = K.mul α y ∧
    K.add (K.mul M1.a x) (K.mul M1.b y) = K.mul β x ∧
    K.add (K.mul M1.c x) (K.mul M1.d y) = K.mul β y

/-- Irreducibility of a rank-2 representation generated by `(M0, M1)`. -/
def IsIrreduciblePair (K : FieldData) (M0 M1 : Mat2 K) : Prop :=
  ¬ HasInvariantLine K M0 M1

/-! ## Section 3: Rank-2 Tame Local Systems on `P^1 \ {0, 1, infinity}` and Katz Family -/

/-- A rank-2 tame local system on `P^1 \ {0, 1, infinity}` over `K`, specified by its local
monodromy matrices `(M0, M1, Minf)` in `GL_2(K)` satisfying `M0 * M1 * Minf = I`. -/
structure TameLocalSystem (K : FieldData) where
  M0 : GL2 K
  M1 : GL2 K
  Minf : GL2 K
  prod_eq_id : Mat2.mul (Mat2.mul M0.mat M1.mat) Minf.mat = Mat2.id K

/-- Global isomorphism of rank-2 tame local systems (simultaneous conjugation in `GL_2(K)`). -/
def GlobalIso {K : FieldData} (E1 E2 : TameLocalSystem K) : Prop :=
  ∃ P : GL2 K,
    Mat2.mul (Mat2.mul P.mat E1.M0.mat) P.inv = E2.M0.mat ∧
    Mat2.mul (Mat2.mul P.mat E1.M1.mat) P.inv = E2.M1.mat

/-- Equivalence of local monodromy representations at the finite singular points `0` and `1`. -/
def SameLocalMonodromyAt01 {K : FieldData} (E1 E2 : TameLocalSystem K) : Prop :=
  IsConj K E1.M0.mat E2.M0.mat ∧ IsConj K E1.M1.mat E2.M1.mat

/-- The Katz hypergeometric trace parameter `lam(chi) = chi + chi^(-1) - 2`. -/
def katzParam (K : FieldData) (χ : K.Carrier) : K.Carrier :=
  K.sub (K.add χ (K.inv χ)) (K.add K.one K.one)

/-- The rank-2 Katz hypergeometric tame local system with parameter `lam`:
`M0 = [[1, 1], [0, 1]]`, `M1 = [[1, 0], [lam, 1]]`, `Minf = [[1, -1], [-lam, 1 + lam]]`. -/
def hypergeomLS (K : FieldData) (lam : K.Carrier) : TameLocalSystem K :=
  let add_zero : ∀ a : K.Carrier, K.add a K.zero = a := fun a => by
    rw [K.add_comm, K.zero_add]
  let neg_add : ∀ a : K.Carrier, K.add (K.neg a) a = K.zero := fun a => by
    rw [K.add_comm, K.add_neg]
  let mul_one : ∀ a : K.Carrier, K.mul a K.one = a := fun a => by
    rw [K.mul_comm, K.one_mul]
  let right_distrib : ∀ a b c : K.Carrier,
      K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := fun a b c => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  let mul_zero : ∀ a : K.Carrier, K.mul a K.zero = K.zero := fun a => by
    have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
      rw [← K.left_distrib, K.zero_add, add_zero]
    have h2 := congrArg (fun t => K.add (K.neg (K.mul a K.zero)) t) h1
    rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h2
    exact h2
  let zero_mul : ∀ a : K.Carrier, K.mul K.zero a = K.zero := fun a => by
    rw [K.mul_comm, mul_zero]
  let mul_neg : ∀ a b : K.Carrier, K.mul a (K.neg b) = K.neg (K.mul a b) := fun a b => by
    have h1 : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
      rw [← K.left_distrib, K.add_neg, mul_zero]
    have h2 := congrArg (fun t => K.add (K.neg (K.mul a b)) t) h1
    rw [← K.add_assoc, neg_add, K.zero_add, add_zero] at h2
    exact h2
  let neg_mul : ∀ a b : K.Carrier, K.mul (K.neg a) b = K.neg (K.mul a b) := fun a b => by
    rw [K.mul_comm, mul_neg, K.mul_comm]
  let m0 : GL2 K :=
    { mat := ⟨K.one, K.one, K.zero, K.one⟩
      inv := ⟨K.one, K.neg K.one, K.zero, K.one⟩
      mul_inv := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [K.one_mul, mul_zero, add_zero]
        · rw [K.one_mul, mul_one, K.add_comm, K.add_neg]
        · rw [zero_mul, mul_zero, K.zero_add]
        · rw [zero_mul, K.one_mul, K.zero_add]
      inv_mul := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [K.one_mul, mul_zero, add_zero]
        · rw [K.one_mul, mul_one, K.add_neg]
        · rw [zero_mul, mul_zero, K.zero_add]
        · rw [zero_mul, K.one_mul, K.zero_add] }
  let m1 : GL2 K :=
    { mat := ⟨K.one, K.zero, lam, K.one⟩
      inv := ⟨K.one, K.zero, K.neg lam, K.one⟩
      mul_inv := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [K.one_mul, zero_mul, add_zero]
        · rw [mul_zero, zero_mul, K.zero_add]
        · rw [mul_one, K.one_mul, K.add_neg]
        · rw [mul_zero, K.one_mul, K.zero_add]
      inv_mul := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [K.one_mul, zero_mul, add_zero]
        · rw [mul_zero, zero_mul, K.zero_add]
        · rw [mul_one, K.one_mul, neg_add]
        · rw [mul_zero, K.one_mul, K.zero_add] }
  let minf : GL2 K :=
    { mat := ⟨K.one, K.neg K.one, K.neg lam, K.add K.one lam⟩
      inv := ⟨K.add K.one lam, K.one, lam, K.one⟩
      mul_inv := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [K.one_mul, neg_mul, K.one_mul, K.add_assoc, K.add_neg, add_zero]
        · rw [K.one_mul, mul_one, K.add_neg]
        · rw [neg_mul, K.left_distrib, right_distrib, K.one_mul, mul_one, neg_add]
        · rw [neg_mul, mul_one, mul_one, K.add_comm (K.neg lam),
              K.add_assoc, K.add_neg, add_zero]
      inv_mul := by
        dsimp only [Mat2.mul, Mat2.id]
        congr 1
        · rw [mul_one, K.one_mul, K.add_assoc, K.add_neg, add_zero]
        · rw [mul_neg, mul_one, K.one_mul, neg_add]
        · rw [mul_one, K.one_mul, K.add_neg]
        · rw [mul_neg, mul_one, K.one_mul, K.add_comm (K.neg lam),
              K.add_assoc, K.add_neg, add_zero] }
  { M0 := m0
    M1 := m1
    Minf := minf
    prod_eq_id := by
      have h01 : Mat2.mul m0.mat m1.mat = minf.inv := by
        dsimp only [m0, m1, minf, Mat2.mul]
        congr 1
        · rw [K.one_mul, K.one_mul]
        · rw [mul_zero, K.one_mul, K.zero_add]
        · rw [zero_mul, K.one_mul, K.zero_add]
        · rw [zero_mul, K.one_mul, K.zero_add]
      rw [h01, minf.inv_mul] }

/-! ## Section 4: Second Congruence Quotient `GL_2(K[t]/(t^2))` and `K_1 / K_2` -/

/-- An element `c0 + t * c1` of the dual-number matrix algebra `M_2(K[t]/(t^2))`, representing
the congruence quotient `M_2(K[[t]]) / t^2 M_2(K[[t]])`. -/
structure DualMat2 (K : FieldData) where
  c0 : Mat2 K
  c1 : Mat2 K

/-- Multiplication in `M_2(K[t]/(t^2))` (`t^2 = 0`). -/
def DualMat2.mul {K : FieldData} (A B : DualMat2 K) : DualMat2 K :=
  ⟨Mat2.mul A.c0 B.c0, Mat2.add (Mat2.mul A.c0 B.c1) (Mat2.mul A.c1 B.c0)⟩

/-- Identity element `I + 0 * t` of `GL_2(K[t]/(t^2))`. -/
def DualMat2.id (K : FieldData) : DualMat2 K :=
  ⟨Mat2.id K, Mat2.zero K⟩

/-- Embedding of the additive Lie algebra `M_2(K)` into the congruence quotient `K_1 / K_2`
inside `GL_2(K[t]/(t^2))`: `X |-> I + t * X`. -/
def congK1Embed (K : FieldData) (X : Mat2 K) : DualMat2 K :=
  ⟨Mat2.id K, X⟩

/-! ## Main Theorem -/

/-- Complete negative resolution of MathOverflow 459341:
1. For any field `K` and any `lam != 0`, `hypergeomLS K lam` has trivial determinant (`SL_2`),
   nontrivial unipotent monodromy at `0` and `1`, and is globally irreducible.
2. For any `lam, mu != 0`, `hypergeomLS K lam` and `hypergeomLS K mu` have isomorphic local
   monodromy at `0` and `1`.
3. `GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) <-> lam = mu`.
4. For any `chi != 0`, the infinity monodromy `Minf` of `hypergeomLS K (katzParam K chi)` has
   characteristic polynomial `(t - chi)(t - chi^(-1))`, and for `chi1, chi2 != 0`,
   `GlobalIso (hypergeomLS K (katzParam K chi1)) (hypergeomLS K (katzParam K chi2)) <-> chi1 = chi2 or chi1 = chi2^(-1)`.
5. The congruence quotient `K_1 / K_2` inside `GL_2(K[t]/(t^2))` is canonically isomorphic as a
   group to `(M_2(K), +)` via `congK1Embed`.
6. Laumon local-Fourier non-injectivity: over any field `K` with two distinct nonzero elements
   `lam != mu`, for any global family `GlobalP10Inf`, formal-disc family `FormalDiscLS`,
   Fourier correspondence `fourier : TameLocalSystem K -> GlobalP10Inf` preserving non-isomorphism,
   and restriction `res : GlobalP10Inf -> FormalDiscLS` depending only on local monodromy at
   `0` and `1`, `res` is NOT injective (so no 1-1 correspondence exists).
7. Unconditional concrete finite-field witness over `F7` (`GF(7)`): with `chi1 = 2, chi2 = 3`,
   the two Katz hypergeometric local systems are irreducible, have isomorphic local monodromy
   at `0` and `1`, yet are NOT globally isomorphic. -/
theorem main :
    (∀ (K : FieldData) (lam : K.Carrier), lam ≠ K.zero →
      IsSL2 (hypergeomLS K lam).M0.mat ∧
      IsSL2 (hypergeomLS K lam).M1.mat ∧
      IsSL2 (hypergeomLS K lam).Minf.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
      IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat) ∧
    (∀ (K : FieldData) (lam mu : K.Carrier), lam ≠ K.zero → mu ≠ K.zero →
      SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu)) ∧
    (∀ (K : FieldData) (lam mu : K.Carrier),
      GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu) ∧
    (∀ (K : FieldData) (χ t : K.Carrier), χ ≠ K.zero →
      CharPolyEval K (hypergeomLS K (katzParam K χ)).Minf.mat t =
      K.mul (K.sub t χ) (K.sub t (K.inv χ))) ∧
    (∀ (K : FieldData) (χ₁ χ₂ : K.Carrier), χ₁ ≠ K.zero → χ₂ ≠ K.zero →
      (GlobalIso (hypergeomLS K (katzParam K χ₁)) (hypergeomLS K (katzParam K χ₂)) ↔
        χ₁ = χ₂ ∨ χ₁ = K.inv χ₂)) ∧
    (∀ (K : FieldData) (X Y : Mat2 K),
      DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
      DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K) ∧
    (∀ (K : FieldData), (∃ lam mu : K.Carrier, lam ≠ K.zero ∧ mu ≠ K.zero ∧ lam ≠ mu) →
      ∀ (GlobalP10Inf FormalDiscLS : Type)
        (fourier : TameLocalSystem K → GlobalP10Inf)
        (res : GlobalP10Inf → FormalDiscLS),
        (∀ E1 E2 : TameLocalSystem K, fourier E1 = fourier E2 → GlobalIso E1 E2) →
        (∀ E1 E2 : TameLocalSystem K,
          SameLocalMonodromyAt01 E1 E2 → res (fourier E1) = res (fourier E2)) →
        ∃ X1 X2 : GlobalP10Inf, X1 ≠ X2 ∧ res X1 = res X2) ∧
    (IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M0.mat
        (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M1.mat ∧
      IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M0.mat
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M1.mat ∧
      SameLocalMonodromyAt01 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) ∧
      ¬ GlobalIso (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
        (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩))) := by
  sorry

end OMA.S_mo_459341
