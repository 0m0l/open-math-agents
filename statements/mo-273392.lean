import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 273392 ("Hopf basis of the cohomology of a Lie group"):
Let M be a compact connected Lie group, F a closed normal subgroup, and B = M / F.
By Hopf's theorem, H*(F; Q) = Lambda_Q(a_1, ..., a_s) and H*(B; Q) = Lambda_Q(b_1, ..., b_t)
are exterior Hopf algebras on odd-degree primitive generators, and the Serre spectral
sequence of the group fibration F -> M -> B is a spectral sequence of bigraded-commutative
Hopf algebras with E_2 = H*(B; Q) ⊗ H*(F; Q) = Lambda_Q(a_1, ..., a_s, b_1, ..., b_t).
The question asks why every fiber generator a_i in E_2^{0, q_i} lies in ker(d_r) and no
base generator b_j in E_2^{p_j, 0} lies in im(d_r) for all r >= 2.

We formalize this completely from first principles over an arbitrary commutative ring R:
(1) Primitive characterization: in the bigraded exterior Hopf algebra Lambda_R(x_1, ..., x_n)
    with Koszul-signed wedge product and comultiplication, an element u is primitive
    (Delta(u) = u ⊗ 1 + 1 ⊗ u) if and only if u is an R-linear combination of the
    generators x_1, ..., x_n (supported solely on singleton subsets).
(2) Coderivations preserve primitives: any bigraded Hopf differential d_r (an R-linear
    graded derivation and graded coderivation with d_r(1) = 0) maps primitive elements
    to primitive elements.
(3) Serre spectral sequence degeneration and Hopf basis survival: when every generator
    has odd bidegree either (0, q_i) (fiber) or (p_j, 0) (base), every page-r (r >= 2)
    Hopf differential d_r vanishes on all fiber generators (by total-degree parity of
    primitives), on all base generators (by first-quadrant bidegree), and hence identically
    on all of E_r by the graded Leibniz rule. Consequently, when 1 != 0 in R, every a_i
    lies in ker(d_r) and no b_j lies in im(d_r), so E_2 = E_infinity.
(4) Necessity of odd-degree primitives: if a base generator is allowed to have even
    bidegree (2, 0) alongside an odd fiber generator of bidegree (0, 1), there exists an
    explicit nonzero page-2 Hopf differential d_2 with d_2^2 = 0 such that d_2(a) = b != 0.
-/

namespace OMA.S_mo_273392

/-- A commutative ring with unity. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Koszul sign action (-1)^k · a in a commutative ring R. -/
def rsign (R : CommRing) (k : Nat) (a : R.Carrier) : R.Carrier :=
  if k % 2 = 0 then a else R.neg a

/-- Sum of a function over all boolean vectors S : Fin n → Bool. -/
def sumBool (R : CommRing) : ∀ (n : Nat), ((Fin n → Bool) → R.Carrier) → R.Carrier
  | 0, f => f Fin.elim0
  | n + 1, f =>
    R.add (sumBool R n (fun S => f (Fin.cases false S)))
          (sumBool R n (fun S => f (Fin.cases true S)))

/-- Cardinality of a subset S : Fin n → Bool. -/
def subsetCard : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + subsetCard (fun i => S i.succ)

/-- Predicate testing whether S is the empty subset. -/
def isEmpty {n : Nat} (S : Fin n → Bool) : Bool :=
  decide (subsetCard S = 0)

/-- Disjointness of two subsets A, B : Fin n → Bool. -/
def isDisjoint : ∀ {n : Nat}, (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, A, B =>
    (!(A ⟨0, Nat.zero_lt_succ n⟩ && B ⟨0, Nat.zero_lt_succ n⟩)) &&
      isDisjoint (fun i => A i.succ) (fun i => B i.succ)

/-- Subset inclusion A ⊆ S for A, S : Fin n → Bool. -/
def isSub : ∀ {n : Nat}, (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, A, S =>
    ((!(A ⟨0, Nat.zero_lt_succ n⟩)) || S ⟨0, Nat.zero_lt_succ n⟩) &&
      isSub (fun i => A i.succ) (fun i => S i.succ)

/-- Union of two subsets A, B : Fin n → Bool. -/
def boolUnion {n : Nat} (A B : Fin n → Bool) : Fin n → Bool :=
  fun i => A i || B i

/-- Set difference S \ A for S, A : Fin n → Bool. -/
def boolDiff {n : Nat} (S A : Fin n → Bool) : Fin n → Bool :=
  fun i => S i && !(A i)

/-- Singleton subset {i} in Fin n. -/
def singleton {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

/-- Horizontal (base) degree p of a monomial S given generator bidegrees. -/
def biDegP : ∀ {n : Nat}, (Fin n → Nat × Nat) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | n + 1, bideg, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then (bideg ⟨0, Nat.zero_lt_succ n⟩).1 else 0) +
      biDegP (fun i => bideg i.succ) (fun i => S i.succ)

/-- Vertical (fiber) degree q of a monomial S given generator bidegrees. -/
def biDegQ : ∀ {n : Nat}, (Fin n → Nat × Nat) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | n + 1, bideg, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then (bideg ⟨0, Nat.zero_lt_succ n⟩).2 else 0) +
      biDegQ (fun i => bideg i.succ) (fun i => S i.succ)

/-- Total degree p + q of a monomial S. -/
def totDeg {n : Nat} (bideg : Fin n → Nat × Nat) (S : Fin n → Bool) : Nat :=
  biDegP bideg S + biDegQ bideg S

/-- Number of odd-degree generators present in a subset A. -/
def oddCount : ∀ {n : Nat}, (Fin n → Nat × Nat) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | n + 1, bideg, A =>
    (if A ⟨0, Nat.zero_lt_succ n⟩ &&
        decide (((bideg ⟨0, Nat.zero_lt_succ n⟩).1 + (bideg ⟨0, Nat.zero_lt_succ n⟩).2) % 2 = 1)
     then 1 else 0) +
      oddCount (fun i => bideg i.succ) (fun i => A i.succ)

/-- Number of Koszul inversions (i > j with i ∈ A, j ∈ B, both generators of odd total degree). -/
def koszulCount : ∀ {n : Nat}, (Fin n → Nat × Nat) → (Fin n → Bool) → (Fin n → Bool) → Nat
  | 0, _, _, _ => 0
  | n + 1, bideg, A, B =>
    (if B ⟨0, Nat.zero_lt_succ n⟩ &&
        decide (((bideg ⟨0, Nat.zero_lt_succ n⟩).1 + (bideg ⟨0, Nat.zero_lt_succ n⟩).2) % 2 = 1)
     then oddCount (fun i => bideg i.succ) (fun i => A i.succ)
     else 0) +
      koszulCount (fun i => bideg i.succ) (fun i => A i.succ) (fun i => B i.succ)

/-- Elements of the exterior algebra Lambda_R(x_0, ..., x_{n-1}), represented by monomial coordinates. -/
def ExtAlg (R : CommRing) (n : Nat) : Type :=
  (Fin n → Bool) → R.Carrier

/-- Addition in Lambda_R(x_0, ..., x_{n-1}). -/
def extAdd {R : CommRing} {n : Nat} (u v : ExtAlg R n) : ExtAlg R n :=
  fun S => R.add (u S) (v S)

/-- Scalar multiplication in Lambda_R(x_0, ..., x_{n-1}). -/
def extScale {R : CommRing} {n : Nat} (c : R.Carrier) (u : ExtAlg R n) : ExtAlg R n :=
  fun S => R.mul c (u S)

/-- Basis monomial e_T in Lambda_R(x_0, ..., x_{n-1}). -/
def extBasis (R : CommRing) {n : Nat} (T : Fin n → Bool) : ExtAlg R n :=
  fun S => if isSub T S && isSub S T then R.one else R.zero

/-- Multiplicative identity 1 = e_∅ in Lambda_R(x_0, ..., x_{n-1}). -/
def extOne (R : CommRing) (n : Nat) : ExtAlg R n :=
  extBasis R (fun _ => false)

/-- Algebra generator x_i = e_{i} in Lambda_R(x_0, ..., x_{n-1}). -/
def extGen (R : CommRing) {n : Nat} (i : Fin n) : ExtAlg R n :=
  extBasis R (singleton i)

/-- Koszul-signed wedge product on Lambda_R(x_0, ..., x_{n-1}). -/
def extMul {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (u v : ExtAlg R n) : ExtAlg R n :=
  fun S =>
    sumBool R n (fun A =>
      if isSub A S then
        rsign R (koszulCount bideg A (boolDiff S A)) (R.mul (u A) (v (boolDiff S A)))
      else R.zero)

/-- Grading involution alpha(u) = (-1)^{|u|} u. -/
def extParity {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (u : ExtAlg R n) : ExtAlg R n :=
  fun S => rsign R (totDeg bideg S) (u S)

/-- Koszul-signed comultiplication Delta : Lambda_R -> Lambda_R ⊗ Lambda_R with primitive generators. -/
def extComul {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (u : ExtAlg R n) (A B : Fin n → Bool) : R.Carrier :=
  if isDisjoint A B then
    rsign R (koszulCount bideg A B) (u (boolUnion A B))
  else R.zero

/-- Left unit inclusion u ⊗ 1 in Lambda_R ⊗ Lambda_R. -/
def extInl {R : CommRing} {n : Nat} (u : ExtAlg R n) (A B : Fin n → Bool) : R.Carrier :=
  if isEmpty B then u A else R.zero

/-- Right unit inclusion 1 ⊗ u in Lambda_R ⊗ Lambda_R. -/
def extInr {R : CommRing} {n : Nat} (u : ExtAlg R n) (A B : Fin n → Bool) : R.Carrier :=
  if isEmpty A then u B else R.zero

/-- An element u is primitive iff Delta(u) = u ⊗ 1 + 1 ⊗ u. -/
def IsPrimitive {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (u : ExtAlg R n) : Prop :=
  ∀ A B : Fin n → Bool, extComul bideg u A B = R.add (extInl u A B) (extInr u A B)

/-- Action (d ⊗ id) on a tensor T : (Fin n → Bool) → (Fin n → Bool) → R. -/
def tensorMapLeft {R : CommRing} {n : Nat} (d : ExtAlg R n → ExtAlg R n)
    (T : (Fin n → Bool) → (Fin n → Bool) → R.Carrier)
    (A B : Fin n → Bool) : R.Carrier :=
  sumBool R n (fun S => R.mul (d (extBasis R S) A) (T S B))

/-- Koszul-signed action (alpha ⊗ d) on a tensor T : (Fin n → Bool) → (Fin n → Bool) → R. -/
def tensorMapRight {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (d : ExtAlg R n → ExtAlg R n)
    (T : (Fin n → Bool) → (Fin n → Bool) → R.Carrier)
    (A B : Fin n → Bool) : R.Carrier :=
  rsign R (totDeg bideg A) (d (T A) B)

/-- A page-r differential of bidegree (r, 1 - r) on the bigraded exterior Hopf algebra. -/
structure HopfDiff (R : CommRing) {n : Nat} (bideg : Fin n → Nat × Nat) (r : Nat) where
  toFun : ExtAlg R n → ExtAlg R n
  map_add : ∀ u v S, toFun (extAdd u v) S = R.add (toFun u S) (toFun v S)
  map_scale : ∀ c u S, toFun (extScale c u) S = R.mul c (toFun u S)
  map_one : ∀ S, toFun (extOne R n) S = R.zero
  bideg_shift : ∀ S T, toFun (extBasis R S) T ≠ R.zero →
    biDegP bideg T = biDegP bideg S + r ∧ biDegQ bideg T + r = biDegQ bideg S + 1
  leibniz : ∀ u v S,
    toFun (extMul bideg u v) S =
      R.add (extMul bideg (toFun u) v S) (extMul bideg (extParity bideg u) (toFun v) S)
  coderiv : ∀ u A B,
    extComul bideg (toFun u) A B =
      R.add (tensorMapLeft toFun (extComul bideg u) A B)
            (tensorMapRight bideg toFun (extComul bideg u) A B)

/--
Main theorem for MathOverflow 273392 ("Hopf basis of the cohomology of a Lie group"):
1. Primitive elements of the exterior Hopf algebra Lambda_R(x_0, ..., x_{n-1}) are
   precisely the R-linear combinations of the generators x_i (supported on singletons).
2. Every bigraded Hopf differential d_r preserves primitive elements.
3. If every generator is either an odd-degree fiber generator (0, q_i) or an odd-degree
   base generator (p_j, 0), then every page-r (r >= 2) Hopf differential vanishes on
   every generator and identically on all of E_r; hence when 1 != 0 in R, every a_i
   lies in ker(d_r) and no b_j lies in im(d_r), so E_2 = E_infinity.
4. Allowing an even-degree base generator of bidegree (2, 0) admits a nonzero page-2
   Hopf differential d_2 with d_2^2 = 0 mapping the odd fiber generator a to b != 0.
-/
theorem main :
    -- (1) Characterization of primitives in Lambda_R(x_0, ..., x_{n-1})
    (∀ (R : CommRing) (n : Nat) (bideg : Fin n → Nat × Nat) (u : ExtAlg R n),
      IsPrimitive bideg u ↔ (∀ S : Fin n → Bool, subsetCard S ≠ 1 → u S = R.zero)) ∧
    -- (2) Hopf differentials preserve primitives
    (∀ (R : CommRing) (n : Nat) (bideg : Fin n → Nat × Nat) (r : Nat)
       (d : HopfDiff R bideg r) (u : ExtAlg R n),
      IsPrimitive bideg u → IsPrimitive bideg (d.toFun u)) ∧
    -- (3) Collapse of the Serre spectral sequence for odd-degree fiber/base Hopf generators
    (∀ (R : CommRing) (n : Nat) (bideg : Fin n → Nat × Nat)
       (_hodd : ∀ i : Fin n,
         ((bideg i).1 = 0 ∧ (bideg i).2 % 2 = 1) ∨
         ((bideg i).2 = 0 ∧ (bideg i).1 % 2 = 1))
       (r : Nat) (_hr : r ≥ 2) (d : HopfDiff R bideg r),
      (∀ (i : Fin n) (S : Fin n → Bool), d.toFun (extGen R i) S = R.zero) ∧
      (∀ (u : ExtAlg R n) (S : Fin n → Bool), d.toFun u S = R.zero) ∧
      (R.one ≠ R.zero → ∀ (i : Fin n) (u : ExtAlg R n),
        ¬ (∀ S : Fin n → Bool, d.toFun u S = extGen R i S))) ∧
    -- (4) Necessity of odd-degree primitives: explicit nonzero d_2 with d_2^2 = 0 when b has bidegree (2, 0)
    (∃ (R : CommRing) (bideg : Fin 2 → Nat × Nat) (d : HopfDiff R bideg 2),
      R.one ≠ R.zero ∧
      bideg ⟨0, by decide⟩ = (0, 1) ∧
      bideg ⟨1, by decide⟩ = (2, 0) ∧
      (∀ u S, d.toFun (d.toFun u) S = R.zero) ∧
      (∀ S, d.toFun (extGen R ⟨0, by decide⟩) S = extGen R ⟨1, by decide⟩ S) ∧
      ¬ (∀ S, d.toFun (extGen R ⟨0, by decide⟩) S = R.zero)) := by
  sorry

end OMA.S_mo_273392
