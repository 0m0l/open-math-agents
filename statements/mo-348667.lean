import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_348667

/-- A commutative field of characteristic not equal to 2 (modeling R and Q). -/
structure BaseField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero

/-- Basis masks for the Clifford algebra Cl(n, F): subsets of Fin n. -/
abbrev Mask (n : Nat) := Fin n → Bool

/-- Cons a Boolean head onto a mask of length n. -/
def maskCons {n : Nat} (b : Bool) (s : Mask n) : Mask (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => s ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Tail of a mask of length n + 1. -/
def maskTail {n : Nat} (s : Mask (n + 1)) : Mask n :=
  fun i => s i.succ

/-- Decidable Boolean equality on masks. -/
def maskEq : (n : Nat) → Mask n → Mask n → Bool
  | 0, _, _ => true
  | n + 1, s, t => (s 0 == t 0) && maskEq n (maskTail s) (maskTail t)

/-- Pointwise XOR (symmetric difference) of basis masks. -/
def maskXor {n : Nat} (s t : Mask n) : Mask n :=
  fun i => xor (s i) (t i)

/-- Empty mask (scalar 1). -/
def maskEmpty (n : Nat) : Mask n := fun _ => false

/-- Full mask (volume element e_0 ... e_{n-1}). -/
def maskFull (n : Nat) : Mask n := fun _ => true

/-- Singleton mask {i} (generator e_i). -/
def maskSingle {n : Nat} (i : Fin n) : Mask n :=
  fun j => decide (j = i)

/-- Parity (number of true bits mod 2) of a mask. -/
def maskParity : (n : Nat) → Mask n → Bool
  | 0, _ => false
  | n + 1, s => xor (s 0) (maskParity n (maskTail s))

/-- Hamming weight (cardinality) of a mask. -/
def maskWeight : (n : Nat) → Mask n → Nat
  | 0, _ => 0
  | n + 1, s => (if s 0 then 1 else 0) + maskWeight n (maskTail s)

/-- Sign bit for Clifford multiplication e_s * e_t = (-1)^(signBool s t) e_{s xor t}
    with signature e_i^2 = -1 and e_i e_j = -e_j e_i. -/
def signBool : (n : Nat) → Mask n → Mask n → Bool
  | 0, _, _ => false
  | n + 1, s, t =>
      xor (maskParity (n + 1) s && t 0)
          (signBool n (maskTail s) (maskTail t))

/-- Sign bit for Clifford reversion tilde(e_s) = (-1)^(|s|(|s|-1)/2) e_s. -/
def revBool : (n : Nat) → Mask n → Bool
  | 0, _ => false
  | n + 1, s =>
      xor (maskParity n (maskTail s) && s 0)
          (revBool n (maskTail s))

/-- Apply a Boolean sign to a field element. -/
def applySign (F : BaseField) (b : Bool) (a : F.carrier) : F.carrier :=
  if b then F.neg a else a

/-- Sum of a function over all 2^n basis masks. -/
def sumMask (F : BaseField) : (n : Nat) → (Mask n → F.carrier) → F.carrier
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
      F.add (sumMask F n (fun s => f (maskCons false s)))
            (sumMask F n (fun s => f (maskCons true s)))

/-- Sum of a function over Fin n. -/
def sumFin (F : BaseField) : (n : Nat) → (Fin n → F.carrier) → F.carrier
  | 0, _ => F.zero
  | n + 1, f => F.add (f 0) (sumFin F n (fun i => f i.succ))

/-- Elements of the Clifford algebra Cl(n, F). -/
abbrev Cl (n : Nat) (F : BaseField) := Mask n → F.carrier

def clZero (n : Nat) (F : BaseField) : Cl n F := fun _ => F.zero

def clBasis (n : Nat) (F : BaseField) (s : Mask n) : Cl n F :=
  fun t => if maskEq n t s then F.one else F.zero

def clOne (n : Nat) (F : BaseField) : Cl n F := clBasis n F (maskEmpty n)

def clVol (n : Nat) (F : BaseField) : Cl n F := clBasis n F (maskFull n)

def clAdd (n : Nat) (F : BaseField) (x y : Cl n F) : Cl n F :=
  fun s => F.add (x s) (y s)

def clNeg (n : Nat) (F : BaseField) (x : Cl n F) : Cl n F :=
  fun s => F.neg (x s)

def clMul (n : Nat) (F : BaseField) (x y : Cl n F) : Cl n F :=
  fun u =>
    sumMask F n (fun s =>
      let t := maskXor s u
      applySign F (signBool n s t) (F.mul (x s) (y t)))

def clRev (n : Nat) (F : BaseField) (x : Cl n F) : Cl n F :=
  fun s => applySign F (revBool n s) (x s)

/-- Embedding of a vector v in F^n as a grade-1 element of Cl(n, F). -/
def clVec (n : Nat) (F : BaseField) (v : Fin n → F.carrier) : Cl n F :=
  fun s => sumFin F n (fun i => if maskEq n s (maskSingle i) then v i else F.zero)

/-- A vector v in F^n is a unit vector iff sum_i v_i^2 = 1. -/
def IsUnitVec (n : Nat) (F : BaseField) (v : Fin n → F.carrier) : Prop :=
  sumFin F n (fun i => F.mul (v i) (v i)) = F.one

/-- The Spin group Spin(n, F): products of an even number of unit vectors in Cl(n, F). -/
inductive IsSpin (n : Nat) (F : BaseField) : Cl n F → Prop
  | one : IsSpin n F (clOne n F)
  | mul_pair (v w : Fin n → F.carrier) (hv : IsUnitVec n F v) (hw : IsUnitVec n F w)
      (g : Cl n F) (hg : IsSpin n F g) :
      IsSpin n F (clMul n F (clMul n F (clVec n F v) (clVec n F w)) g)

/-- The center Z(Spin(n, F)) of the Spin group. -/
def InCenter (n : Nat) (F : BaseField) (z : Cl n F) : Prop :=
  IsSpin n F z ∧ ∀ h, IsSpin n F h → clMul n F z h = clMul n F h z

/-- Even-grade elements of Cl(n, F) (the even subalgebra Cl^0(n, F)). -/
def IsEven (n : Nat) (F : BaseField) (x : Cl n F) : Prop :=
  ∀ s, maskParity n s = true → x s = F.zero

/-- Bivectors (grade-2 elements, representing the adjoint space so(n) = Lambda^2 F^n). -/
def IsBivec (n : Nat) (F : BaseField) (x : Cl n F) : Prop :=
  ∀ s, maskWeight n s ≠ 2 → x s = F.zero

/-- Left-multiplication (spinor) action of Spin(n, F) on Cl(n, F). -/
def spinorAct (n : Nat) (F : BaseField) (g x : Cl n F) : Cl n F :=
  clMul n F g x

/-- Conjugation action g x tilde(g) of Spin(n, F) on Cl(n, F) (inducing the vector
    representation on grade 1 and the adjoint representation on grade 2). -/
def conjAct (n : Nat) (F : BaseField) (g x : Cl n F) : Cl n F :=
  clMul n F (clMul n F g x) (clRev n F g)

/-- Systematic classification of the center Z(Spin(n, F)) and the representations
    on which Z(Spin(n, F)) acts trivially for all n >= 3 (including n = 3..10):
    1. Exact center structure: Z_2 for odd n; Z_4 for n = 4k+2; Z_2 x Z_2 for n = 4k.
    2. The spinor (left-multiplication) representation never has trivial center action.
    3. The n-dimensional vector representation has trivial center action iff n is odd,
       and is always non-trivial for Spin(n, F).
    4. The adjoint representation so(n) = Lambda^2 F^n (and all even-grade subspaces)
       is Spin(n, F)-invariant, non-trivial, and always has trivial center action.
    5. For Spin(4, F), the self-dual subspace {x in so(4) | omega_4 * x = x} is
       Spin(4, F)-invariant, non-trivial, and has trivial center action.
    6. Non-vacuousness witness: Rat forms a BaseField. -/
theorem main :
    (∀ (F : BaseField) (n : Nat), 3 ≤ n →
      -- (1a) Center for odd n is {1, -1} (order 2, Z_2)
      (n % 2 = 1 →
        (∀ z, InCenter n F z ↔ z = clOne n F ∨ z = clNeg n F (clOne n F)) ∧
        clOne n F ≠ clNeg n F (clOne n F)) ∧
      -- (1b) Center for even n is {1, -1, omega_n, -omega_n} (order 4: Z_4 or Z_2 x Z_2)
      (n % 2 = 0 →
        (∀ z, InCenter n F z ↔
          z = clOne n F ∨ z = clNeg n F (clOne n F) ∨
          z = clVol n F ∨ z = clNeg n F (clVol n F)) ∧
        clOne n F ≠ clNeg n F (clOne n F) ∧
        clOne n F ≠ clVol n F ∧
        clOne n F ≠ clNeg n F (clVol n F) ∧
        clNeg n F (clOne n F) ≠ clVol n F ∧
        clNeg n F (clOne n F) ≠ clNeg n F (clVol n F) ∧
        clVol n F ≠ clNeg n F (clVol n F) ∧
        (n % 4 = 2 → clMul n F (clVol n F) (clVol n F) = clNeg n F (clOne n F)) ∧
        (n % 4 = 0 → clMul n F (clVol n F) (clVol n F) = clOne n F)) ∧
      -- (2) Spinor action has non-trivial center action for all n >= 3
      (∃ z, InCenter n F z ∧ ∃ x, spinorAct n F z x ≠ x) ∧
      -- (3) Vector representation has trivial center action iff n is odd, and is non-trivial
      ((∀ z, InCenter n F z → ∀ v, conjAct n F z (clVec n F v) = clVec n F v) ↔ n % 2 = 1) ∧
      (∃ g, IsSpin n F g ∧ ∃ v, conjAct n F g (clVec n F v) ≠ clVec n F v) ∧
      -- (4) Even-grade and adjoint (bivector) representations are Spin-invariant,
      --     always have trivial center action, and the adjoint rep is non-trivial
      (∀ z, InCenter n F z → ∀ x, IsEven n F x → conjAct n F z x = x) ∧
      (∀ g, IsSpin n F g → ∀ x, IsEven n F x → IsEven n F (conjAct n F g x)) ∧
      (∀ g, IsSpin n F g → ∀ x, IsBivec n F x → IsBivec n F (conjAct n F g x)) ∧
      (∃ g, IsSpin n F g ∧ ∃ x, IsBivec n F x ∧ conjAct n F g x ≠ x)) ∧
    -- (5) Spin(4) self-dual adjoint subrepresentation (3-dimensional irreducible factor)
    (∀ (F : BaseField),
      (∀ g, IsSpin 4 F g → ∀ x, IsBivec 4 F x → clMul 4 F (clVol 4 F) x = x →
        IsBivec 4 F (conjAct 4 F g x) ∧ clMul 4 F (clVol 4 F) (conjAct 4 F g x) = conjAct 4 F g x) ∧
      (∀ z, InCenter 4 F z → ∀ x, IsBivec 4 F x → clMul 4 F (clVol 4 F) x = x →
        conjAct 4 F z x = x) ∧
      (∃ g, IsSpin 4 F g ∧ ∃ x, IsBivec 4 F x ∧ clMul 4 F (clVol 4 F) x = x ∧
        conjAct 4 F g x ≠ x)) ∧
    -- (6) Non-vacuousness: Rat is a BaseField
    (∃ F : BaseField, F.carrier = Rat) := by
  sorry

end OMA.S_mo_348667
