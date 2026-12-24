import Mathlib.Algebra.Group.Defs

/-!
# MO 103984: Interplay between two definitions of the transfer homomorphism

Let G be a group, K <= G a subgroup of finite index n, and mu : K -> A a homomorphism into
an abelian group A (modeling K -> K/L with K' <= L <= K). Given a right transversal T : Fin n -> G
of K in G, the right coset action satisfies T_i * g = c_T(i, g) * T_{act(g, i)} with c_T(i, g) in K.

1. Equivalence of Definition 1 (pretransfer product in A) and Definition 2 (determinant of the
   monomial induced representation mu^G over F_2[A], where -1 = 1 eliminates permutation signs):
   mu^G is a homomorphism into bijective monomial matrices, det(mu^G(g)) = lambda(g), lambda : G -> A
   is a homomorphism vanishing on commutators, and changing the transversal T conjugates mu^G by a
   bijective monomial matrix while leaving lambda unchanged.
2. Question 1 (kernel of lambda vs G-core of L):
   ker(mu^G) = Core_G(L) <= ker(lambda) always holds, yet the inclusion can be strict even for
   abelian G (G = Z/4Z, K = 2Z/4Z, L = 0, where Core_G(L) = 0 and G' = 0, yet ker(lambda) = K).
3. Question 2 (negative direction — un-determinanting lambda):
   Equality of transfer homomorphisms lambda_1 = lambda_2 does not imply isomorphism of the induced
   representations mu_1^G and mu_2^G over the group ring F_2[A] (witnessed by G = Z/2Z x Z/2Z,
   A = Z/2Z).
4. Question 2 (positive characterization in transversal language):
   Two monomial induced representations mu_1^G and mu_2^G of the same degree n are monomially
   equivalent if and only if (K_1, mu_1) and (K_2, mu_2) are G-conjugate.
-/

namespace OMA.S_mo_103984

/-- Product of a finite sequence in a commutative group A. -/
def prodFin {A : Type} [CommGroup A] : (n : Nat) → (Fin n → A) → A
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f i.castSucc) * f (Fin.last n)

/-- Right-transversal transfer setup: a subgroup K <= G of index n, a homomorphism mu : K -> A
into an abelian group A, and a complete right transversal T : Fin n -> G with coset action act. -/
structure TransferData (G A : Type) [Group G] [CommGroup A] (n : Nat) where
  K : G → Prop
  one_mem : K 1
  mul_mem : ∀ {a b : G}, K a → K b → K (a * b)
  inv_mem : ∀ {a : G}, K a → K a⁻¹
  μ : G → A
  μ_mul : ∀ {a b : G}, K a → K b → μ (a * b) = μ a * μ b
  T : Fin n → G
  act : G → Fin n → Fin n
  act_spec : ∀ (g : G) (i : Fin n), K (T i * g * (T (act g i))⁻¹)
  coset_unique : ∀ (i j : Fin n), K (T i * (T j)⁻¹) → i = j
  coset_cover : ∀ g : G, ∃ i : Fin n, K (g * (T i)⁻¹)

/-- Transversal cocycle c_T(i, g) = T_i * g * (T_{act(g, i)})^{-1} in K. -/
def cocycle {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (i : Fin n) (g : G) : G :=
  D.T i * g * (D.T (D.act g i))⁻¹

/-- Definition 1: the transfer homomorphism lambda : G -> A via a right transversal. -/
def transfer {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) : A :=
  prodFin n (fun i => D.μ (cocycle D i g))

/-- An n x n monomial matrix over A: entry (i, perm i) equals diag i and all other entries are 0. -/
structure MonomialMat (A : Type) (n : Nat) where
  perm : Fin n → Fin n
  diag : Fin n → A

/-- A monomial matrix is invertible (in GL_n(F_2[A])) when its underlying permutation is bijective. -/
def IsMonomialMat {A : Type} {n : Nat} (M : MonomialMat A n) : Prop :=
  (∀ i j : Fin n, M.perm i = M.perm j → i = j) ∧ (∀ j : Fin n, ∃ i : Fin n, M.perm i = j)

/-- Identity n x n monomial matrix. -/
def monomialOne {A : Type} [CommGroup A] {n : Nat} : MonomialMat A n where
  perm := fun i => i
  diag := fun _ => 1

/-- Multiplication of n x n monomial matrices: (M * N)_{i, N.perm (M.perm i)} = M.diag i * N.diag (M.perm i). -/
def monomialMul {A : Type} [CommGroup A] {n : Nat}
    (M N : MonomialMat A n) : MonomialMat A n where
  perm := fun i => N.perm (M.perm i)
  diag := fun i => M.diag i * N.diag (M.perm i)

/-- Determinant of a monomial matrix over F_2[A] (characteristic 2 kills permutation signs). -/
def monomialDet {A : Type} [CommGroup A] {n : Nat} (M : MonomialMat A n) : A :=
  prodFin n M.diag

/-- Definition 2: the induced monomial representation mu^G(g) in the transversal basis T. -/
def inducedMonomial {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) : MonomialMat A n where
  perm := D.act g
  diag := fun i => D.μ (cocycle D i g)

/-- The G-core of L = ker(mu): elements whose entire G-conjugacy class lies in L. -/
def CoreGL {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) : Prop :=
  ∀ x : G, D.K (x * g * x⁻¹) ∧ D.μ (x * g * x⁻¹) = 1

/-- Cyclic group Z/2Z = {e, t}. -/
inductive Z2
  | e | t

instance : CommGroup Z2 where
  mul
    | .e, b => b
    | .t, .e => .t
    | .t, .t => .e
  one := .e
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- Cyclic group Z/4Z. -/
inductive Z4
  | z0 | z1 | z2 | z3

instance : Group Z4 where
  mul
    | .z0, b => b
    | .z1, .z0 => .z1 | .z1, .z1 => .z2 | .z1, .z2 => .z3 | .z1, .z3 => .z0
    | .z2, .z0 => .z2 | .z2, .z1 => .z3 | .z2, .z2 => .z0 | .z2, .z3 => .z1
    | .z3, .z0 => .z3 | .z3, .z1 => .z0 | .z3, .z2 => .z1 | .z3, .z3 => .z2
  one := .z0
  inv
    | .z0 => .z0 | .z1 => .z3 | .z2 => .z2 | .z3 => .z1
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- Klein four-group V_4 = Z/2Z x Z/2Z. -/
inductive V4
  | e | a | b | ab

instance : Group V4 where
  mul
    | .e, y => y
    | .a, .e => .a | .a, .a => .e | .a, .b => .ab | .a, .ab => .b
    | .b, .e => .b | .b, .a => .ab | .b, .b => .e | .b, .ab => .a
    | .ab, .e => .ab | .ab, .a => .b | .ab, .b => .a | .ab, .ab => .e
  one := .e
  inv := id
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl

/-- The group ring F_2[Z/2Z] represented by pairs (c0, c1) for c0 * 1 + c1 * t (t^2 = 1). -/
def f2z2Zero : Bool × Bool := (false, false)
def f2z2One : Bool × Bool := (true, false)
def f2z2Add (x y : Bool × Bool) : Bool × Bool := (xor x.1 y.1, xor x.2 y.2)
def f2z2Mul (x y : Bool × Bool) : Bool × Bool :=
  (xor (x.1 && y.1) (x.2 && y.2), xor (x.1 && y.2) (x.2 && y.1))
def f2z2Embed : Z2 → Bool × Bool
  | .e => (true, false)
  | .t => (false, true)

/-- 2 x 2 matrices over F_2[Z/2Z]. -/
abbrev Mat2 := Fin 2 → Fin 2 → Bool × Bool

def mat2One : Mat2 := fun i j => if i = j then f2z2One else f2z2Zero

def mat2Mul (M N : Mat2) : Mat2 :=
  fun i j =>
    f2z2Add (f2z2Mul (M i ⟨0, by omega⟩) (N ⟨0, by omega⟩ j))
            (f2z2Mul (M i ⟨1, by omega⟩) (N ⟨1, by omega⟩ j))

/-- Embedding of a 2 x 2 monomial matrix over Z/2Z into M_2(F_2[Z/2Z]). -/
def monomialToMat2 (M : MonomialMat Z2 2) : Mat2 :=
  fun i j => if j = M.perm i then f2z2Embed (M.diag i) else f2z2Zero

/-- Main theorem for MO 103984:
1. Equivalence of Definitions 1 and 2, homomorphism property, and transversal independence.
2. Question 1: ker(mu^G) = Core_G(L) <= ker(lambda) always, with strict inclusion for Z/4Z.
3. Question 2 (negative): equal transfers do not imply isomorphic induced representations over F_2[A].
4. Question 2 (positive): monomial equivalence of mu_1^G and mu_2^G iff (K_1, mu_1) and (K_2, mu_2)
   are G-conjugate. -/
theorem main :
    (∀ (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n),
      (∀ g, IsMonomialMat (inducedMonomial D g)) ∧
      inducedMonomial D 1 = monomialOne ∧
      (∀ g h, inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h)) ∧
      (∀ M N : MonomialMat A n, IsMonomialMat M →
        monomialDet (monomialMul M N) = monomialDet M * monomialDet N) ∧
      (∀ g, monomialDet (inducedMonomial D g) = transfer D g) ∧
      (∀ g h, transfer D (g * h) = transfer D g * transfer D h) ∧
      (∀ g h, transfer D (g * h * g⁻¹ * h⁻¹) = 1) ∧
      (∀ D' : TransferData G A n,
        (∀ k, D.K k ↔ D'.K k) → (∀ k, D.K k → D.μ k = D'.μ k) →
        (∃ M : MonomialMat A n, IsMonomialMat M ∧
          ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial D' g) M) ∧
        (∀ g, transfer D g = transfer D' g))) ∧
    ((∀ (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n) (g : G),
      (inducedMonomial D g = monomialOne ↔ CoreGL D g) ∧
      (CoreGL D g → transfer D g = 1)) ∧
     (∃ (D : TransferData Z4 Z2 2) (g : Z4),
      transfer D g = 1 ∧ ¬ CoreGL D g)) ∧
    (∃ (D1 D2 : TransferData V4 Z2 2),
      (∀ g, transfer D1 g = transfer D2 g) ∧
      (¬ ∃ P Q : Mat2, mat2Mul P Q = mat2One ∧ mat2Mul Q P = mat2One ∧
        ∀ g, mat2Mul P (monomialToMat2 (inducedMonomial D1 g)) =
             mat2Mul (monomialToMat2 (inducedMonomial D2 g)) P)) ∧
    (∀ (G A : Type) [Group G] [CommGroup A] (n : Nat) (D1 D2 : TransferData G A n),
      (∃ M : MonomialMat A n, IsMonomialMat M ∧
        ∀ g, monomialMul M (inducedMonomial D1 g) = monomialMul (inducedMonomial D2 g) M) ↔
      (∃ x : G, (∀ k, D2.K k ↔ D1.K (x * k * x⁻¹)) ∧
        (∀ k, D2.K k → D2.μ k = D1.μ (x * k * x⁻¹)))) := by
  sorry

end OMA.S_mo_103984
