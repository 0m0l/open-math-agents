import Mathlib.Init

/-!
# Triviality of the map `(Sigma theta)^*` in symplectic K-theory

Source: https://mathoverflow.net/questions/461255

For positive integers `m < n`, consider the cofibration sequence
  `S^(4n+1) -> Sigma^(4m-1) Q_(n-m) -> Sigma^(4m-1) Q_(n-m+1) -> S^(4n+2) -> Sigma^(4m) Q_(n-m)`
where `Q_k` is the symplectic quasi-projective space of rank `k` (with one cell in each
dimension `4j - 1` for `1 <= j <= k`).

By Bott periodicity, `KSp~^(-2)(S^d) ~= KO~^(-6)(S^d) ~= pi_(d+6)(KO)`.
- For each cell `S^(4m + 4j - 1)` of `Sigma^(4m) Q_(n-m)`, we have `4(m+j) + 5 ≡ 1` or `5 (mod 8)`,
  so `KSp~^(-2)(S^(4m + 4j - 1))` is `Z/2Z` or `0` (hence 2-torsion).
- By skeletal induction via the exact sequences of the cofibrations
  `Sigma^(4m) Q_(j-1) -> Sigma^(4m) Q_j -> S^(4m + 4j - 1)`,
  every element of `KSp~^(-2)(Sigma^(4m) Q_(n-m))` is annihilated by `2^(n-m)`.
- Meanwhile, `KSp~^(-2)(S^(4n+2)) ~= pi_(4n+8)(KO) ~= Z`, which is torsion-free.
Hence every group homomorphism `(Sigma theta)^* : KSp~^(-2)(Sigma^(4m) Q_(n-m)) -> KSp~^(-2)(S^(4n+2))`
is identically zero.
-/

namespace OMA.S_mo_461255

/-- An abelian group. -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- Natural number scalar multiplication in an abelian group. -/
def nsmul (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.G → B.G
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- The infinite cyclic group `Z`. -/
def abInt : AbGroup where
  G := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  add_comm := Int.add_comm

/-- The cyclic group `Z/2Z` realized on `Bool` with `xor`. -/
def abZ2 : AbGroup where
  G := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg_cancel := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

/-- The trivial abelian group `0`. -/
def abZero : AbGroup where
  G := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- The 8-periodic Bott homotopy groups `pi_d(KO)`:
    `Z, Z/2Z, Z/2Z, 0, Z, 0, 0, 0` for `d mod 8 = 0, 1, 2, 3, 4, 5, 6, 7`. -/
def piKO (d : Nat) : AbGroup :=
  match d % 8 with
  | 0 => abInt
  | 1 => abZ2
  | 2 => abZ2
  | 4 => abInt
  | _ => abZero

/-- Reduced symplectic K-theory `KSp~^(-2)` on the cellular filtration
    `Sigma^(4m) Q_0 subset Sigma^(4m) Q_1 subset ...` of `Sigma^(4m) Q_k`,
    with Bott periodicity `KSp~^(-2)(S^d) ~= pi_(d+6)(KO)` and cofibration
    exact sequences `KSp~^(-2)(S^(4m + 4(j+1) - 1)) -> KSp~^(-2)(Sigma^(4m) Q_(j+1)) -> KSp~^(-2)(Sigma^(4m) Q_j)`. -/
structure KSp2Data (m : Nat) where
  KSpQ : Nat → AbGroup
  KSpSphere : Nat → AbGroup
  sphere_bott : ∀ d : Nat, AbIso (KSpSphere d) (piKO (d + 6))
  base_zero : ∀ x : (KSpQ 0).G, x = (KSpQ 0).zero
  qMap : (j : Nat) → AbHom (KSpSphere (4 * m + 4 * (j + 1) - 1)) (KSpQ (j + 1))
  iMap : (j : Nat) → AbHom (KSpQ (j + 1)) (KSpQ j)
  cofib_exact : ∀ j : Nat, ExactAt (qMap j) (iMap j)

/-- For all positive integers `m < n`, `KSp~^(-2)(Sigma^(4m) Q_(n-m))` is annihilated by
    `2^(n-m)`, `KSp~^(-2)(S^(4n+2))` is isomorphic to `Z`, and every homomorphism
    `(Sigma theta)^* : KSp~^(-2)(Sigma^(4m) Q_(n-m)) -> KSp~^(-2)(S^(4n+2))` is zero. -/
theorem main :
    ∀ (m n : Nat), 0 < m → m < n →
      ∀ (D : KSp2Data m)
        (sigmaThetaStar : AbHom (D.KSpQ (n - m)) (D.KSpSphere (4 * n + 2))),
        (∀ x : (D.KSpQ (n - m)).G,
          nsmul (D.KSpQ (n - m)) (2 ^ (n - m)) x = (D.KSpQ (n - m)).zero) ∧
        Nonempty (AbIso (D.KSpSphere (4 * n + 2)) abInt) ∧
        (∀ x : (D.KSpQ (n - m)).G,
          sigmaThetaStar.toFun x = (D.KSpSphere (4 * n + 2)).zero) := by
  sorry

end OMA.S_mo_461255
