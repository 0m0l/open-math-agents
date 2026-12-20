import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 269869: Simple question about DG-algebras.

Given two differential graded algebras A and B (over the integers), consider:
  (1) There exists a quasi-isomorphism of DG-algebras A -> B.
  (2) There exists a DG-algebra C and quasi-isomorphisms C -> A and C -> B.
  (3) There exists a DG-category C and objects x, y in C such that x and y are
      isomorphic in the homotopy category H^0(C), A is isomorphic to End_C(x),
      and B is isomorphic to End_C(y).
  (4) The DG-categories A-mod and B-mod are DG-equivalent (there exists a
      DG-category C and quasi-equivalences C -> A-mod and C -> B-mod).

The question asks whether 1 => 2 => 3 => 4 with no reverse implications.
In fact, 1 => 2 and 3 => 2 hold for all DG-algebras, while 1 =/=> 3
(hence 2 =/=> 3), 3 =/=> 1 (hence 2 =/=> 1), and 4 =/=> 2 (hence 4 =/=> 3).
-/

namespace OMA.S_mo_269869

/-- A differential graded (associative, unital) algebra over the integers,
    presented by its underlying graded abelian group with parity involution `eps`. -/
structure DGAlgebra where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  d : carrier → carrier
  eps : carrier → carrier
  isDeg : Int → carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  d_add : ∀ a b, d (add a b) = add (d a) (d b)
  d_d : ∀ a, d (d a) = zero
  d_mul : ∀ a b, d (mul a b) = add (mul (d a) b) (mul (eps a) (d b))
  eps_add : ∀ a b, eps (add a b) = add (eps a) (eps b)
  eps_mul : ∀ a b, eps (mul a b) = mul (eps a) (eps b)
  eps_eps : ∀ a, eps (eps a) = a
  eps_d : ∀ a, eps (d a) = neg (d (eps a))
  isDeg_zero : ∀ n, isDeg n zero
  isDeg_one : isDeg 0 one
  isDeg_add : ∀ n a b, isDeg n a → isDeg n b → isDeg n (add a b)
  isDeg_neg : ∀ n a, isDeg n a → isDeg n (neg a)
  isDeg_mul : ∀ p q a b, isDeg p a → isDeg q b → isDeg (p + q) (mul a b)
  isDeg_d : ∀ n a, isDeg n a → isDeg (n + 1) (d a)
  isDeg_eps : ∀ n a, isDeg n a → eps a = if n % 2 = 0 then a else neg a
  isDeg_disjoint : ∀ p q a, p ≠ q → isDeg p a → isDeg q a → a = zero

/-- Subtraction in a DG-algebra. -/
abbrev DGAlgebra.sub (A : DGAlgebra) (a b : A.carrier) : A.carrier :=
  A.add a (A.neg b)

/-- A morphism of differential graded algebras. -/
structure DGAHom (A B : DGAlgebra) where
  toFun : A.carrier → B.carrier
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)
  map_d : ∀ a, toFun (A.d a) = B.d (toFun a)
  map_eps : ∀ a, toFun (A.eps a) = B.eps (toFun a)
  map_deg : ∀ n a, A.isDeg n a → B.isDeg n (toFun a)

/-- An isomorphism of differential graded algebras. -/
structure DGAIso (A B : DGAlgebra) where
  toHom : DGAHom A B
  invHom : DGAHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- A DG-algebra morphism is a quasi-isomorphism if it induces a bijection on
    cohomology H^n(A) -> H^n(B) in every degree n. -/
def IsQuasiIso {A B : DGAlgebra} (f : DGAHom A B) : Prop :=
  (∀ n y, B.isDeg n y → B.d y = B.zero →
    ∃ x b, A.isDeg n x ∧ A.d x = A.zero ∧ B.isDeg (n - 1) b ∧
      B.sub (f.toFun x) y = B.d b) ∧
  (∀ n x, A.isDeg n x → A.d x = A.zero →
    (∃ b, B.isDeg (n - 1) b ∧ f.toFun x = B.d b) →
    ∃ a, A.isDeg (n - 1) a ∧ x = A.d a)

/-- A differential graded category over the integers. -/
structure DGCategory.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  zero : ∀ {x y}, Hom x y
  add : ∀ {x y}, Hom x y → Hom x y → Hom x y
  neg : ∀ {x y}, Hom x y → Hom x y
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  d : ∀ {x y}, Hom x y → Hom x y
  eps : ∀ {x y}, Hom x y → Hom x y
  isDeg : ∀ {x y}, Int → Hom x y → Prop
  add_assoc : ∀ {x y} (a b c : Hom x y), add (add a b) c = add a (add b c)
  add_comm : ∀ {x y} (a b : Hom x y), add a b = add b a
  zero_add : ∀ {x y} (a : Hom x y), add zero a = a
  add_neg : ∀ {x y} (a : Hom x y), add a (neg a) = zero
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_add_left : ∀ {x y z} (g₁ g₂ : Hom y z) (f : Hom x y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {x y z} (g : Hom y z) (f₁ f₂ : Hom x y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  d_add : ∀ {x y} (a b : Hom x y), d (add a b) = add (d a) (d b)
  d_d : ∀ {x y} (a : Hom x y), d (d a) = zero
  d_comp : ∀ {x y z} (g : Hom y z) (f : Hom x y),
    d (comp g f) = add (comp (d g) f) (comp (eps g) (d f))
  eps_add : ∀ {x y} (a b : Hom x y), eps (add a b) = add (eps a) (eps b)
  eps_comp : ∀ {x y z} (g : Hom y z) (f : Hom x y),
    eps (comp g f) = comp (eps g) (eps f)
  eps_eps : ∀ {x y} (a : Hom x y), eps (eps a) = a
  eps_d : ∀ {x y} (a : Hom x y), eps (d a) = neg (d (eps a))
  isDeg_zero : ∀ {x y} n, isDeg n (zero (x := x) (y := y))
  isDeg_id : ∀ x, isDeg 0 (id x)
  isDeg_add : ∀ {x y} n (a b : Hom x y), isDeg n a → isDeg n b → isDeg n (add a b)
  isDeg_neg : ∀ {x y} n (a : Hom x y), isDeg n a → isDeg n (neg a)
  isDeg_comp : ∀ {x y z} q p (g : Hom y z) (f : Hom x y),
    isDeg q g → isDeg p f → isDeg (q + p) (comp g f)
  isDeg_d : ∀ {x y} n (a : Hom x y), isDeg n a → isDeg (n + 1) (d a)
  isDeg_eps : ∀ {x y} n (a : Hom x y),
    isDeg n a → eps a = if n % 2 = 0 then a else neg a
  isDeg_disjoint : ∀ {x y} p q (a : Hom x y), p ≠ q → isDeg p a → isDeg q a → a = zero

/-- Subtraction in a Hom-complex of a DG-category. -/
abbrev DGCategory.sub.{u, v} (C : DGCategory.{u, v}) {x y : C.Obj} (a b : C.Hom x y) : C.Hom x y :=
  C.add a (C.neg b)

/-- The endomorphism DG-algebra End_C(x) of an object x in a DG-category C. -/
def EndDGA.{u} (C : DGCategory.{u, 0}) (x : C.Obj) : DGAlgebra where
  carrier := C.Hom x x
  zero := C.zero
  one := C.id x
  add := C.add
  neg := C.neg
  mul := C.comp
  d := C.d
  eps := C.eps
  isDeg := C.isDeg
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_neg := C.add_neg
  mul_assoc := C.comp_assoc
  one_mul := C.id_comp
  mul_one := C.comp_id
  left_distrib := C.comp_add_right
  right_distrib := C.comp_add_left
  d_add := C.d_add
  d_d := C.d_d
  d_mul := C.d_comp
  eps_add := C.eps_add
  eps_mul := C.eps_comp
  eps_eps := C.eps_eps
  eps_d := C.eps_d
  isDeg_zero := C.isDeg_zero
  isDeg_one := C.isDeg_id x
  isDeg_add := C.isDeg_add
  isDeg_neg := C.isDeg_neg
  isDeg_mul := C.isDeg_comp
  isDeg_d := C.isDeg_d
  isDeg_eps := C.isDeg_eps
  isDeg_disjoint := C.isDeg_disjoint

/-- Two objects x and y are isomorphic in the homotopy category H^0(C) of a DG-category C. -/
def IsoInHo.{u, v} (C : DGCategory.{u, v}) (x y : C.Obj) : Prop :=
  ∃ (f : C.Hom x y) (g : C.Hom y x) (hx : C.Hom x x) (hy : C.Hom y y),
    C.isDeg 0 f ∧ C.d f = C.zero ∧
    C.isDeg 0 g ∧ C.d g = C.zero ∧
    C.isDeg (-1) hx ∧ C.add (C.comp g f) (C.neg (C.id x)) = C.d hx ∧
    C.isDeg (-1) hy ∧ C.add (C.comp f g) (C.neg (C.id y)) = C.d hy

/-- A left differential graded module over a DG-algebra A. -/
structure DGMod (A : DGAlgebra) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  d : carrier → carrier
  eps : carrier → carrier
  isDeg : Int → carrier → Prop
  smul : A.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_assoc : ∀ a b x, smul (A.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul A.one x = x
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (A.add a b) x = add (smul a x) (smul b x)
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_d : ∀ x, d (d x) = zero
  d_smul : ∀ a x, d (smul a x) = add (smul (A.d a) x) (smul (A.eps a) (d x))
  eps_add : ∀ x y, eps (add x y) = add (eps x) (eps y)
  eps_smul : ∀ a x, eps (smul a x) = smul (A.eps a) (eps x)
  eps_eps : ∀ x, eps (eps x) = x
  eps_d : ∀ x, eps (d x) = neg (d (eps x))
  isDeg_zero : ∀ n, isDeg n zero
  isDeg_add : ∀ n x y, isDeg n x → isDeg n y → isDeg n (add x y)
  isDeg_neg : ∀ n x, isDeg n x → isDeg n (neg x)
  isDeg_smul : ∀ p q a x, A.isDeg p a → isDeg q x → isDeg (p + q) (smul a x)
  isDeg_d : ∀ n x, isDeg n x → isDeg (n + 1) (d x)
  isDeg_eps : ∀ n x, isDeg n x → eps x = if n % 2 = 0 then x else neg x
  isDeg_disjoint : ∀ p q x, p ≠ q → isDeg p x → isDeg q x → x = zero

/-- Homogeneous-component representation of a finite-support morphism in A-mod. -/
structure DGModHom (A : DGAlgebra) (M N : DGMod A) where
  comp : Int → M.carrier → N.carrier
  map_add : ∀ n x y, comp n (M.add x y) = N.add (comp n x) (comp n y)
  map_deg : ∀ n k x, M.isDeg k x → N.isDeg (k + n) (comp n x)
  map_smul : ∀ n a x,
    comp n (M.smul a x) = N.smul (if n % 2 = 0 then a else A.eps a) (comp n x)
  finite_support : ∃ lo hi : Int, ∀ n, (n < lo ∨ hi < n) → ∀ x, comp n x = N.zero

/-- Extensionality for DGModHom. -/
private def dgModHom_ext {A : DGAlgebra} {M N : DGMod A} {f g : DGModHom A M N}
    (h : ∀ n x, f.comp n x = g.comp n x) : f = g := by
  cases f; cases g
  have hc : _ := funext (fun n => funext (fun x => h n x))
  subst hc
  rfl

/-- Finite sum in a DG-module over [lo, lo + len). -/
def modSum {A : DGAlgebra} (M : DGMod A) (lo : Int) : Nat → (Int → M.carrier) → M.carrier
  | 0, _ => M.zero
  | len + 1, F => M.add (modSum M lo len F) (F (lo + (len : Int)))

private def mod_add_zero {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private def mod_neg_add {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private def mod_neg_zero {A : DGAlgebra} (M : DGMod A) :
    M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rw [M.zero_add] at h
  exact h

private def mod_neg_neg {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  have h1 : M.add (M.neg (M.neg x)) (M.add (M.neg x) x) = M.neg (M.neg x) := by
    rw [mod_neg_add, mod_add_zero]
  rw [← M.add_assoc, mod_neg_add, M.zero_add] at h1
  exact h1.symm

private def mod_neg_add_dist {A : DGAlgebra} (M : DGMod A) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
        = M.add (M.add (M.add x y) (M.neg x)) (M.neg y) := by rw [← M.add_assoc]
      _ = M.add (M.add (M.add x (M.neg x)) y) (M.neg y) := by
            rw [M.add_assoc x y (M.neg x), M.add_comm y (M.neg x), ← M.add_assoc]
      _ = M.add (M.add M.zero y) (M.neg y) := by rw [M.add_neg]
      _ = M.add y (M.neg y) := by rw [M.zero_add]
      _ = M.zero := M.add_neg y
  have h2 : M.add (M.neg (M.add x y)) (M.add (M.add x y) (M.add (M.neg x) (M.neg y))) =
      M.neg (M.add x y) := by rw [h, mod_add_zero]
  rw [← M.add_assoc, mod_neg_add, M.zero_add] at h2
  exact h2.symm

private def mod_d_zero {A : DGAlgebra} (M : DGMod A) : M.d M.zero = M.zero := by
  have h : M.d M.zero = M.add (M.d M.zero) (M.d M.zero) := by
    have := M.d_add M.zero M.zero
    rw [M.zero_add] at this
    exact this
  have h2 : M.add (M.d M.zero) (M.neg (M.d M.zero)) =
      M.add (M.add (M.d M.zero) (M.d M.zero)) (M.neg (M.d M.zero)) := by
    rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero] at h2
  exact h2.symm

private def mod_d_neg {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.d (M.neg x) = M.neg (M.d x) := by
  have h : M.add (M.d x) (M.d (M.neg x)) = M.zero := by
    rw [← M.d_add, M.add_neg, mod_d_zero]
  have h2 : M.add (M.neg (M.d x)) (M.add (M.d x) (M.d (M.neg x))) = M.neg (M.d x) := by
    rw [h, mod_add_zero]
  rw [← M.add_assoc, mod_neg_add, M.zero_add] at h2
  exact h2

private def mod_smul_zero {A : DGAlgebra} (M : DGMod A) (a : A.carrier) :
    M.smul a M.zero = M.zero := by
  have h : M.smul a M.zero = M.add (M.smul a M.zero) (M.smul a M.zero) := by
    have := M.smul_add a M.zero M.zero
    rw [M.zero_add] at this
    exact this
  have h2 : M.add (M.smul a M.zero) (M.neg (M.smul a M.zero)) =
      M.add (M.add (M.smul a M.zero) (M.smul a M.zero)) (M.neg (M.smul a M.zero)) := by
    rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero] at h2
  exact h2.symm

private def mod_smul_neg {A : DGAlgebra} (M : DGMod A) (a : A.carrier) (x : M.carrier) :
    M.smul a (M.neg x) = M.neg (M.smul a x) := by
  have h : M.add (M.smul a x) (M.smul a (M.neg x)) = M.zero := by
    rw [← M.smul_add, M.add_neg, mod_smul_zero]
  have h2 : M.add (M.neg (M.smul a x)) (M.add (M.smul a x) (M.smul a (M.neg x))) =
      M.neg (M.smul a x) := by rw [h, mod_add_zero]
  rw [← M.add_assoc, mod_neg_add, M.zero_add] at h2
  exact h2

private def dga_neg_add_left (A : DGAlgebra) (a : A.carrier) :
    A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private def dga_add_zero (A : DGAlgebra) (a : A.carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private def dga_d_zero (A : DGAlgebra) : A.d A.zero = A.zero := by
  have h : A.d A.zero = A.add (A.d A.zero) (A.d A.zero) := by
    have := A.d_add A.zero A.zero
    rw [A.zero_add] at this
    exact this
  have h2 : A.add (A.d A.zero) (A.neg (A.d A.zero)) =
      A.add (A.add (A.d A.zero) (A.d A.zero)) (A.neg (A.d A.zero)) := by rw [← h]
  rw [A.add_neg, A.add_assoc, A.add_neg, dga_add_zero] at h2
  exact h2.symm

private def dga_d_neg (A : DGAlgebra) (a : A.carrier) :
    A.d (A.neg a) = A.neg (A.d a) := by
  have h : A.add (A.d a) (A.d (A.neg a)) = A.zero := by
    rw [← A.d_add, A.add_neg, dga_d_zero]
  have h2 : A.add (A.neg (A.d a)) (A.add (A.d a) (A.d (A.neg a))) = A.neg (A.d a) := by
    rw [h, dga_add_zero]
  rw [← A.add_assoc, dga_neg_add_left, A.zero_add] at h2
  exact h2

private def mod_zero_smul {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.smul A.zero x = M.zero := by
  have h : M.smul A.zero x = M.add (M.smul A.zero x) (M.smul A.zero x) := by
    have := M.add_smul A.zero A.zero x
    rw [A.zero_add] at this
    exact this
  have h2 : M.add (M.smul A.zero x) (M.neg (M.smul A.zero x)) =
      M.add (M.add (M.smul A.zero x) (M.smul A.zero x)) (M.neg (M.smul A.zero x)) := by
    rw [← h]
  rw [M.add_neg, M.add_assoc, M.add_neg, mod_add_zero] at h2
  exact h2.symm

private def mod_neg_smul {A : DGAlgebra} (M : DGMod A) (a : A.carrier) (x : M.carrier) :
    M.smul (A.neg a) x = M.neg (M.smul a x) := by
  have h : M.add (M.smul a x) (M.smul (A.neg a) x) = M.zero := by
    rw [← M.add_smul, A.add_neg, mod_zero_smul]
  have h2 : M.add (M.neg (M.smul a x)) (M.add (M.smul a x) (M.smul (A.neg a) x)) =
      M.neg (M.smul a x) := by rw [h, mod_add_zero]
  rw [← M.add_assoc, mod_neg_add, M.zero_add] at h2
  exact h2

private def modHom_map_zero {A : DGAlgebra} {M N : DGMod A}
    (f : DGModHom A M N) (n : Int) : f.comp n M.zero = N.zero := by
  have h : f.comp n M.zero = N.add (f.comp n M.zero) (f.comp n M.zero) := by
    have := f.map_add n M.zero M.zero
    rw [M.zero_add] at this
    exact this
  have h2 : N.add (f.comp n M.zero) (N.neg (f.comp n M.zero)) =
      N.add (N.add (f.comp n M.zero) (f.comp n M.zero)) (N.neg (f.comp n M.zero)) := by
    rw [← h]
  rw [N.add_neg, N.add_assoc, N.add_neg, mod_add_zero] at h2
  exact h2.symm

private def modHom_map_neg {A : DGAlgebra} {M N : DGMod A}
    (f : DGModHom A M N) (n : Int) (x : M.carrier) :
    f.comp n (M.neg x) = N.neg (f.comp n x) := by
  have h : N.add (f.comp n x) (f.comp n (M.neg x)) = N.zero := by
    rw [← f.map_add, M.add_neg, modHom_map_zero]
  have h2 : N.add (N.neg (f.comp n x)) (N.add (f.comp n x) (f.comp n (M.neg x))) =
      N.neg (f.comp n x) := by rw [h, mod_add_zero]
  rw [← N.add_assoc, mod_neg_add, N.zero_add] at h2
  exact h2

private def modSum_zero {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F : Int → M.carrier) (hF : ∀ k, lo ≤ k → k < lo + (len : Int) → F k = M.zero) :
    modSum M lo len F = M.zero := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih (fun k h1 h2 => hF k h1 (by omega)),
        hF (lo + (n : Int)) (by omega) (by omega), M.zero_add]

private def modSum_add {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F G : Int → M.carrier) :
    modSum M lo len (fun k => M.add (F k) (G k)) =
      M.add (modSum M lo len F) (modSum M lo len G) := by
  induction len with
  | zero => simp only [modSum]; rw [M.zero_add]
  | succ n ih =>
    simp only [modSum]
    rw [ih]
    have h1 := M.add_assoc (modSum M lo n F) (modSum M lo n G) (M.add (F (lo + ↑n)) (G (lo + ↑n)))
    have h2 := M.add_assoc (modSum M lo n G) (F (lo + ↑n)) (G (lo + ↑n))
    have h3 := M.add_comm (modSum M lo n G) (F (lo + ↑n))
    have h4 := M.add_assoc (F (lo + ↑n)) (modSum M lo n G) (G (lo + ↑n))
    have h5 := M.add_assoc (modSum M lo n F) (F (lo + ↑n)) (M.add (modSum M lo n G) (G (lo + ↑n)))
    rw [h1, ← h2, h3, h4, ← h5]

private def modSum_neg {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F : Int → M.carrier) :
    modSum M lo len (fun k => M.neg (F k)) = M.neg (modSum M lo len F) := by
  induction len with
  | zero => simp only [modSum]; exact (mod_neg_zero M).symm
  | succ n ih =>
    simp only [modSum]
    rw [ih, mod_neg_add_dist]

private def modSum_d {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F : Int → M.carrier) :
    modSum M lo len (fun k => M.d (F k)) = M.d (modSum M lo len F) := by
  induction len with
  | zero => simp only [modSum]; exact (mod_d_zero M).symm
  | succ n ih =>
    simp only [modSum]
    rw [ih, M.d_add]

private def modSum_smul {A : DGAlgebra} (M : DGMod A) (a : A.carrier)
    (lo : Int) (len : Nat) (F : Int → M.carrier) :
    modSum M lo len (fun k => M.smul a (F k)) = M.smul a (modSum M lo len F) := by
  induction len with
  | zero => simp only [modSum]; exact (mod_smul_zero M a).symm
  | succ n ih =>
    simp only [modSum]
    rw [ih, M.smul_add]

private def modSum_hom {A : DGAlgebra} {M N : DGMod A} (g : DGModHom A M N) (m : Int)
    (lo : Int) (len : Nat) (F : Int → M.carrier) :
    modSum N lo len (fun k => g.comp m (F k)) = g.comp m (modSum M lo len F) := by
  induction len with
  | zero => simp only [modSum]; exact (modHom_map_zero g m).symm
  | succ n ih =>
    simp only [modSum]
    rw [ih, g.map_add]

private def modSum_isDeg {A : DGAlgebra} (M : DGMod A) (d : Int)
    (lo : Int) (len : Nat) (F : Int → M.carrier)
    (hF : ∀ k, M.isDeg d (F k)) : M.isDeg d (modSum M lo len F) := by
  induction len with
  | zero => exact M.isDeg_zero d
  | succ n ih => exact M.isDeg_add d _ _ ih (hF _)

private def modSum_congr {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F G : Int → M.carrier) (h : ∀ k, lo ≤ k → k < lo + (len : Int) → F k = G k) :
    modSum M lo len F = modSum M lo len G := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (lo + ↑n) (by omega) (by omega)]

private def modSum_shift {A : DGAlgebra} (M : DGMod A) (lo s : Int) (len : Nat)
    (F : Int → M.carrier) :
    modSum M (lo + s) len (fun k => F (k - s)) = modSum M lo len F := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih]
    have h : lo + s + (n : Int) - s = lo + (n : Int) := by omega
    rw [h]

private def modSum_split {A : DGAlgebra} (M : DGMod A) (lo : Int) (a b : Nat)
    (F : Int → M.carrier) :
    modSum M lo (a + b) F = M.add (modSum M lo a F) (modSum M (lo + (a : Int)) b F) := by
  induction b with
  | zero => simp only [Nat.add_zero, modSum]; rw [mod_add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [modSum]
    rw [ih, M.add_assoc]
    have h : lo + (a : Int) + (n : Int) = lo + ((a + n : Nat) : Int) := by omega
    rw [h]

private def modSum_eq_of_support {A : DGAlgebra} (M : DGMod A)
    (lo1 lo2 : Int) (len1 len2 : Nat) (F : Int → M.carrier)
    (h1 : ∀ k, (k < lo1 ∨ lo1 + (len1 : Int) ≤ k) → F k = M.zero)
    (h2 : ∀ k, (k < lo2 ∨ lo2 + (len2 : Int) ≤ k) → F k = M.zero) :
    modSum M lo1 len1 F = modSum M lo2 len2 F := by
  let lo := min lo1 lo2
  let hi := max (lo1 + (len1 : Int)) (lo2 + (len2 : Int))
  have step : ∀ (l : Int) (n : Nat),
      lo ≤ l → l + (n : Int) ≤ hi →
      (∀ k, (k < l ∨ l + (n : Int) ≤ k) → F k = M.zero) →
      modSum M l n F = modSum M lo (hi - lo).toNat F := by
    intro l n hlo hhi hsupp
    have hpre : (l - lo).toNat + n + (hi - (l + (n : Int))).toNat = (hi - lo).toNat := by omega
    rw [← hpre, modSum_split, modSum_split]
    have hz1 : modSum M lo (l - lo).toNat F = M.zero :=
      modSum_zero M lo _ F (fun k _ hk => hsupp k (Or.inl (by omega)))
    have hz2 : modSum M (lo + ((l - lo).toNat + n : Nat)) (hi - (l + (n : Int))).toNat F = M.zero :=
      modSum_zero M _ _ F (fun k hk _ => hsupp k (Or.inr (by omega)))
    have hl : lo + ((l - lo).toNat : Int) = l := by omega
    rw [hz1, M.zero_add, hl, hz2, mod_add_zero]
  rw [step lo1 len1 (Int.min_le_left _ _) (Int.le_max_left _ _) h1,
      step lo2 len2 (Int.min_le_right _ _) (Int.le_max_right _ _) h2]

private def modSum_swap {A : DGAlgebra} (M : DGMod A)
    (lo1 lo2 : Int) (len1 len2 : Nat) (F : Int → Int → M.carrier) :
    modSum M lo1 len1 (fun i => modSum M lo2 len2 (fun j => F i j)) =
      modSum M lo2 len2 (fun j => modSum M lo1 len1 (fun i => F i j)) := by
  induction len1 with
  | zero =>
    simp only [modSum]
    exact (modSum_zero M lo2 len2 _ (fun _ _ _ => rfl)).symm
  | succ n ih =>
    simp only [modSum]
    rw [ih, ← modSum_add]

private def modSum_single {A : DGAlgebra} (M : DGMod A)
    (lo : Int) (len : Nat) (p : Int) (F : Int → M.carrier)
    (hp1 : lo ≤ p) (hp2 : p < lo + (len : Int))
    (hother : ∀ k, k ≠ p → F k = M.zero) :
    modSum M lo len F = F p := by
  have h1 : modSum M p 1 F = F p := by
    simp only [modSum, Int.ofNat_zero, Int.add_zero, M.zero_add]
  rw [← h1]
  apply modSum_eq_of_support M lo p len 1 F
  · intro k hk
    exact hother k (by omega)
  · intro k hk
    exact hother k (by omega)

/-- Composition of morphisms in A-mod via finite support. -/
noncomputable def DGModHom.compMod {A : DGAlgebra} {M N P : DGMod A}
    (g : DGModHom A N P) (f : DGModHom A M N) : DGModHom A M P where
  comp n x :=
    let lo := Classical.choose f.finite_support
    let hi := Classical.choose (Classical.choose_spec f.finite_support)
    modSum P lo (hi - lo + 1).toNat (fun p => g.comp (n - p) (f.comp p x))
  map_add n x y := by
    dsimp only
    rw [← modSum_add]
    apply modSum_congr
    intro p _ _
    rw [f.map_add, g.map_add]
  map_deg n k x hx := by
    dsimp only
    apply modSum_isDeg
    intro p
    have h1 := g.map_deg (n - p) (k + p) (f.comp p x) (f.map_deg p k x hx)
    have h2 : k + p + (n - p) = k + n := by omega
    rw [h2] at h1
    exact h1
  map_smul n a x := by
    dsimp only
    rw [← modSum_smul]
    apply modSum_congr
    intro p _ _
    rw [f.map_smul, g.map_smul]
    by_cases hn : n % 2 = 0 <;> by_cases hp : p % 2 = 0
    · have hnp : (n - p) % 2 = 0 := by omega
      simp [hn, hp, hnp]
    · have hnp : ¬ (n - p) % 2 = 0 := by omega
      simp [hn, hp, hnp, A.eps_eps]
    · have hnp : ¬ (n - p) % 2 = 0 := by omega
      simp [hn, hp, hnp]
    · have hnp : (n - p) % 2 = 0 := by omega
      simp [hn, hp, hnp]
  finite_support := by
    rcases f.finite_support with ⟨lof, hif, hf⟩
    rcases g.finite_support with ⟨log, hig, hg⟩
    refine ⟨lof + log, hif + hig, ?_⟩
    intro n hn x
    dsimp only
    apply modSum_zero
    intro p _ _
    by_cases hp : p < lof ∨ hif < p
    · rw [hf p hp x, modHom_map_zero]
    · have hnp : n - p < log ∨ hig < n - p := by omega
      rw [hg (n - p) hnp]

private def compMod_eq_sum {A : DGAlgebra} {M N P : DGMod A}
    (g : DGModHom A N P) (f : DGModHom A M N) (n : Int) (x : M.carrier)
    (lo hi : Int) (hsupp : ∀ p, (p < lo ∨ hi < p) → ∀ y, f.comp p y = N.zero) :
    (DGModHom.compMod g f).comp n x =
      modSum P lo (hi - lo + 1).toNat (fun p => g.comp (n - p) (f.comp p x)) := by
  dsimp only [DGModHom.compMod]
  have hf := Classical.choose_spec (Classical.choose_spec f.finite_support)
  apply modSum_eq_of_support
  · intro p hp
    have hlt : p < Classical.choose f.finite_support ∨
        Classical.choose (Classical.choose_spec f.finite_support) < p := by omega
    rw [hf p hlt x, modHom_map_zero]
  · intro p hp
    have hlt : p < lo ∨ hi < p := by omega
    rw [hsupp p hlt x, modHom_map_zero]

/-- Zero morphism in A-mod. -/
def DGModHom.zeroMod {A : DGAlgebra} {M N : DGMod A} : DGModHom A M N where
  comp _ _ := N.zero
  map_add _ _ _ := (N.zero_add N.zero).symm
  map_deg n k _ _ := N.isDeg_zero (k + n)
  map_smul _ _ _ := (mod_smul_zero N _).symm
  finite_support := ⟨0, -1, fun _ _ _ => rfl⟩

/-- Addition of morphisms in A-mod. -/
def DGModHom.addMod {A : DGAlgebra} {M N : DGMod A} (f g : DGModHom A M N) : DGModHom A M N where
  comp n x := N.add (f.comp n x) (g.comp n x)
  map_add n x y := by
    rw [f.map_add, g.map_add]
    have h1 := N.add_assoc (f.comp n x) (f.comp n y) (N.add (g.comp n x) (g.comp n y))
    have h2 := N.add_assoc (f.comp n y) (g.comp n x) (g.comp n y)
    have h3 := N.add_comm (f.comp n y) (g.comp n x)
    have h4 := N.add_assoc (g.comp n x) (f.comp n y) (g.comp n y)
    have h5 := N.add_assoc (f.comp n x) (g.comp n x) (N.add (f.comp n y) (g.comp n y))
    rw [h1, ← h2, h3, h4, ← h5]
  map_deg n k x hx := N.isDeg_add (k + n) _ _ (f.map_deg n k x hx) (g.map_deg n k x hx)
  map_smul n a x := by rw [f.map_smul, g.map_smul, N.smul_add]
  finite_support := by
    rcases f.finite_support with ⟨lo1, hi1, h1⟩
    rcases g.finite_support with ⟨lo2, hi2, h2⟩
    refine ⟨min lo1 lo2, max hi1 hi2, fun n hn x => ?_⟩
    rw [h1 n (by omega) x, h2 n (by omega) x, N.zero_add]

/-- Negation of a morphism in A-mod. -/
def DGModHom.negMod {A : DGAlgebra} {M N : DGMod A} (f : DGModHom A M N) : DGModHom A M N where
  comp n x := N.neg (f.comp n x)
  map_add n x y := by rw [f.map_add, mod_neg_add_dist]
  map_deg n k x hx := N.isDeg_neg (k + n) _ (f.map_deg n k x hx)
  map_smul n a x := by rw [f.map_smul, mod_smul_neg]
  finite_support := by
    rcases f.finite_support with ⟨lo, hi, h⟩
    exact ⟨lo, hi, fun n hn x => by rw [h n hn x, mod_neg_zero]⟩

/-- Identity morphism in A-mod. -/
def DGModHom.idMod {A : DGAlgebra} (M : DGMod A) : DGModHom A M M where
  comp n x := if n = 0 then x else M.zero
  map_add n x y := by
    split
    · rfl
    · exact (M.zero_add M.zero).symm
  map_deg n k x hx := by
    split
    · rename_i h; subst h; rw [Int.add_zero]; exact hx
    · exact M.isDeg_zero (k + n)
  map_smul n a x := by
    split
    · rename_i h; subst h; simp
    · exact (mod_smul_zero M _).symm
  finite_support := ⟨0, 0, fun n hn x => by
    have h : n ≠ 0 := by omega
    simp [h]⟩

/-- Differential of a morphism in A-mod. -/
def DGModHom.dMod {A : DGAlgebra} {M N : DGMod A} (f : DGModHom A M N) : DGModHom A M N where
  comp n x :=
    N.add (N.d (f.comp (n - 1) x))
      (N.neg (if (n - 1) % 2 = 0 then f.comp (n - 1) (M.d x) else N.neg (f.comp (n - 1) (M.d x))))
  map_add n x y := by
    rw [f.map_add, N.d_add, M.d_add, f.map_add]
    split
    · rw [mod_neg_add_dist]
      have h1 := N.add_assoc (N.d (f.comp (n - 1) x)) (N.d (f.comp (n - 1) y))
        (N.add (N.neg (f.comp (n - 1) (M.d x))) (N.neg (f.comp (n - 1) (M.d y))))
      have h2 := N.add_assoc (N.d (f.comp (n - 1) y)) (N.neg (f.comp (n - 1) (M.d x)))
        (N.neg (f.comp (n - 1) (M.d y)))
      have h3 := N.add_comm (N.d (f.comp (n - 1) y)) (N.neg (f.comp (n - 1) (M.d x)))
      have h4 := N.add_assoc (N.neg (f.comp (n - 1) (M.d x))) (N.d (f.comp (n - 1) y))
        (N.neg (f.comp (n - 1) (M.d y)))
      have h5 := N.add_assoc (N.d (f.comp (n - 1) x)) (N.neg (f.comp (n - 1) (M.d x)))
        (N.add (N.d (f.comp (n - 1) y)) (N.neg (f.comp (n - 1) (M.d y))))
      rw [h1, ← h2, h3, h4, ← h5]
    · rw [mod_neg_neg, mod_neg_neg, mod_neg_neg]
      have h1 := N.add_assoc (N.d (f.comp (n - 1) x)) (N.d (f.comp (n - 1) y))
        (N.add (f.comp (n - 1) (M.d x)) (f.comp (n - 1) (M.d y)))
      have h2 := N.add_assoc (N.d (f.comp (n - 1) y)) (f.comp (n - 1) (M.d x))
        (f.comp (n - 1) (M.d y))
      have h3 := N.add_comm (N.d (f.comp (n - 1) y)) (f.comp (n - 1) (M.d x))
      have h4 := N.add_assoc (f.comp (n - 1) (M.d x)) (N.d (f.comp (n - 1) y))
        (f.comp (n - 1) (M.d y))
      have h5 := N.add_assoc (N.d (f.comp (n - 1) x)) (f.comp (n - 1) (M.d x))
        (N.add (N.d (f.comp (n - 1) y)) (f.comp (n - 1) (M.d y)))
      rw [h1, ← h2, h3, h4, ← h5]
  map_deg n k x hx := by
    have h1 : N.isDeg (k + n) (N.d (f.comp (n - 1) x)) := by
      have := N.isDeg_d (k + (n - 1)) _ (f.map_deg (n - 1) k x hx)
      have heq : k + (n - 1) + 1 = k + n := by omega
      rw [heq] at this; exact this
    have h2 : N.isDeg (k + n) (f.comp (n - 1) (M.d x)) := by
      have := f.map_deg (n - 1) (k + 1) (M.d x) (M.isDeg_d k x hx)
      have heq : k + 1 + (n - 1) = k + n := by omega
      rw [heq] at this; exact this
    apply N.isDeg_add (k + n) _ _ h1
    split
    · exact N.isDeg_neg (k + n) _ h2
    · exact N.isDeg_neg (k + n) _ (N.isDeg_neg (k + n) _ h2)
  map_smul n a x := by
    by_cases h1 : (n - 1) % 2 = 0
    · have hn : ¬ n % 2 = 0 := by omega
      simp only [h1, hn, ite_true, ite_false]
      rw [f.map_smul, if_pos h1, N.d_smul, M.d_smul, f.map_add,
          f.map_smul, if_pos h1, f.map_smul, if_pos h1,
          mod_neg_add_dist, N.smul_add, mod_smul_neg]
      calc N.add (N.add (N.smul (A.d a) (f.comp (n - 1) x))
            (N.smul (A.eps a) (N.d (f.comp (n - 1) x))))
            (N.add (N.neg (N.smul (A.d a) (f.comp (n - 1) x)))
              (N.neg (N.smul (A.eps a) (f.comp (n - 1) (M.d x)))))
          = N.add (N.add (N.add (N.smul (A.d a) (f.comp (n - 1) x))
              (N.neg (N.smul (A.d a) (f.comp (n - 1) x))))
              (N.smul (A.eps a) (N.d (f.comp (n - 1) x))))
            (N.neg (N.smul (A.eps a) (f.comp (n - 1) (M.d x)))) := by
              rw [← N.add_assoc, N.add_assoc (N.smul (A.d a) (f.comp (n - 1) x)),
                  N.add_comm (N.smul (A.eps a) (N.d (f.comp (n - 1) x))),
                  ← N.add_assoc]
        _ = N.add (N.smul (A.eps a) (N.d (f.comp (n - 1) x)))
            (N.neg (N.smul (A.eps a) (f.comp (n - 1) (M.d x)))) := by
              rw [N.add_neg, N.zero_add]
    · have hn : n % 2 = 0 := by omega
      simp only [h1, hn, ite_true, ite_false]
      rw [f.map_smul, if_neg h1, N.d_smul, A.eps_eps, M.d_smul, f.map_add,
          f.map_smul, if_neg h1, f.map_smul, if_neg h1, A.eps_eps,
          mod_neg_neg, mod_neg_neg, N.smul_add]
      have heps : A.d (A.eps a) = A.neg (A.eps (A.d a)) := by
        have := A.eps_d a
        have h2 : A.add (A.eps (A.d a)) (A.d (A.eps a)) = A.zero := by
          rw [this, dga_neg_add_left]
        have h3 : A.add (A.neg (A.eps (A.d a))) (A.add (A.eps (A.d a)) (A.d (A.eps a))) =
            A.neg (A.eps (A.d a)) := by rw [h2, dga_add_zero]
        rw [← A.add_assoc, dga_neg_add_left, A.zero_add] at h3
        exact h3
      rw [heps, mod_neg_smul]
      calc N.add (N.add (N.neg (N.smul (A.eps (A.d a)) (f.comp (n - 1) x)))
            (N.smul a (N.d (f.comp (n - 1) x))))
            (N.add (N.smul (A.eps (A.d a)) (f.comp (n - 1) x))
              (N.smul a (f.comp (n - 1) (M.d x))))
          = N.add (N.add (N.add (N.neg (N.smul (A.eps (A.d a)) (f.comp (n - 1) x)))
              (N.smul (A.eps (A.d a)) (f.comp (n - 1) x)))
              (N.smul a (N.d (f.comp (n - 1) x))))
            (N.smul a (f.comp (n - 1) (M.d x))) := by
              rw [← N.add_assoc, N.add_assoc (N.neg (N.smul (A.eps (A.d a)) (f.comp (n - 1) x))),
                  N.add_comm (N.smul a (N.d (f.comp (n - 1) x))),
                  ← N.add_assoc]
        _ = N.add (N.smul a (N.d (f.comp (n - 1) x)))
            (N.smul a (f.comp (n - 1) (M.d x))) := by
              rw [mod_neg_add, N.zero_add]
  finite_support := by
    rcases f.finite_support with ⟨lo, hi, h⟩
    refine ⟨lo + 1, hi + 1, fun n hn x => ?_⟩
    have h' : n - 1 < lo ∨ hi < n - 1 := by omega
    rw [h (n - 1) h' x, h (n - 1) h' _, mod_d_zero]
    split <;> simp [mod_neg_zero, N.zero_add]

/-- Parity involution on morphisms in A-mod. -/
def DGModHom.epsMod {A : DGAlgebra} {M N : DGMod A} (f : DGModHom A M N) : DGModHom A M N where
  comp n x := if n % 2 = 0 then f.comp n x else N.neg (f.comp n x)
  map_add n x y := by
    split
    · exact f.map_add n x y
    · rw [f.map_add, mod_neg_add_dist]
  map_deg n k x hx := by
    split
    · exact f.map_deg n k x hx
    · exact N.isDeg_neg (k + n) _ (f.map_deg n k x hx)
  map_smul n a x := by
    by_cases hn : n % 2 = 0
    · simp only [hn, ite_true]; rw [f.map_smul, if_pos hn]
    · simp only [hn, ite_false]; rw [f.map_smul, if_neg hn, mod_smul_neg]
  finite_support := by
    rcases f.finite_support with ⟨lo, hi, h⟩
    refine ⟨lo, hi, fun n hn x => ?_⟩
    split
    · exact h n hn x
    · rw [h n hn x, mod_neg_zero]

/-- The DG-category A-mod of left differential graded A-modules. -/
noncomputable def DGModCat (A : DGAlgebra) : DGCategory.{1, 0} where
  Obj := DGMod A
  Hom M N := DGModHom A M N
  zero := DGModHom.zeroMod
  add := DGModHom.addMod
  neg := DGModHom.negMod
  id := DGModHom.idMod
  comp := DGModHom.compMod
  d := DGModHom.dMod
  eps := DGModHom.epsMod
  isDeg {M N} k f := ∀ n, n ≠ k → ∀ x, f.comp n x = N.zero
  add_assoc {M N} a b c := by
    apply dgModHom_ext; intro n x; exact N.add_assoc _ _ _
  add_comm {M N} a b := by
    apply dgModHom_ext; intro n x; exact N.add_comm _ _
  zero_add {M N} a := by
    apply dgModHom_ext; intro n x; exact N.zero_add _
  add_neg {M N} a := by
    apply dgModHom_ext; intro n x; exact N.add_neg _
  comp_assoc {W X Y Z} h g f := by
    apply dgModHom_ext; intro n x
    rcases f.finite_support with ⟨lof, hif, hf⟩
    rcases g.finite_support with ⟨log, hig, hg⟩
    have hgf : ∀ q, (q < lof + log ∨ hif + hig < q) → ∀ y,
        (DGModHom.compMod g f).comp q y = Y.zero := by
      intro q hq y
      rw [compMod_eq_sum g f q y lof hif hf]
      apply modSum_zero
      intro p hp1 hp2
      have hqp : q - p < log ∨ hig < q - p := by omega
      rw [hg (q - p) hqp]
    rw [compMod_eq_sum (DGModHom.compMod h g) f n x lof hif hf,
        compMod_eq_sum h (DGModHom.compMod g f) n x (lof + log) (hif + hig) hgf]
    have hlhs : modSum Z lof (hif - lof + 1).toNat
        (fun p => (DGModHom.compMod h g).comp (n - p) (f.comp p x)) =
        modSum Z lof (hif - lof + 1).toNat
          (fun p => modSum Z log (hig - log + 1).toNat
            (fun r => h.comp (n - p - r) (g.comp r (f.comp p x)))) := by
      apply modSum_congr; intro p _ _
      exact compMod_eq_sum h g (n - p) (f.comp p x) log hig hg
    have hrhs : modSum Z (lof + log) (hif + hig - (lof + log) + 1).toNat
        (fun q => h.comp (n - q) ((DGModHom.compMod g f).comp q x)) =
        modSum Z (lof + log) (hif + hig - (lof + log) + 1).toNat
          (fun q => modSum Z lof (hif - lof + 1).toNat
            (fun p => h.comp (n - q) (g.comp (q - p) (f.comp p x)))) := by
      apply modSum_congr; intro q _ _
      rw [compMod_eq_sum g f q x lof hif hf, ← modSum_hom]
    rw [hlhs, hrhs, modSum_swap Z (lof + log)]
    apply modSum_congr; intro p hp1 hp2
    rw [← modSum_shift Z log p (hig - log + 1).toNat]
    have hfun : (fun k => h.comp (n - p - (k - p)) (g.comp (k - p) (f.comp p x))) =
        (fun k => h.comp (n - k) (g.comp (k - p) (f.comp p x))) :=
      funext (fun k => congrArg (fun m => h.comp m (g.comp (k - p) (f.comp p x))) (by omega))
    rw [hfun]
    apply modSum_eq_of_support
    · intro q hq
      have hqp : q - p < log ∨ hig < q - p := by omega
      rw [hg (q - p) hqp, modHom_map_zero]
    · intro q hq
      by_cases hqp : q - p < log ∨ hig < q - p
      · rw [hg (q - p) hqp, modHom_map_zero]
      · exfalso; omega
  id_comp {M N} f := by
    apply dgModHom_ext; intro n x
    rcases f.finite_support with ⟨lo, hi, hf⟩
    by_cases hn : lo ≤ n ∧ n ≤ hi
    · rw [compMod_eq_sum (DGModHom.idMod N) f n x lo hi hf]
      have h := modSum_single N lo (hi - lo + 1).toNat n
        (fun p => (DGModHom.idMod N).comp (n - p) (f.comp p x)) hn.1 (by omega)
        (fun k hk => by
          have hnk : n - k ≠ 0 := by omega
          dsimp only [DGModHom.idMod]; rw [if_neg hnk])
      dsimp only [DGModHom.idMod] at h
      simp only [Int.sub_self, ite_true] at h
      exact h
    · have hfn : f.comp n x = N.zero := hf n (by omega) x
      rw [hfn, compMod_eq_sum (DGModHom.idMod N) f n x lo hi hf]
      apply modSum_zero; intro p hp1 hp2
      have hnp : n - p ≠ 0 := by omega
      dsimp only [DGModHom.idMod]; rw [if_neg hnp]
  comp_id {M N} f := by
    apply dgModHom_ext; intro n x
    rw [compMod_eq_sum f (DGModHom.idMod M) n x 0 0 (fun p hp y => by
      have hp0 : p ≠ 0 := by omega
      dsimp only [DGModHom.idMod]; rw [if_neg hp0])]
    dsimp only [DGModHom.idMod]
    simp only [Int.sub_self, Int.zero_add, Int.toNat_one, modSum, Int.ofNat_zero,
      Int.add_zero, Int.sub_zero, ite_true, N.zero_add]
  comp_add_left {M N P} g₁ g₂ f := by
    apply dgModHom_ext; intro n x
    rcases f.finite_support with ⟨lo, hi, hf⟩
    rw [compMod_eq_sum (DGModHom.addMod g₁ g₂) f n x lo hi hf]
    dsimp only [DGModHom.addMod]
    rw [compMod_eq_sum g₁ f n x lo hi hf,
        compMod_eq_sum g₂ f n x lo hi hf,
        ← modSum_add]
  comp_add_right {M N P} g f₁ f₂ := by
    apply dgModHom_ext; intro n x
    rcases f₁.finite_support with ⟨lo1, hi1, h1⟩
    rcases f₂.finite_support with ⟨lo2, hi2, h2⟩
    let lo := min lo1 lo2
    let hi := max hi1 hi2
    have h1' : ∀ p, (p < lo ∨ hi < p) → ∀ y, f₁.comp p y = N.zero :=
      fun p hp y => h1 p (by omega) y
    have h2' : ∀ p, (p < lo ∨ hi < p) → ∀ y, f₂.comp p y = N.zero :=
      fun p hp y => h2 p (by omega) y
    have h12 : ∀ p, (p < lo ∨ hi < p) → ∀ y, (DGModHom.addMod f₁ f₂).comp p y = N.zero :=
      fun p hp y => by dsimp only [DGModHom.addMod]; rw [h1' p hp y, h2' p hp y, N.zero_add]
    rw [compMod_eq_sum g (DGModHom.addMod f₁ f₂) n x lo hi h12]
    dsimp only [DGModHom.addMod]
    rw [compMod_eq_sum g f₁ n x lo hi h1',
        compMod_eq_sum g f₂ n x lo hi h2',
        ← modSum_add]
    apply modSum_congr; intro p _ _
    exact g.map_add (n - p) (f₁.comp p x) (f₂.comp p x)
  d_add {M N} a b := by
    apply dgModHom_ext; intro n x
    dsimp only [DGModHom.dMod, DGModHom.addMod]
    rw [N.d_add]
    split
    · rw [mod_neg_add_dist]
      have h1 := N.add_assoc (N.d (a.comp (n - 1) x)) (N.d (b.comp (n - 1) x))
        (N.add (N.neg (a.comp (n - 1) (M.d x))) (N.neg (b.comp (n - 1) (M.d x))))
      have h2 := N.add_assoc (N.d (b.comp (n - 1) x)) (N.neg (a.comp (n - 1) (M.d x)))
        (N.neg (b.comp (n - 1) (M.d x)))
      have h3 := N.add_comm (N.d (b.comp (n - 1) x)) (N.neg (a.comp (n - 1) (M.d x)))
      have h4 := N.add_assoc (N.neg (a.comp (n - 1) (M.d x))) (N.d (b.comp (n - 1) x))
        (N.neg (b.comp (n - 1) (M.d x)))
      have h5 := N.add_assoc (N.d (a.comp (n - 1) x)) (N.neg (a.comp (n - 1) (M.d x)))
        (N.add (N.d (b.comp (n - 1) x)) (N.neg (b.comp (n - 1) (M.d x))))
      rw [h1, ← h2, h3, h4, ← h5]
    · rw [mod_neg_neg, mod_neg_neg, mod_neg_neg]
      have h1 := N.add_assoc (N.d (a.comp (n - 1) x)) (N.d (b.comp (n - 1) x))
        (N.add (a.comp (n - 1) (M.d x)) (b.comp (n - 1) (M.d x)))
      have h2 := N.add_assoc (N.d (b.comp (n - 1) x)) (a.comp (n - 1) (M.d x))
        (b.comp (n - 1) (M.d x))
      have h3 := N.add_comm (N.d (b.comp (n - 1) x)) (a.comp (n - 1) (M.d x))
      have h4 := N.add_assoc (a.comp (n - 1) (M.d x)) (N.d (b.comp (n - 1) x))
        (b.comp (n - 1) (M.d x))
      have h5 := N.add_assoc (N.d (a.comp (n - 1) x)) (a.comp (n - 1) (M.d x))
        (N.add (N.d (b.comp (n - 1) x)) (b.comp (n - 1) (M.d x)))
      rw [h1, ← h2, h3, h4, ← h5]
  d_d {M N} f := by
    apply dgModHom_ext; intro n x
    dsimp only [DGModHom.dMod, DGModHom.zeroMod]
    rw [N.d_add, N.d_d, N.zero_add, M.d_d, modHom_map_zero]
    by_cases h1 : (n - 1) % 2 = 0
    · have h2 : ¬ (n - 1 - 1) % 2 = 0 := by omega
      simp only [h1, h2, ite_true, ite_false, mod_neg_neg, mod_neg_zero, mod_add_zero]
      exact N.add_neg _
    · have h2 : (n - 1 - 1) % 2 = 0 := by omega
      simp only [h1, h2, ite_true, ite_false, mod_d_neg, mod_neg_neg, mod_neg_zero, mod_add_zero]
      exact mod_neg_add N _
  d_comp {M N P} g f := by
    apply dgModHom_ext; intro n x
    rcases f.finite_support with ⟨lo, hi, hf⟩
    have hdf : ∀ p, (p < lo + 1 ∨ hi + 1 < p) → ∀ y,
        (DGModHom.dMod f).comp p y = N.zero := by
      intro p hp y
      have hp' : p - 1 < lo ∨ hi < p - 1 := by omega
      dsimp only [DGModHom.dMod]
      rw [hf (p - 1) hp' y, hf (p - 1) hp' _, mod_d_zero]
      split <;> simp [mod_neg_zero, N.zero_add]
    have h1 : (DGModHom.dMod (DGModHom.compMod g f)).comp n x =
        P.add (P.d ((DGModHom.compMod g f).comp (n - 1) x))
          (P.neg (if (n - 1) % 2 = 0 then (DGModHom.compMod g f).comp (n - 1) (M.d x)
            else P.neg ((DGModHom.compMod g f).comp (n - 1) (M.d x)))) := rfl
    have h2 : (DGModHom.addMod (DGModHom.compMod (DGModHom.dMod g) f)
        (DGModHom.compMod (DGModHom.epsMod g) (DGModHom.dMod f))).comp n x =
        P.add ((DGModHom.compMod (DGModHom.dMod g) f).comp n x)
          ((DGModHom.compMod (DGModHom.epsMod g) (DGModHom.dMod f)).comp n x) := rfl
    rw [h1, h2,
        compMod_eq_sum g f (n - 1) x lo hi hf,
        compMod_eq_sum g f (n - 1) (M.d x) lo hi hf,
        compMod_eq_sum (DGModHom.dMod g) f n x lo hi hf,
        compMod_eq_sum (DGModHom.epsMod g) (DGModHom.dMod f) n x (lo + 1) (hi + 1) hdf]
    dsimp only [DGModHom.dMod, DGModHom.epsMod]
    rw [← modSum_d]
    have hshift : modSum P (lo + 1) (hi + 1 - (lo + 1) + 1).toNat
        (fun p =>
          if (n - p) % 2 = 0 then
            g.comp (n - p) (N.add (N.d (f.comp (p - 1) x))
              (N.neg (if (p - 1) % 2 = 0 then f.comp (p - 1) (M.d x) else N.neg (f.comp (p - 1) (M.d x)))))
          else
            P.neg (g.comp (n - p) (N.add (N.d (f.comp (p - 1) x))
              (N.neg (if (p - 1) % 2 = 0 then f.comp (p - 1) (M.d x) else N.neg (f.comp (p - 1) (M.d x))))))) =
        modSum P lo (hi - lo + 1).toNat
          (fun p =>
            if (n - 1 - p) % 2 = 0 then
              g.comp (n - 1 - p) (N.add (N.d (f.comp p x))
                (N.neg (if p % 2 = 0 then f.comp p (M.d x) else N.neg (f.comp p (M.d x)))))
            else
              P.neg (g.comp (n - 1 - p) (N.add (N.d (f.comp p x))
                (N.neg (if p % 2 = 0 then f.comp p (M.d x) else N.neg (f.comp p (M.d x))))))) := by
      have hlen : (hi + 1 - (lo + 1) + 1).toNat = (hi - lo + 1).toNat := by omega
      rw [hlen, ← modSum_shift P lo 1 (hi - lo + 1).toNat]
      apply modSum_congr; intro p _ _
      have heq1 : n - p = n - 1 - (p - 1) := by omega
      rw [heq1]
    rw [hshift, ← modSum_add]
    have hlhs_sign :
        P.neg (if (n - 1) % 2 = 0 then modSum P lo (hi - lo + 1).toNat (fun p => g.comp (n - 1 - p) (f.comp p (M.d x)))
          else P.neg (modSum P lo (hi - lo + 1).toNat (fun p => g.comp (n - 1 - p) (f.comp p (M.d x))))) =
        modSum P lo (hi - lo + 1).toNat (fun p =>
          if (n - 1) % 2 = 0 then P.neg (g.comp (n - 1 - p) (f.comp p (M.d x)))
          else g.comp (n - 1 - p) (f.comp p (M.d x))) := by
      by_cases hn1 : (n - 1) % 2 = 0
      · rw [if_pos hn1, ← modSum_neg]
        apply modSum_congr; intro p _ _; rw [if_pos hn1]
      · rw [if_neg hn1, mod_neg_neg]
        apply modSum_congr; intro p _ _; rw [if_neg hn1]
    rw [hlhs_sign, ← modSum_add]
    apply modSum_congr; intro p _ _
    have hnp_eq : n - p - 1 = n - 1 - p := by omega
    rw [hnp_eq]
    by_cases hnp : (n - 1 - p) % 2 = 0 <;> by_cases hp : p % 2 = 0
    · have hn1 : (n - 1) % 2 = 0 := by omega
      simp only [hnp, hp, hn1, ite_true, ite_false]
      rw [g.map_add, modHom_map_neg]
      calc P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x))))
          = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x))) P.zero)
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by rw [mod_add_zero]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.add (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))
                (g.comp (n - 1 - p) (N.d (f.comp p x)))))
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by rw [mod_neg_add]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x)))))
            (P.add (g.comp (n - 1 - p) (N.d (f.comp p x)))
              (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x))))) := by
                rw [← P.add_assoc, P.add_assoc (P.add _ _)]
    · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
      simp only [hnp, hp, hn1, ite_true, ite_false, mod_neg_neg]
      rw [g.map_add]
      calc P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
            (g.comp (n - 1 - p) (f.comp p (M.d x)))
          = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x))) P.zero)
            (g.comp (n - 1 - p) (f.comp p (M.d x))) := by rw [mod_add_zero]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.add (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))
                (g.comp (n - 1 - p) (N.d (f.comp p x)))))
            (g.comp (n - 1 - p) (f.comp p (M.d x))) := by rw [mod_neg_add]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x)))))
            (P.add (g.comp (n - 1 - p) (N.d (f.comp p x)))
              (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by
                rw [← P.add_assoc, P.add_assoc (P.add _ _)]
    · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
      simp only [hnp, hp, hn1, ite_true, ite_false, mod_neg_neg]
      rw [g.map_add, modHom_map_neg, mod_neg_add_dist, mod_neg_neg]
      calc P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
            (g.comp (n - 1 - p) (f.comp p (M.d x)))
          = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x))) P.zero)
            (g.comp (n - 1 - p) (f.comp p (M.d x))) := by rw [mod_add_zero]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.add (g.comp (n - 1 - p) (N.d (f.comp p x)))
                (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))))
            (g.comp (n - 1 - p) (f.comp p (M.d x))) := by rw [P.add_neg]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (g.comp (n - 1 - p) (N.d (f.comp p x))))
            (P.add (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))
              (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by
                rw [← P.add_assoc, P.add_assoc (P.add _ _)]
    · have hn1 : (n - 1) % 2 = 0 := by omega
      simp only [hnp, hp, hn1, ite_true, ite_false, mod_neg_neg]
      rw [g.map_add, mod_neg_add_dist]
      calc P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x))))
          = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x))) P.zero)
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by rw [mod_add_zero]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (P.add (g.comp (n - 1 - p) (N.d (f.comp p x)))
                (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))))
            (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x)))) := by rw [P.add_neg]
        _ = P.add (P.add (P.d (g.comp (n - 1 - p) (f.comp p x)))
              (g.comp (n - 1 - p) (N.d (f.comp p x))))
            (P.add (P.neg (g.comp (n - 1 - p) (N.d (f.comp p x))))
              (P.neg (g.comp (n - 1 - p) (f.comp p (M.d x))))) := by
                rw [← P.add_assoc, P.add_assoc (P.add _ _)]
  eps_add {M N} a b := by
    apply dgModHom_ext; intro n x; dsimp only [DGModHom.epsMod, DGModHom.addMod]
    split
    · rfl
    · exact mod_neg_add_dist N _ _
  eps_comp {M N P} g f := by
    apply dgModHom_ext; intro n x
    rcases f.finite_support with ⟨lo, hi, hf⟩
    have hef : ∀ p, (p < lo ∨ hi < p) → ∀ y,
        (DGModHom.epsMod f).comp p y = N.zero := by
      intro p hp y; dsimp only [DGModHom.epsMod]; split
      · exact hf p hp y
      · rw [hf p hp y, mod_neg_zero]
    have h1 : (DGModHom.epsMod (DGModHom.compMod g f)).comp n x =
        if n % 2 = 0 then (DGModHom.compMod g f).comp n x
        else P.neg ((DGModHom.compMod g f).comp n x) := rfl
    rw [h1, compMod_eq_sum g f n x lo hi hf,
        compMod_eq_sum (DGModHom.epsMod g) (DGModHom.epsMod f) n x lo hi hef]
    dsimp only [DGModHom.epsMod]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      apply modSum_congr; intro p _ _
      by_cases hp : p % 2 = 0
      · have hnp : (n - p) % 2 = 0 := by omega
        simp [hp, hnp]
      · have hnp : ¬ (n - p) % 2 = 0 := by omega
        simp [hp, hnp, modHom_map_neg, mod_neg_neg]
    · rw [if_neg hn, ← modSum_neg]
      apply modSum_congr; intro p _ _
      by_cases hp : p % 2 = 0
      · have hnp : ¬ (n - p) % 2 = 0 := by omega
        simp [hp, hnp]
      · have hnp : (n - p) % 2 = 0 := by omega
        simp [hp, hnp, modHom_map_neg]
  eps_eps {M N} a := by
    apply dgModHom_ext; intro n x; dsimp only [DGModHom.epsMod]
    split
    · rfl
    · exact mod_neg_neg N _
  eps_d {M N} a := by
    apply dgModHom_ext; intro n x; dsimp only [DGModHom.epsMod, DGModHom.dMod, DGModHom.negMod]
    by_cases hn : n % 2 = 0
    · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
      simp only [hn, hn1, ite_true, ite_false, mod_d_neg, mod_neg_neg, mod_neg_add_dist]
    · have hn1 : (n - 1) % 2 = 0 := by omega
      simp only [hn, hn1, ite_true, ite_false]
  isDeg_zero {M N} _ _ _ _ := rfl
  isDeg_id M n hn x := by dsimp only [DGModHom.idMod]; rw [if_neg hn]
  isDeg_add {M N} k a b ha hb n hn x := by
    dsimp only [DGModHom.addMod]; rw [ha n hn x, hb n hn x, N.zero_add]
  isDeg_neg {M N} k a ha n hn x := by
    dsimp only [DGModHom.negMod]; rw [ha n hn x, mod_neg_zero]
  isDeg_comp {M N P} q p g f hg hf n hn x := by
    rw [compMod_eq_sum g f n x p p (fun k hk y => hf k (by omega) y)]
    simp only [Int.sub_self, Int.zero_add, Int.toNat_one, modSum, Int.ofNat_zero,
      Int.add_zero, P.zero_add]
    exact hg (n - p) (by omega) _
  isDeg_d {M N} k a ha n hn x := by
    dsimp only [DGModHom.dMod]
    have h1 : n - 1 ≠ k := by omega
    rw [ha (n - 1) h1 x, ha (n - 1) h1 _, mod_d_zero]
    split <;> simp [mod_neg_zero, N.zero_add]
  isDeg_eps {M N} k a ha := by
    apply dgModHom_ext; intro n x
    by_cases hnk : n = k
    · subst hnk
      by_cases hn : n % 2 = 0 <;> simp [hn, DGModHom.epsMod, DGModHom.negMod]
    · by_cases hn : n % 2 = 0 <;> by_cases hk : k % 2 = 0 <;>
        simp [hn, hk, DGModHom.epsMod, DGModHom.negMod, ha n hnk x, mod_neg_zero]
  isDeg_disjoint {M N} p q a hpq hp hq := by
    apply dgModHom_ext; intro n x
    by_cases hnp : n = p
    · subst hnp; exact hq n hpq x
    · exact hp n hnp x

/-- A differential graded functor between DG-categories. -/
structure DGFunctor.{u₁, v₁, u₂, v₂} (C : DGCategory.{u₁, v₁}) (D : DGCategory.{u₂, v₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_add : ∀ {x y} (a b : C.Hom x y), map (C.add a b) = D.add (map a) (map b)
  map_d : ∀ {x y} (a : C.Hom x y), map (C.d a) = D.d (map a)
  map_eps : ∀ {x y} (a : C.Hom x y), map (C.eps a) = D.eps (map a)
  map_deg : ∀ {x y} n (a : C.Hom x y), C.isDeg n a → D.isDeg n (map a)

/-- A DG-functor is a quasi-equivalence if it induces quasi-isomorphisms on all
    Hom-complexes and is essentially surjective on homotopy categories H^0. -/
def IsQuasiEquiv.{u₁, v₁, u₂, v₂} {C : DGCategory.{u₁, v₁}} {D : DGCategory.{u₂, v₂}}
    (F : DGFunctor C D) : Prop :=
  (∀ (x y : C.Obj) (n : Int) (g : D.Hom (F.obj x) (F.obj y)),
    D.isDeg n g → D.d g = D.zero →
    ∃ (f : C.Hom x y) (h : D.Hom (F.obj x) (F.obj y)),
      C.isDeg n f ∧ C.d f = C.zero ∧ D.isDeg (n - 1) h ∧
      D.add (F.map f) (D.neg g) = D.d h) ∧
  (∀ (x y : C.Obj) (n : Int) (f : C.Hom x y),
    C.isDeg n f → C.d f = C.zero →
    (∃ (h : D.Hom (F.obj x) (F.obj y)), D.isDeg (n - 1) h ∧ F.map f = D.d h) →
    ∃ (k : C.Hom x y), C.isDeg (n - 1) k ∧ f = C.d k) ∧
  (∀ y : D.Obj, ∃ x : C.Obj, IsoInHo D (F.obj x) y)

/-- Condition (1): There exists a quasi-isomorphic DG-algebra morphism A -> B. -/
def Cond1 (A B : DGAlgebra) : Prop :=
  ∃ f : DGAHom A B, IsQuasiIso f

/-- Condition (2): There exists a DG-algebra C with quasi-isomorphisms C -> A and C -> B. -/
def Cond2 (A B : DGAlgebra) : Prop :=
  ∃ (C : DGAlgebra) (u : DGAHom C A) (v : DGAHom C B), IsQuasiIso u ∧ IsQuasiIso v

/-- Condition (3): There exists a DG-category C and objects x, y isomorphic in H^0(C)
    with A isomorphic to End(x) and B isomorphic to End(y). -/
def Cond3 (A B : DGAlgebra) : Prop :=
  ∃ (C : DGCategory.{1, 0}) (x y : C.Obj),
    IsoInHo C x y ∧
    Nonempty (DGAIso A (EndDGA C x)) ∧
    Nonempty (DGAIso B (EndDGA C y))

/-- Condition (4): The DG-categories A-mod and B-mod are DG-equivalent
    (connected by a span of quasi-equivalences). -/
def Cond4 (A B : DGAlgebra) : Prop :=
  ∃ (C : DGCategory.{1, 0}) (F : DGFunctor C (DGModCat A)) (G : DGFunctor C (DGModCat B)),
    IsQuasiEquiv F ∧ IsQuasiEquiv G

/-- Main theorem for MO 269869:
    Exact logical relationships among conditions (1), (2), (3), (4) for DG-algebras:
    (1) => (2) and (3) => (2) always hold (refuting 3 =/=> 2), while
    (1) =/=> (3) (refuting 2 => 3), (3) =/=> (1) (confirming 2 =/=> 1),
    and (4) =/=> (2) (confirming 4 =/=> 3). -/
theorem main :
    (∀ A B, Cond1 A B → Cond2 A B) ∧
    (∀ A B, Cond3 A B → Cond2 A B) ∧
    (∃ A B, Cond1 A B ∧ ¬ Cond3 A B) ∧
    (∃ A B, Cond3 A B ∧ ¬ Cond1 A B) ∧
    (∃ A B, Cond4 A B ∧ ¬ Cond2 A B) := by
  sorry

end OMA.S_mo_269869
