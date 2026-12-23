import Mathlib.Logic.Basic

/-!
# Homotopy Flat DG-Modules (mo-40036)

Following Keller (1994) and Positselski (MO 40036), we formalize associative
DG-algebras, left and right DG-modules, the DG-tensor product `F ⊗_A M`,
acyclicity, homotopy flatness (h-flatness), and the fundamental closure
properties of the class of h-flat right DG-modules:

1. The free right DG-module `A` over `A` is h-flat.
2. Closure under shift `F[1]`.
3. Closure under mapping cone `Cone(f)` of a DG-module morphism `f : F → G`.
4. Closure under DG-homotopy equivalence `F ≃ G`.
5. Closure under sequential directed colimits `colim_n F_n`.
6. Non-triviality: over the DG-algebra `ℤ` (concentrated in degree 0 with
   zero differential), `ℤ/2ℤ` is not h-flat.
-/

namespace OMA.S_mo_40036

/-- An abelian group structure on a carrier type `G`. -/
structure AbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A chain complex of abelian groups `(C, d)` with `d² = 0`. -/
structure ChainComplex (C : Type) extends AbGroup C where
  d : C → C
  d_zero : d zero = zero
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_comp : ∀ x, d (d x) = zero

/-- A chain complex is acyclic if every cycle is a boundary (`ker d = im d`). -/
def IsAcyclic {C : Type} (X : ChainComplex C) : Prop :=
  ∀ x : C, X.d x = X.zero → ∃ y : C, X.d y = x

/-- An associative unital DG-algebra over `ℤ`, equipped with its grading parity
involution `eps` (`x ↦ (-1)^{|x|} x`) and graded Leibniz differential `d`. -/
structure DGAlgebra (R : Type) extends ChainComplex R where
  one : R
  mul : R → R → R
  eps : R → R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  eps_zero : eps zero = zero
  eps_add : ∀ a b, eps (add a b) = add (eps a) (eps b)
  eps_one : eps one = one
  eps_mul : ∀ a b, eps (mul a b) = mul (eps a) (eps b)
  eps_invol : ∀ a, eps (eps a) = a
  d_one : d one = zero
  d_eps : ∀ a, d (eps a) = neg (eps (d a))
  d_mul : ∀ a b, d (mul a b) = add (mul (d a) b) (mul (eps a) (d b))

/-- A right DG-module over a DG-algebra `A`. -/
structure RightDGMod {R : Type} (A : DGAlgebra R) (F : Type) extends ChainComplex F where
  act : F → R → F
  eps : F → F
  act_one : ∀ x, act x A.one = x
  act_mul : ∀ x a b, act x (A.mul a b) = act (act x a) b
  act_add_left : ∀ x y a, act (add x y) a = add (act x a) (act y a)
  act_add_right : ∀ x a b, act x (A.add a b) = add (act x a) (act x b)
  eps_zero : eps zero = zero
  eps_add : ∀ x y, eps (add x y) = add (eps x) (eps y)
  eps_act : ∀ x a, eps (act x a) = act (eps x) (A.eps a)
  eps_invol : ∀ x, eps (eps x) = x
  d_eps : ∀ x, d (eps x) = neg (eps (d x))
  d_act : ∀ x a, d (act x a) = add (act (d x) a) (act (eps x) (A.d a))

/-- A left DG-module over a DG-algebra `A`. -/
structure LeftDGMod {R : Type} (A : DGAlgebra R) (M : Type) extends ChainComplex M where
  act : R → M → M
  act_one : ∀ m, act A.one m = m
  act_mul : ∀ a b m, act (A.mul a b) m = act a (act b m)
  act_add_left : ∀ a b m, act (A.add a b) m = add (act a m) (act b m)
  act_add_right : ∀ a m n, act a (add m n) = add (act a m) (act a n)
  d_act : ∀ a m, d (act a m) = add (act (A.d a) m) (act (A.eps a) (d m))

/-- A degree-0 morphism of right DG-modules over `A`. -/
structure DGModHom {R F G : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MG : RightDGMod A G) where
  toFun : F → G
  map_zero : toFun MF.zero = MG.zero
  map_add : ∀ x y, toFun (MF.add x y) = MG.add (toFun x) (toFun y)
  map_act : ∀ x a, toFun (MF.act x a) = MG.act (toFun x) a
  map_eps : ∀ x, toFun (MF.eps x) = MG.eps (toFun x)
  map_d : ∀ x, toFun (MF.d x) = MG.d (toFun x)

/-- A DG-homotopy equivalence between right DG-modules `MF` and `MG` over `A`. -/
structure HomotopyEquiv {R F G : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MG : RightDGMod A G) where
  toHom : DGModHom MF MG
  invHom : DGModHom MG MF
  hF : F → F
  hF_zero : hF MF.zero = MF.zero
  hF_add : ∀ x y, hF (MF.add x y) = MF.add (hF x) (hF y)
  hF_act : ∀ x a, hF (MF.act x a) = MF.act (hF x) a
  hF_eps : ∀ x, hF (MF.eps x) = MF.neg (MF.eps (hF x))
  hF_eq : ∀ x, MF.add (invHom.toFun (toHom.toFun x)) (MF.neg x) =
               MF.add (MF.d (hF x)) (hF (MF.d x))
  hG : G → G
  hG_zero : hG MG.zero = MG.zero
  hG_add : ∀ y z, hG (MG.add y z) = MG.add (hG y) (hG z)
  hG_act : ∀ y a, hG (MG.act y a) = MG.act (hG y) a
  hG_eps : ∀ y, hG (MG.eps y) = MG.neg (MG.eps (hG y))
  hG_eq : ∀ y, MG.add (toHom.toFun (invHom.toFun y)) (MG.neg y) =
               MG.add (MG.d (hG y)) (hG (MG.d y))

/-- The free right DG-module `A` over itself. -/
def freeRightDGMod {R : Type} (A : DGAlgebra R) : RightDGMod A R where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_left_neg := A.add_left_neg
  d := A.d
  d_zero := A.d_zero
  d_add := A.d_add
  d_comp := A.d_comp
  act := A.mul
  eps := A.eps
  act_one := A.mul_one
  act_mul := fun x a b => (A.mul_assoc x a b).symm
  act_add_left := A.add_mul
  act_add_right := A.mul_add
  eps_zero := A.eps_zero
  eps_add := A.eps_add
  eps_act := A.eps_mul
  eps_invol := A.eps_invol
  d_eps := A.d_eps
  d_act := A.d_mul

/-- Equivalence relation defining the DG-tensor product `F ⊗_A M` as a quotient of
formal sums `List (F × M)` modulo bilinearity and `A`-balancedness. -/
inductive TensorRel {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) :
    List (F × M) → List (F × M) → Prop
  | refl (L) : TensorRel MF MM L L
  | symm {L₁ L₂} : TensorRel MF MM L₁ L₂ → TensorRel MF MM L₂ L₁
  | trans {L₁ L₂ L₃} : TensorRel MF MM L₁ L₂ → TensorRel MF MM L₂ L₃ → TensorRel MF MM L₁ L₃
  | cong_append {L₁ L₁' L₂ L₂'} :
      TensorRel MF MM L₁ L₁' → TensorRel MF MM L₂ L₂' → TensorRel MF MM (L₁ ++ L₂) (L₁' ++ L₂')
  | comm (L₁ L₂) : TensorRel MF MM (L₁ ++ L₂) (L₂ ++ L₁)
  | zero_left (m) : TensorRel MF MM [(MF.zero, m)] []
  | zero_right (x) : TensorRel MF MM [(x, MM.zero)] []
  | add_left (x₁ x₂ m) : TensorRel MF MM [(MF.add x₁ x₂, m)] [(x₁, m), (x₂, m)]
  | add_right (x m₁ m₂) : TensorRel MF MM [(x, MM.add m₁ m₂)] [(x, m₁), (x, m₂)]
  | bal (x a m) : TensorRel MF MM [(MF.act x a, m)] [(x, MM.act a m)]

/-- Raw Koszul differential on formal sums `List (F × M)`:
`d(x ⊗ m) = d_F(x) ⊗ m + eps_F(x) ⊗ d_M(m)`. -/
def rawTensorD {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M)
    (L : List (F × M)) : List (F × M) :=
  L.flatMap (fun p => [(MF.d p.1, p.2), (MF.eps p.1, MM.d p.2)])

/-- Acyclicity of the DG-tensor product `F ⊗_A M`: every cycle in `F ⊗_A M` is a
boundary under the Koszul differential. -/
def IsTensorAcyclic {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) : Prop :=
  ∀ L : List (F × M),
    Quot.mk (TensorRel MF MM) (rawTensorD MF MM L) = Quot.mk (TensorRel MF MM) [] →
    ∃ K : List (F × M),
      Quot.mk (TensorRel MF MM) (rawTensorD MF MM K) = Quot.mk (TensorRel MF MM) L

/-- A right DG-module `MF` over `A` is homotopy flat (h-flat) if `MF ⊗_A MM` is
acyclic for every acyclic left DG-module `MM` over `A`. -/
def IsHFlat {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) : Prop :=
  ∀ (M : Type) (MM : LeftDGMod A M), IsAcyclic MM.toChainComplex → IsTensorAcyclic MF MM

/-- A sequential directed system `F₀ → F₁ → F₂ → ⋯` of right DG-modules over `A`. -/
structure SeqDGSystem {R : Type} (A : DGAlgebra R) where
  carrier : Nat → Type
  mod : ∀ n : Nat, RightDGMod A (carrier n)
  step : ∀ n : Nat, DGModHom (mod n) (mod (n + 1))

/-- An element at a given stage of a sequential directed system. -/
structure SeqElem {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) where
  level : Nat
  val : S.carrier level

/-- Equivalence relation defining the sequential colimit `colim_n F_n` on formal sums
of stage elements. -/
inductive SeqColimRel {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    List (SeqElem S) → List (SeqElem S) → Prop
  | refl (L) : SeqColimRel S L L
  | symm {L₁ L₂} : SeqColimRel S L₁ L₂ → SeqColimRel S L₂ L₁
  | trans {L₁ L₂ L₃} : SeqColimRel S L₁ L₂ → SeqColimRel S L₂ L₃ → SeqColimRel S L₁ L₃
  | cong_append {L₁ L₁' L₂ L₂'} :
      SeqColimRel S L₁ L₁' → SeqColimRel S L₂ L₂' → SeqColimRel S (L₁ ++ L₂) (L₁' ++ L₂')
  | comm (L₁ L₂) : SeqColimRel S (L₁ ++ L₂) (L₂ ++ L₁)
  | zero_at (n) : SeqColimRel S [⟨n, (S.mod n).zero⟩] []
  | add_at (n x y) : SeqColimRel S [⟨n, (S.mod n).add x y⟩] [⟨n, x⟩, ⟨n, y⟩]
  | step_at (n x) : SeqColimRel S [⟨n, x⟩] [⟨n + 1, (S.step n).toFun x⟩]

/-- The ring `ℤ` viewed as a DG-algebra concentrated in degree 0 (`d = 0`, `eps = id`). -/
def intDGAlgebra : DGAlgebra Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  d := fun _ => 0
  d_zero := rfl
  d_add := fun _ _ => rfl
  d_comp := fun _ => rfl
  one := 1
  mul := (· * ·)
  eps := id
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  eps_zero := rfl
  eps_add := fun _ _ => rfl
  eps_one := rfl
  eps_mul := fun _ _ => rfl
  eps_invol := fun _ => rfl
  d_one := rfl
  d_eps := fun _ => rfl
  d_mul := fun _ _ => by simp

/-- The right `ℤ`-DG-module `ℤ/2ℤ` concentrated in degree 0 (`d = 0`, `eps = id`). -/
def zmod2RightDGMod : RightDGMod intDGAlgebra Bool where
  zero := false
  add := xor
  neg := id
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  zero_add := fun x => by cases x <;> rfl
  add_left_neg := fun x => by cases x <;> rfl
  d := fun _ => false
  d_zero := rfl
  d_add := fun _ _ => rfl
  d_comp := fun _ => rfl
  act := fun x a => if a % 2 = 0 then false else x
  eps := id
  act_one := fun x => by cases x <;> rfl
  act_mul := fun x a b => by
    dsimp only [intDGAlgebra]
    have hmul : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmul, ha, hb]
  act_add_left := fun x y a => by
    by_cases ha : a % 2 = 0 <;> simp [ha]
  act_add_right := fun x a b => by
    dsimp only [intDGAlgebra]
    have hadd : (a + b) % 2 = ((a % 2) + (b % 2)) % 2 := Int.add_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases x <;> simp [hadd, ha, hb]
  eps_zero := rfl
  eps_add := fun _ _ => rfl
  eps_act := fun _ _ => rfl
  eps_invol := fun _ => rfl
  d_eps := fun _ => rfl
  d_act := fun _ a => by dsimp only [intDGAlgebra]; by_cases ha : a % 2 = 0 <;> simp [ha]

/--
Main theorem for MO 40036 (Homotopy Flat DG-Modules):
Over any associative DG-algebra `A`:
1. The free right DG-module `A` is h-flat.
2. Closure under shift `F[1]` (`d_{F[1]} = -d_F`, `eps_{F[1]} = -eps_F`, unchanged addition/action).
3. Closure under mapping cone `Cone(f)` on `F × G` (`d(x, y) = (-d_F x, f x + d_G y)`,
   `eps(x, y) = (-eps_F x, eps_G y)`, componentwise addition and `A`-action).
4. Closure under DG-homotopy equivalence `F ≃ G`.
5. Closure under sequential directed colimits `colim_n F_n` on `Quot (SeqColimRel S)`.
6. Non-triviality: over `ℤ` (as a DG-algebra in degree 0), `ℤ/2ℤ` is not h-flat.
-/
theorem main :
    (∀ (R : Type) (A : DGAlgebra R), IsHFlat (freeRightDGMod A)) ∧
    (∀ (R F : Type) (A : DGAlgebra R) (MF : RightDGMod A F),
      IsHFlat MF →
      ∃ MS : RightDGMod A F,
        MS.zero = MF.zero ∧
        (∀ x y, MS.add x y = MF.add x y) ∧
        (∀ x, MS.d x = MF.neg (MF.d x)) ∧
        (∀ x, MS.eps x = MF.neg (MF.eps x)) ∧
        (∀ x a, MS.act x a = MF.act x a) ∧
        IsHFlat MS) ∧
    (∀ (R F G : Type) (A : DGAlgebra R) (MF : RightDGMod A F) (MG : RightDGMod A G)
      (f : DGModHom MF MG),
      IsHFlat MF → IsHFlat MG →
      ∃ MC : RightDGMod A (F × G),
        MC.zero = (MF.zero, MG.zero) ∧
        (∀ p q, MC.add p q = (MF.add p.1 q.1, MG.add p.2 q.2)) ∧
        (∀ p, MC.d p = (MF.neg (MF.d p.1), MG.add (f.toFun p.1) (MG.d p.2))) ∧
        (∀ p, MC.eps p = (MF.neg (MF.eps p.1), MG.eps p.2)) ∧
        (∀ p a, MC.act p a = (MF.act p.1 a, MG.act p.2 a)) ∧
        IsHFlat MC) ∧
    (∀ (R F G : Type) (A : DGAlgebra R) (MF : RightDGMod A F) (MG : RightDGMod A G),
      HomotopyEquiv MF MG → IsHFlat MF → IsHFlat MG) ∧
    (∀ (R : Type) (A : DGAlgebra R) (S : SeqDGSystem A),
      (∀ n, IsHFlat (S.mod n)) →
      ∃ ML : RightDGMod A (Quot (SeqColimRel S)),
        ML.zero = Quot.mk (SeqColimRel S) [] ∧
        (∀ L₁ L₂, ML.add (Quot.mk (SeqColimRel S) L₁) (Quot.mk (SeqColimRel S) L₂) =
                  Quot.mk (SeqColimRel S) (L₁ ++ L₂)) ∧
        (∀ n x, ML.d (Quot.mk (SeqColimRel S) [⟨n, x⟩]) =
                Quot.mk (SeqColimRel S) [⟨n, (S.mod n).d x⟩]) ∧
        (∀ n x, ML.eps (Quot.mk (SeqColimRel S) [⟨n, x⟩]) =
                Quot.mk (SeqColimRel S) [⟨n, (S.mod n).eps x⟩]) ∧
        (∀ n x a, ML.act (Quot.mk (SeqColimRel S) [⟨n, x⟩]) a =
                  Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act x a⟩]) ∧
        IsHFlat ML) ∧
    ¬ IsHFlat zmod2RightDGMod := by
  sorry

end OMA.S_mo_40036
