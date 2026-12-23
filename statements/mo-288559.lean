import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-288559: Hodge Class on the Moduli Stack vs. Coarse Moduli Space

Formalizes the descent principle explaining how line bundles defined on a
Deligne-Mumford moduli stack (such as the Hodge class on M_g or M_{1,1})
descend as Q-line bundles to the coarse moduli space and control pluri-Hodge
linear systems on the coarse space.
-/

namespace OMA.S_mo_288559

/-- An additive abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_comm : ∀ a b : carrier, add a b = add b a
  neg_add_cancel : ∀ a : carrier, add (neg a) a = zero

/-- Natural-number scalar multiplication (tensor power in a Picard group). -/
def nsmul (G : AbGroup) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add x (nsmul G n x)

/-- A homomorphism between additive abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.carrier → H.carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ x y : G.carrier, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- An explicit bijection between two types. -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b

/-- Picard-group and stabilizer-character data of a coarse moduli morphism c : M_stack -> M. -/
structure CoarseModuliPic where
  PicM : AbGroup
  PicStack : AbGroup
  pullback : AbHom PicM PicStack
  pullback_injective : ∀ x y : PicM.carrier, pullback.toFun x = pullback.toFun y → x = y
  Point : Type
  StabChar : Point → AbGroup
  charMap : ∀ x : Point, AbHom PicStack (StabChar x)
  descent_iff : ∀ L : PicStack.carrier,
    (∃ L_M : PicM.carrier, pullback.toFun L_M = L) ↔
      (∀ x : Point, (charMap x).toFun L = (StabChar x).zero)

/-- Uniform positive exponent bound on all stabilizer character groups. -/
def HasUniformStabBound (C : CoarseModuliPic) (N : Nat) : Prop :=
  0 < N ∧ ∀ (x : C.Point) (χ : (C.StabChar x).carrier), nsmul (C.StabChar x) N χ = (C.StabChar x).zero

/-- An additive homomorphism induces an isomorphism after tensoring with Q. -/
def IsRationalIso {G H : AbGroup} (f : AbHom G H) : Prop :=
  (∀ a : G.carrier, f.toFun a = H.zero → ∃ n : Nat, 0 < n ∧ nsmul G n a = G.zero) ∧
  (∀ b : H.carrier, ∃ n : Nat, 0 < n ∧ ∃ a : G.carrier, f.toFun a = nsmul H n b)

/-- Global-section functors satisfying the projection formula H^0(M, L) ≃ H^0(M_stack, c* L). -/
structure GlobalSectionsData (C : CoarseModuliPic) where
  H0M : C.PicM.carrier → Type
  H0Stack : C.PicStack.carrier → Type
  secPullback : ∀ L : C.PicM.carrier, Bijection (H0M L) (H0Stack (C.pullback.toFun L))

/-- Trivial additive abelian group, modeling Pic(M_{1,1}) = Pic(A^1) = 0. -/
def trivialAbGroup : AbGroup where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl

/-- Cyclic additive abelian group Z/mZ for m > 0. -/
def cyclicAbGroup (m : Nat) (hm : 0 < m) : AbGroup where
  carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    change (0 + a.val) % m = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext
    change (a.val + 0) % m = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply Fin.ext
    change (a.val + b.val) % m = (b.val + a.val) % m
    rw [Nat.add_comm]
  neg_add_cancel a := by
    apply Fin.ext
    change ((m - a.val) % m + a.val) % m = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Coarse moduli Picard model for M_{1,1} -> A^1 with elliptic stabilizers of orders 4 and 6. -/
def m11Pic : CoarseModuliPic where
  PicM := trivialAbGroup
  PicStack := cyclicAbGroup 12 (by decide)
  pullback :=
    { toFun := fun _ => ⟨0, by decide⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  pullback_injective := fun _ _ _ => rfl
  Point := Bool
  StabChar := fun b => if b then cyclicAbGroup 4 (by decide) else cyclicAbGroup 6 (by decide)
  charMap := fun b =>
    match b with
    | true =>
      { toFun := fun x => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
        map_zero := rfl
        map_add := fun x y => by
          apply Fin.ext
          change (x.val + y.val) % 12 % 4 = (x.val % 4 + y.val % 4) % 4
          have h12 : (x.val + y.val) % 12 % 4 = (x.val + y.val) % 4 :=
            Nat.mod_mod_of_dvd (x.val + y.val) ⟨3, rfl⟩
          rw [h12, Nat.add_mod] }
    | false =>
      { toFun := fun x => ⟨x.val % 6, Nat.mod_lt _ (by decide)⟩
        map_zero := rfl
        map_add := fun x y => by
          apply Fin.ext
          change (x.val + y.val) % 12 % 6 = (x.val % 6 + y.val % 6) % 6
          have h12 : (x.val + y.val) % 12 % 6 = (x.val + y.val) % 6 :=
            Nat.mod_mod_of_dvd (x.val + y.val) ⟨2, rfl⟩
          rw [h12, Nat.add_mod] }
  descent_iff := fun L => by
    constructor
    · rintro ⟨_, hL⟩ b
      subst hL
      cases b <;> rfl
    · intro h
      have h4 : L.val % 4 = 0 := congrArg Fin.val (h true)
      have h6 : L.val % 6 = 0 := congrArg Fin.val (h false)
      refine ⟨PUnit.unit, ?_⟩
      apply Fin.ext
      change 0 = L.val
      have hlt : L.val < 12 := L.isLt
      omega

/-- The Hodge class lambda generating Pic(M_{1,1}) = Z/12Z. -/
def hodgeClassM11 : m11Pic.PicStack.carrier := ⟨1, by decide⟩

theorem main :
    (∀ (C : CoarseModuliPic) (N : Nat), HasUniformStabBound C N →
      ∀ L : C.PicStack.carrier,
        ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
          ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M) ∧
    (∀ (C : CoarseModuliPic) (N : Nat), HasUniformStabBound C N →
      IsRationalIso C.pullback ∧
      ∀ (L₁ L₂ : C.PicM.carrier) (M₁ M₂ : C.PicStack.carrier),
        C.pullback.toFun L₁ = nsmul C.PicStack N M₁ →
        C.pullback.toFun L₂ = nsmul C.PicStack N M₂ →
        C.pullback.toFun (C.PicM.add L₁ L₂) = nsmul C.PicStack N (C.PicStack.add M₁ M₂)) ∧
    ((∀ k : Nat, 0 < k → k < 12 →
        ¬ ∃ L_M : m11Pic.PicM.carrier,
          m11Pic.pullback.toFun L_M = nsmul m11Pic.PicStack k hodgeClassM11) ∧
      (∃ L_M : m11Pic.PicM.carrier,
        m11Pic.pullback.toFun L_M = nsmul m11Pic.PicStack 12 hodgeClassM11) ∧
      IsRationalIso m11Pic.pullback) ∧
    (∀ (C : CoarseModuliPic) (S : GlobalSectionsData C) (N : Nat)
        (L_M : C.PicM.carrier) (L : C.PicStack.carrier),
      C.pullback.toFun L_M = nsmul C.PicStack N L →
      ∀ k : Nat,
        C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L ∧
        Nonempty (Bijection (S.H0M (nsmul C.PicM k L_M)) (S.H0Stack (nsmul C.PicStack (k * N) L)))) := by
  sorry

end OMA.S_mo_288559
