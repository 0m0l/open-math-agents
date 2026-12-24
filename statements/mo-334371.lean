import Mathlib.Init

/-!
# MathOverflow 334371: Different Algebra Structures on THH(F_p)

Formalization of the Nikolaus-Scholze distinction among the three Z_p-algebra structures
on topological Hochschild homology THH(F_p) ~ tau_{>=0}(Z_p^{tC_p}):
  1. f_1 : Z_p -> F_p -> THH(F_p) (canonical F_p-linear map, formal E_1-Z_p-algebra),
  2. f_2 : Z_p -> tau_{>=0}(Z_p^{tC_p}) (canonical map into the Tate construction,
     modeling Z_p //_{E_1} p = (T_Z(e), de = p) with nonzero E_1-obstruction [e^2] = u != 0),
  3. f_3 : Z_p -> tau_{>=0}(Z_p^{tC_p}) (Tate-valued Frobenius / cyclotomic TC map,
     which is S^1-equivariant and lifts to pi_0(TC^-(F_p)) = Z_p, yet sends p |-> p^p
     so its E_1-obstruction [(p^{p-1} e)^2] = p^{2p-2} u = 0 vanishes in H_2).

All constructions are completely first-principles and constructive (only Mathlib.Init).
-/

namespace OMA.S_mo_334371

/-! ### Section 1: Primality predicate -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-! ### Section 2: Connective associative dg-algebras (E_1-Z-algebras) -/

structure DGA where
  Carrier : Nat → Type
  zero : ∀ n : Nat, Carrier n
  add : ∀ n : Nat, Carrier n → Carrier n → Carrier n
  neg : ∀ n : Nat, Carrier n → Carrier n
  one : Carrier 0
  mul : ∀ (m n : Nat), Carrier m → Carrier n → Carrier (m + n)
  diff : ∀ n : Nat, Carrier (n + 1) → Carrier n
  add_assoc : ∀ (n : Nat) (x y z : Carrier n),
    add n (add n x y) z = add n x (add n y z)
  add_comm : ∀ (n : Nat) (x y : Carrier n),
    add n x y = add n y x
  zero_add : ∀ (n : Nat) (x : Carrier n),
    add n (zero n) x = x
  add_left_neg : ∀ (n : Nat) (x : Carrier n),
    add n (neg n x) x = zero n
  mul_add_left : ∀ (m n : Nat) (x : Carrier m) (y z : Carrier n),
    mul m n x (add n y z) = add (m + n) (mul m n x y) (mul m n x z)
  mul_add_right : ∀ (m n : Nat) (x y : Carrier m) (z : Carrier n),
    mul m n (add m x y) z = add (m + n) (mul m n x z) (mul m n y z)
  mul_zero_left : ∀ (m n : Nat) (y : Carrier n),
    mul m n (zero m) y = zero (m + n)
  mul_zero_right : ∀ (m n : Nat) (x : Carrier m),
    mul m n x (zero n) = zero (m + n)
  one_mul : ∀ (n : Nat) (x : Carrier n),
    (Nat.zero_add n) ▸ mul 0 n one x = x
  mul_one : ∀ (n : Nat) (x : Carrier n),
    mul n 0 x one = x
  diff_zero : ∀ (n : Nat), diff n (zero (n + 1)) = zero n
  diff_add : ∀ (n : Nat) (x y : Carrier (n + 1)),
    diff n (add (n + 1) x y) = add n (diff n x) (diff n y)
  diff_neg : ∀ (n : Nat) (x : Carrier (n + 1)),
    diff n (neg (n + 1) x) = neg n (diff n x)
  diff_diff : ∀ (n : Nat) (x : Carrier (n + 2)),
    diff n (diff (n + 1) x) = zero n
  diff_mul_zero_left : ∀ (n : Nat) (x : Carrier 0) (y : Carrier (n + 1)),
    diff (0 + n) (mul 0 (n + 1) x y) = mul 0 n x (diff n y)
  diff_mul_zero_right : ∀ (m : Nat) (x : Carrier (m + 1)) (y : Carrier 0),
    diff m (mul (m + 1) 0 x y) = mul m 0 (diff m x) y
  diff_mul_succ : ∀ (m n : Nat) (x : Carrier (m + 1)) (y : Carrier (n + 1)),
    diff ((m + 1) + n) (mul (m + 1) (n + 1) x y) =
      add ((m + 1) + n)
        ((Nat.succ_add m n).symm ▸ mul m (n + 1) (diff m x) y)
        (if (m + 1) % 2 = 0 then mul (m + 1) n x (diff n y)
         else neg ((m + 1) + n) (mul (m + 1) n x (diff n y)))

def dgaSub (A : DGA) (n : Nat) (x y : A.Carrier n) : A.Carrier n :=
  A.add n x (A.neg n y)

def dgaNatMul (A : DGA) (n : Nat) : Nat → A.Carrier n → A.Carrier n
  | 0, _ => A.zero n
  | k + 1, x => A.add n (dgaNatMul A n k x) x

def dgaNatUnit (A : DGA) (k : Nat) : A.Carrier 0 :=
  dgaNatMul A 0 k A.one

def IsCycle (A : DGA) : ∀ n : Nat, A.Carrier n → Prop
  | 0, _ => True
  | k + 1, x => A.diff k x = A.zero k

def IsBoundary (A : DGA) (n : Nat) (x : A.Carrier n) : Prop :=
  ∃ y : A.Carrier (n + 1), A.diff n y = x

def Homologous (A : DGA) (n : Nat) (x y : A.Carrier n) : Prop :=
  IsBoundary A n (dgaSub A n x y)

def HasVanishingH1 (A : DGA) : Prop :=
  ∀ z : A.Carrier 1, IsCycle A 1 z → IsBoundary A 1 z

structure DGAHom (A B : DGA) where
  toFun : ∀ n : Nat, A.Carrier n → B.Carrier n
  map_zero : ∀ n : Nat, toFun n (A.zero n) = B.zero n
  map_add : ∀ (n : Nat) (x y : A.Carrier n),
    toFun n (A.add n x y) = B.add n (toFun n x) (toFun n y)
  map_neg : ∀ (n : Nat) (x : A.Carrier n),
    toFun n (A.neg n x) = B.neg n (toFun n x)
  map_one : toFun 0 A.one = B.one
  map_mul : ∀ (m n : Nat) (x : A.Carrier m) (y : A.Carrier n),
    toFun (m + n) (A.mul m n x y) = B.mul m n (toFun m x) (toFun n y)
  map_diff : ∀ (n : Nat) (x : A.Carrier (n + 1)),
    toFun n (A.diff n x) = B.diff n (toFun (n + 1) x)

def IsQuasiIso {A B : DGA} (f : DGAHom A B) : Prop :=
  (∀ (n : Nat) (y : B.Carrier n), IsCycle B n y →
    ∃ x : A.Carrier n, IsCycle A n x ∧ Homologous B n (f.toFun n x) y) ∧
  (∀ (n : Nat) (x : A.Carrier n), IsCycle A n x →
    IsBoundary B n (f.toFun n x) → IsBoundary A n x)

inductive DGAZigZagEquiv : DGA → DGA → Prop where
  | refl (A : DGA) : DGAZigZagEquiv A A
  | fwd {A B C : DGA} (f : DGAHom A B) :
      IsQuasiIso f → HasVanishingH1 A → HasVanishingH1 B →
      DGAZigZagEquiv B C → DGAZigZagEquiv A C
  | bwd {A B C : DGA} (f : DGAHom B A) :
      IsQuasiIso f → HasVanishingH1 A → HasVanishingH1 B →
      DGAZigZagEquiv B C → DGAZigZagEquiv A C

/-! ### Section 3: The E_1-algebra obstruction class [e^2] in H_2 -/

def HasNonzeroModPSquare (A : DGA) (p : Nat) : Prop :=
  ∃ y : A.Carrier 1, A.diff 0 y = dgaNatUnit A p ∧ ¬ IsBoundary A 2 (A.mul 1 1 y y)

/-! ### Section 4: Concrete DGA models of THH(F_p) as Z_p-algebras -/

/-- Elements of the formal graded algebra F_p[u] (|u| = 2):
    degree 2k carries Fin p, degree 2k+1 carries only 0. -/
structure FormalElem (p n : Nat) where
  val : Fin p
  odd_zero : n % 2 = 1 → val.val = 0

def formalZero (p : Nat) (hp : 2 ≤ p) (n : Nat) : FormalElem p n where
  val := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp⟩
  odd_zero := fun _ => rfl

def dgaFormal (p : Nat) (hp : 2 ≤ p) : DGA where
  Carrier := FormalElem p
  zero := formalZero p hp
  add := fun n x y => {
    val := ⟨(x.val.val + y.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    odd_zero := fun h => by
      show (x.val.val + y.val.val) % p = 0
      rw [x.odd_zero h, y.odd_zero h]; simp
  }
  neg := fun n x => {
    val := ⟨(p - x.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    odd_zero := fun h => by
      show (p - x.val.val) % p = 0
      rw [x.odd_zero h, Nat.sub_zero, Nat.mod_self]
  }
  one := {
    val := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp⟩
    odd_zero := fun h => absurd h (by decide)
  }
  mul := fun m n x y => {
    val := ⟨(x.val.val * y.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    odd_zero := fun h => by
      show (x.val.val * y.val.val) % p = 0
      by_cases hm : m % 2 = 1
      · rw [x.odd_zero hm]; simp
      · have hn : n % 2 = 1 := by omega
        rw [y.odd_zero hn]; simp
  }
  diff := fun n _ => formalZero p hp n
  add_assoc := by
    intro n x y z
    cases x; cases y; cases z
    simp only [FormalElem.mk.injEq]
    apply Fin.ext
    show ((_ + _) % p + _) % p = (_ + (_ + _) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro n x y
    cases x; cases y
    simp only [FormalElem.mk.injEq]
    apply Fin.ext
    show (_ + _) % p = (_ + _) % p
    rw [Nat.add_comm]
  zero_add := by
    intro n x
    cases x with | mk v hz =>
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext
    show (0 + v.val) % p = v.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt v.isLt]
  add_left_neg := by
    intro n x
    cases x with | mk v hz =>
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext
    show ((p - v.val) % p + v.val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt v.isLt), Nat.mod_self]
  mul_add_left := by
    intro m n x y z
    cases x; cases y; cases z
    simp only [FormalElem.mk.injEq]
    apply Fin.ext
    show (_ * ((_ + _) % p)) % p = ((_ * _) % p + (_ * _) % p) % p
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  mul_add_right := by
    intro m n x y z
    cases x; cases y; cases z
    simp only [FormalElem.mk.injEq]
    apply Fin.ext
    show (((_ + _) % p) * _) % p = ((_ * _) % p + (_ * _) % p) % p
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]
  mul_zero_left := by
    intro m n y
    cases y
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  mul_zero_right := by
    intro m n x
    cases x
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  one_mul := by
    intro n x
    have hcast : ∀ (k : Nat) (h : k = n) (u : FormalElem p k),
        (h ▸ u : FormalElem p n).val = u.val := by
      intro k h u; cases h; rfl
    have hext : ∀ (a b : FormalElem p n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    apply hext
    rw [hcast]
    apply Fin.ext
    show (1 * x.val.val) % p = x.val.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt x.val.isLt]
  mul_one := by
    intro n x
    cases x with | mk v hz =>
    simp only [FormalElem.mk.injEq]
    apply Fin.ext
    show (v.val * 1) % p = v.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt v.isLt]
  diff_zero := fun _ => rfl
  diff_add := by
    intro n _ _
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  diff_neg := by
    intro n _
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  diff_diff := fun _ _ => rfl
  diff_mul_zero_left := by
    intro n _ _
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  diff_mul_zero_right := by
    intro m _ _
    simp only [formalZero, FormalElem.mk.injEq]
    apply Fin.ext; simp
  diff_mul_succ := by
    intro m n _ _
    have hcast : ∀ (k : Nat) (h : k = (m + 1) + n) (u : FormalElem p k),
        (h ▸ u : FormalElem p ((m + 1) + n)).val = u.val := by
      intro k h u; cases h; rfl
    by_cases hm : (m + 1) % 2 = 0
    · simp only [hm, ↓reduceIte, formalZero, FormalElem.mk.injEq]
      apply Fin.ext
      show 0 = ((_ : FormalElem p ((m + 1) + n)).val.val + (0 : Nat)) % p
      rw [hcast]; simp
    · simp only [hm, ↓reduceIte, formalZero, FormalElem.mk.injEq]
      apply Fin.ext
      show 0 = ((_ : FormalElem p ((m + 1) + n)).val.val + ((p - 0) % p)) % p
      rw [hcast]; simp

/-- The universal E_1-Z-algebra Z //_{E_1} p = (T_Z(e), de = p) modeling
    tau_{>=0}(Z_p^{tC_p}) with its canonical Z_p-algebra structure. -/
def killPDiff (p : Nat) (n : Nat) (a : Int) : Int :=
  if (n + 1) % 2 = 1 then (p : Int) * a else 0

def dgaKillP (p : Nat) : DGA where
  Carrier := fun _ => Int
  zero := fun _ => 0
  add := fun _ a b => a + b
  neg := fun _ a => -a
  one := 1
  mul := fun _ _ a b => a * b
  diff := killPDiff p
  add_assoc := fun _ a b c => Int.add_assoc a b c
  add_comm := fun _ a b => Int.add_comm a b
  zero_add := fun _ a => Int.zero_add a
  add_left_neg := fun _ a => Int.add_left_neg a
  mul_add_left := fun _ _ x y z => Int.mul_add x y z
  mul_add_right := fun _ _ x y z => Int.add_mul x y z
  mul_zero_left := fun _ _ y => Int.zero_mul y
  mul_zero_right := fun _ _ x => Int.mul_zero x
  one_mul := by
    intro n x
    have hcast : ∀ {a b : Nat} (h : a = b) (v : Int), @Eq.rec Nat a (fun _ _ => Int) v b h = v := fun h v => by cases h; rfl
    rw [hcast]
    exact Int.one_mul x
  mul_one := fun _ x => Int.mul_one x
  diff_zero := by
    intro n
    unfold killPDiff
    split <;> simp
  diff_add := by
    intro n x y
    unfold killPDiff
    split
    · exact Int.mul_add (p : Int) x y
    · rfl
  diff_neg := by
    intro n x
    unfold killPDiff
    split
    · exact Int.mul_neg (p : Int) x
    · rfl
  diff_diff := by
    intro n x
    unfold killPDiff
    by_cases h : (n + 2) % 2 = 1
    · have h1 : ¬ ((n + 1) % 2 = 1) := by omega
      simp [h1]
    · simp [h]
  diff_mul_zero_left := by
    intro n x y
    unfold killPDiff
    have hmod : (0 + n + 1) % 2 = (n + 1) % 2 := by omega
    rw [hmod]
    split
    · rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc]
    · simp
  diff_mul_zero_right := by
    intro m x y
    unfold killPDiff
    split
    · exact (Int.mul_assoc (p : Int) x y).symm
    · simp
  diff_mul_succ := by
    intro m n x y
    have hcast : ∀ {a b : Nat} (h : a = b) (v : Int), @Eq.rec Nat a (fun _ _ => Int) v b h = v := fun h v => by cases h; rfl
    rw [hcast]
    unfold killPDiff
    by_cases hm : (m + 1) % 2 = 0 <;> by_cases hn : (n + 1) % 2 = 1
    · have hmn : ((m + 1) + n + 1) % 2 = 1 := by omega
      simp [hm, hn, hmn]
      rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc]
    · have hmn : ¬ (((m + 1) + n + 1) % 2 = 1) := by omega
      simp [hm, hn, hmn]
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hmn : ¬ (((m + 1) + n + 1) % 2 = 1) := by omega
      simp [hm1, hn, hmn]
      rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm x (p : Int), Int.mul_assoc, Int.add_right_neg]
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hmn : ((m + 1) + n + 1) % 2 = 1 := by omega
      simp [hm1, hn, hmn]
      exact (Int.mul_assoc (p : Int) x y).symm

/-- The discrete ring F_p concentrated in degree 0 as a DGA. -/
structure FpElem (p n : Nat) where
  val : Fin p
  pos_zero : n ≠ 0 → val.val = 0

def fpZero (p : Nat) (hp : 2 ≤ p) (n : Nat) : FpElem p n where
  val := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp⟩
  pos_zero := fun _ => rfl

def dgaFp (p : Nat) (hp : 2 ≤ p) : DGA where
  Carrier := FpElem p
  zero := fpZero p hp
  add := fun n x y => {
    val := ⟨(x.val.val + y.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    pos_zero := fun h => by
      show (x.val.val + y.val.val) % p = 0
      rw [x.pos_zero h, y.pos_zero h]; simp
  }
  neg := fun n x => {
    val := ⟨(p - x.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    pos_zero := fun h => by
      show (p - x.val.val) % p = 0
      rw [x.pos_zero h, Nat.sub_zero, Nat.mod_self]
  }
  one := {
    val := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp⟩
    pos_zero := fun h => absurd rfl h
  }
  mul := fun m n x y => {
    val := ⟨(x.val.val * y.val.val) % p,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    pos_zero := fun h => by
      show (x.val.val * y.val.val) % p = 0
      by_cases hm : m = 0
      · have hn : n ≠ 0 := by omega
        rw [y.pos_zero hn]; simp
      · rw [x.pos_zero hm]; simp
  }
  diff := fun n _ => fpZero p hp n
  add_assoc := by
    intro n x y z
    cases x; cases y; cases z
    simp only [FpElem.mk.injEq]
    apply Fin.ext
    show ((_ + _) % p + _) % p = (_ + (_ + _) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro n x y
    cases x; cases y
    simp only [FpElem.mk.injEq]
    apply Fin.ext
    show (_ + _) % p = (_ + _) % p
    rw [Nat.add_comm]
  zero_add := by
    intro n x
    cases x with | mk v hz =>
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext
    show (0 + v.val) % p = v.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt v.isLt]
  add_left_neg := by
    intro n x
    cases x with | mk v hz =>
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext
    show ((p - v.val) % p + v.val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt v.isLt), Nat.mod_self]
  mul_add_left := by
    intro m n x y z
    cases x; cases y; cases z
    simp only [FpElem.mk.injEq]
    apply Fin.ext
    show (_ * ((_ + _) % p)) % p = ((_ * _) % p + (_ * _) % p) % p
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  mul_add_right := by
    intro m n x y z
    cases x; cases y; cases z
    simp only [FpElem.mk.injEq]
    apply Fin.ext
    show (((_ + _) % p) * _) % p = ((_ * _) % p + (_ * _) % p) % p
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]
  mul_zero_left := by
    intro m n y
    cases y
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  mul_zero_right := by
    intro m n x
    cases x
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  one_mul := by
    intro n x
    have hcast : ∀ (k : Nat) (h : k = n) (u : FpElem p k),
        (h ▸ u : FpElem p n).val = u.val := by
      intro k h u; cases h; rfl
    have hext : ∀ (a b : FpElem p n), a.val = b.val → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    apply hext
    rw [hcast]
    apply Fin.ext
    show (1 * x.val.val) % p = x.val.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt x.val.isLt]
  mul_one := by
    intro n x
    cases x with | mk v hz =>
    simp only [FpElem.mk.injEq]
    apply Fin.ext
    show (v.val * 1) % p = v.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt v.isLt]
  diff_zero := fun _ => rfl
  diff_add := by
    intro n _ _
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  diff_neg := by
    intro n _
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  diff_diff := fun _ _ => rfl
  diff_mul_zero_left := by
    intro n _ _
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  diff_mul_zero_right := by
    intro m _ _
    simp only [fpZero, FpElem.mk.injEq]
    apply Fin.ext; simp
  diff_mul_succ := by
    intro m n _ _
    have hcast : ∀ (k : Nat) (h : k = (m + 1) + n) (u : FpElem p k),
        (h ▸ u : FpElem p ((m + 1) + n)).val = u.val := by
      intro k h u; cases h; rfl
    by_cases hm : (m + 1) % 2 = 0
    · simp only [hm, ↓reduceIte, fpZero, FpElem.mk.injEq]
      apply Fin.ext
      show 0 = ((_ : FpElem p ((m + 1) + n)).val.val + (0 : Nat)) % p
      rw [hcast]; simp
    · simp only [hm, ↓reduceIte, fpZero, FpElem.mk.injEq]
      apply Fin.ext
      show 0 = ((_ : FpElem p ((m + 1) + n)).val.val + ((p - 0) % p)) % p
      rw [hcast]; simp

/-! ### Section 5: Constructive p-adic integers Z_p and S^1-equivariance obstruction -/

structure RingObj where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def ringNatCast (A : RingObj) : Nat → A.R
  | 0 => A.zero
  | k + 1 => A.add (ringNatCast A k) A.one

structure RingHom (A B : RingObj) where
  toFun : A.R → B.R
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

/-- Constructive p-adic integers Z_p = lim_{n} Z / p^{n+1} Z. -/
structure PadicInt (p : Nat) where
  coeff : ∀ n : Nat, Fin (p ^ (n + 1))
  compat : ∀ n : Nat, (coeff (n + 1)).val % (p ^ (n + 1)) = (coeff n).val

def padicRing (p : Nat) (hp : 2 ≤ p) : RingObj where
  R := PadicInt p
  zero := {
    coeff := fun n => ⟨0, Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    compat := fun n => Nat.zero_mod (p ^ (n + 1))
  }
  one := {
    coeff := fun n =>
      ⟨1 % (p ^ (n + 1)), Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show (1 % p ^ (n + 2)) % p ^ (n + 1) = 1 % p ^ (n + 1)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      exact Nat.mod_mod_of_dvd 1 hdvd
  }
  add := fun x y => {
    coeff := fun n =>
      ⟨((x.coeff n).val + (y.coeff n).val) % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show (((x.coeff (n + 1)).val + (y.coeff (n + 1)).val) % p ^ (n + 2)) % p ^ (n + 1) =
        ((x.coeff n).val + (y.coeff n).val) % p ^ (n + 1)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, x.compat n, y.compat n]
  }
  neg := fun x => {
    coeff := fun n =>
      ⟨(p ^ (n + 1) - (x.coeff n).val) % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show ((p ^ (n + 2) - (x.coeff (n + 1)).val) % p ^ (n + 2)) % p ^ (n + 1) =
        (p ^ (n + 1) - (x.coeff n).val) % p ^ (n + 1)
      have hpos : 0 < p ^ (n + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      let M := p ^ (n + 1)
      let A := (x.coeff (n + 1)).val
      let B := (x.coeff n).val
      change (p ^ (n + 2) - A) % M = (M - B) % M
      have hA_lt : A < M * p := by
        show (x.coeff (n + 1)).val < p ^ (n + 1) * p
        rw [← Nat.pow_succ]; exact (x.coeff (n + 1)).isLt
      have hB_lt : B < M := (x.coeff n).isLt
      have hAB : A % M = B := x.compat n
      have hq_lt : A / M < p := by
        rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact hA_lt
      have hA_eq : M * (A / M) + B = A := by
        rw [← hAB]; exact Nat.div_add_mod A M
      have hpow : p ^ (n + 2) = M * p := Nat.pow_succ p (n + 1)
      have hsum : (p ^ (n + 2) - A) + B = M * (p - A / M) := by
        rw [hpow, Nat.mul_sub_left_distrib]
        have hle1 : M * (A / M) ≤ M * p := Nat.mul_le_mul_left M (Nat.le_of_lt hq_lt)
        omega
      by_cases hB0 : B = 0
      · rw [hB0, Nat.sub_zero, Nat.mod_self]
        rw [hB0, Nat.add_zero] at hsum
        rw [hsum, Nat.mul_mod_right]
      · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
        have hlt : M - B < M := Nat.sub_lt hpos hBpos
        rw [Nat.mod_eq_of_lt hlt]
        have hdiff : p ^ (n + 2) - A = M * (p - A / M - 1) + (M - B) := by
          have h1 : 1 ≤ p - A / M := by omega
          have hmul1 : M * (p - A / M) = M * (p - A / M - 1) + M := by
            conv => lhs; rw [show p - A / M = (p - A / M - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  }
  mul := fun x y => {
    coeff := fun n =>
      ⟨((x.coeff n).val * (y.coeff n).val) % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show (((x.coeff (n + 1)).val * (y.coeff (n + 1)).val) % p ^ (n + 2)) % p ^ (n + 1) =
        ((x.coeff n).val * (y.coeff n).val) % p ^ (n + 1)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, x.compat n, y.compat n]
  }
  add_assoc := by
    intro a b c; cases a; cases b; cases c
    congr; funext n; apply Fin.ext
    show (((_ + _) % _) + _) % _ = (_ + ((_ + _) % _)) % _
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro a b; cases a; cases b
    congr; funext n; apply Fin.ext
    show (_ + _) % _ = (_ + _) % _
    rw [Nat.add_comm]
  zero_add := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show (0 + (coeff n).val) % _ = (coeff n).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (coeff n).isLt]
  add_left_neg := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show ((p ^ (n + 1) - (coeff n).val) % p ^ (n + 1) + (coeff n).val) % p ^ (n + 1) = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (coeff n).isLt), Nat.mod_self]
  mul_assoc := by
    intro a b c; cases a; cases b; cases c
    congr; funext n; apply Fin.ext
    show (((_ * _) % _) * _) % _ = (_ * ((_ * _) % _)) % _
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show ((1 % p ^ (n + 1)) * (coeff n).val) % p ^ (n + 1) = (coeff n).val
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (coeff n).isLt]
  mul_one := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show ((coeff n).val * (1 % p ^ (n + 1))) % p ^ (n + 1) = (coeff n).val
    rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt (coeff n).isLt]
  left_distrib := by
    intro a b c; cases a; cases b; cases c
    congr; funext n; apply Fin.ext
    show (_ * ((_ + _) % _)) % _ = (((_ * _) % _) + ((_ * _) % _)) % _
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  right_distrib := by
    intro a b c; cases a; cases b; cases c
    congr; funext n; apply Fin.ext
    show (((_ + _) % _) * _) % _ = (((_ * _) % _) + ((_ * _) % _)) % _
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]

def fpRing (p : Nat) (hp : 2 ≤ p) : RingObj where
  R := Fin p
  zero := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp⟩
  one := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  neg := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  add_assoc := by
    intro a b c; apply Fin.ext
    show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro a b; apply Fin.ext
    show (a.val + b.val) % p = (b.val + a.val) % p
    rw [Nat.add_comm]
  zero_add := by
    intro a; apply Fin.ext
    show (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg := by
    intro a; apply Fin.ext
    show ((p - a.val) % p + a.val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc := by
    intro a b c; apply Fin.ext
    show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := by
    intro a; apply Fin.ext
    show (1 * a.val) % p = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one := by
    intro a; apply Fin.ext
    show (a.val * 1) % p = a.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  left_distrib := by
    intro a b c; apply Fin.ext
    show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  right_distrib := by
    intro a b c; apply Fin.ext
    show (((a.val + b.val) % p) * c.val) % p = ((a.val * c.val) % p + (b.val * c.val) % p) % p
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]

/-! ### Section 6: Main Theorem (MathOverflow 334371) -/

theorem main :
    -- (0) Non-vacuity: concrete prime witnesses p = 2, 3, 5
    (IsPrime 2 ∧ IsPrime 3 ∧ IsPrime 5) ∧
    -- (1) For every prime p, the three Z_p-algebra structures on THH(F_p) are pairwise distinct:
    (∀ (p : Nat) (hp : IsPrime p),
      -- (1a) Bokstedt homology agreement: both A_1 = (F_p[u], 0) and A_2 = (T_Z(e), de = p)
      --      have H_{2k} = Z/pZ and H_{2k+1} = 0 (including H_1 = 0).
      HasVanishingH1 (dgaFormal p hp.1) ∧
      HasVanishingH1 (dgaKillP p) ∧
      (∀ (k : Nat) (a : Int),
        IsCycle (dgaKillP p) (2 * k) a ∧
        (IsBoundary (dgaKillP p) (2 * k) a ↔ ((p : Int) ∣ a))) ∧
      (∀ (k : Nat) (a : Int),
        IsCycle (dgaKillP p) (2 * k + 1) a → a = 0) ∧
      -- (1b) Zig-zag quasi-isomorphism invariance of the E_1-obstruction [e^2] != 0 in H_2:
      (∀ (A B : DGA), DGAZigZagEquiv A B →
        (HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p)) ∧
      -- (1c) Separation f_1 != f_2 (even as E_1-Z_p-algebras, forgetting S^1-action):
      --      A_2 = Z //_{E_1} p has nonzero E_1-obstruction [e^2] = u != 0,
      --      whereas A_1 = (F_p[u], 0) has zero obstruction; hence no zig-zag quasi-iso exists,
      --      and A_2 admits no DGA map from F_p (f_2 cannot factor through F_p as an E_1-ring).
      HasNonzeroModPSquare (dgaKillP p) p ∧
      ¬ HasNonzeroModPSquare (dgaFormal p hp.1) p ∧
      ¬ DGAZigZagEquiv (dgaFormal p hp.1) (dgaKillP p) ∧
      (DGAHom (dgaFp p hp.1) (dgaKillP p) → False) ∧
      -- (1d) Separation f_3 != f_2 (Tate-valued Frobenius vs canonical map):
      --      The Tate-valued Frobenius scales p |-> p^p, whose nullhomotopy e_Frob = p^{p-1} e
      --      in A_2 satisfies d(e_Frob) = p^p * 1 and [(e_Frob)^2] = [p^{2p-2} e^2] = 0 in H_2(A_2),
      --      contrasting with [e_can^2] = u != 0.
      (∃ eFrob : (dgaKillP p).Carrier 1,
        (dgaKillP p).diff 0 eFrob = dgaNatUnit (dgaKillP p) (p ^ p) ∧
        IsBoundary (dgaKillP p) 2 ((dgaKillP p).mul 1 1 eFrob eFrob)) ∧
      -- (1e) Separation f_1 != f_3 (and f_1 != f_2) via S^1-equivariance / pi_0(TC^-(F_p)) = Z_p:
      --      In Z_p, p * 1 != 0 (in fact p^k * 1 != 0 for all k); Z_p maps onto F_p and
      --      admits the identity lift to pi_0(TC^-(F_p)) = Z_p, whereas NO ring homomorphism
      --      F_p -> Z_p exists, so f_1 cannot lift S^1-equivariantly to TC^-(F_p).
      (∀ k : Nat, ringNatCast (padicRing p hp.1) (p ^ k) ≠ (padicRing p hp.1).zero) ∧
      (∃ proj : RingHom (padicRing p hp.1) (fpRing p hp.1),
        ∀ y : Fin p, ∃ x : PadicInt p, proj.toFun x = y) ∧
      (RingHom (fpRing p hp.1) (padicRing p hp.1) → False)) := by
  sorry

end OMA.S_mo_334371
