import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 259816: Functorial description of mod-2 homology of an abelian group

Reference: https://mathoverflow.net/questions/259816

For an abelian group `A` and an odd prime `p`, Brown's Theorem V.6.6 gives a functorial
isomorphism `H_*(A, Z/p) ≃ Λ*(A/p) ⊗ Γ^{*/2}(_p A)`. At `p = 2`, the isomorphism holds
non-canonically for each `A` but is NOT functorial; instead, Cartan's theorem gives a
functorial filtration on `H_n(A, Z/2)` whose associated graded pieces depend functorially
only on `A/2` and `_2 A` (in degree 2, the natural short exact sequence
`0 -> Λ²(A/2) -> H₂(A, Z/2) -> _2 A -> 0`).

We formalize:
1. The genuine normalized bar homology `H₂(A, Z/m)` (via integral 2-cycles `(z, w)` with
   `d₂ z = m w` modulo `im d₃` and `(m u, d₂ u)`), the exterior square `Λ²(A/m)`, the
   `m`-torsion subgroup `_m A`, and the natural Pontryagin and Bockstein maps
   `iotaH2 : Λ²(A/m) -> H₂(A, Z/m)` and `betaH2 : H₂(A, Z/m) -> _m A`.
2. At `m = 2`: naturality of `iotaH2` and `betaH2`, `betaH2 ∘ iotaH2 = 0`, surjectivity of
   `betaH2` via the canonical section `secH2(a) = ([a|a], [a])`, and the universal
   quadratic Pontryagin-square law `secH2(a + b) = secH2(a) + secH2(b) + iotaH2(a ∧ b)`.
3. Unconditional non-functoriality at `m = 2`: there exists NO natural additive splitting
   `s_A : _2 A -> H₂(A, Z/2)` of `betaH2`, and NO natural additive bijection
   `H₂(A, Z/2) ≃ Λ²(A/2) × _2 A` at all (witnessed on `Z/2` and `Z/2 × Z/2`).
4. Sharp contrast with odd prime `m = 3`: `secH2 A 3 : _3 A -> H₂(A, Z/3)` IS a natural
   additive splitting of `betaH2 A 3` for every abelian group `A` (with non-degenerate
   witness on `Z/3 × Z/3`).
5. Cartan's functorial filtration in all degrees `n ≥ 0` on the mod-2 homology of cyclic
   decompositions `A = ⊕ C_{m_i}`, whose `k`-th associated graded piece is canonically
   bijective to `Λ^{n-2k}(A/2) × Γ^k(_2 A)` (depending only on `A/2` and `_2 A`), together
   with non-degenerate witnesses on `Z/2`, `Z/2 × Z/2`, and `Z/3`.
-/

namespace OMA.S_mo_259816

/-! ## 1. Abelian groups, homomorphisms, and m-torsion -/

/-- An abelian group packaged explicitly. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Natural-number scalar multiplication `m • a` in an abelian group. -/
def nsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | m + 1, a => A.add (nsmul A m a) a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- The `m`-torsion subgroup `_m A = {a ∈ A | m • a = 0}`. -/
def TorSub (A : AbGroup) (m : Nat) : Type :=
  { a : A.Carrier // nsmul A m a = A.zero }

/-- Zero element of `_m A`. -/
def torZero (A : AbGroup) (m : Nat) : TorSub A m :=
  ⟨A.zero, by
    induction m with
    | zero => rfl
    | succ k ih =>
      show A.add (nsmul A k A.zero) A.zero = A.zero
      rw [ih, A.zero_add]⟩

/-- Addition in `_m A`. -/
def torAdd {A : AbGroup} {m : Nat} (a b : TorSub A m) : TorSub A m :=
  ⟨A.add a.1 b.1, by
    have hnsmul_add : ∀ k x y, nsmul A k (A.add x y) = A.add (nsmul A k x) (nsmul A k y) := by
      intro k x y
      induction k with
      | zero => exact (A.zero_add A.zero).symm
      | succ j ih =>
        show A.add (nsmul A j (A.add x y)) (A.add x y) =
          A.add (A.add (nsmul A j x) x) (A.add (nsmul A j y) y)
        rw [ih, A.add_assoc (nsmul A j x), ← A.add_assoc (nsmul A j y) x y,
            A.add_comm (nsmul A j y) x, A.add_assoc x (nsmul A j y) y, ← A.add_assoc]
    rw [hnsmul_add, a.2, b.2, A.zero_add]⟩

/-- Functorial pushforward on `_m A`. -/
def torMap {A B : AbGroup} {m : Nat} (f : AbHom A B) (a : TorSub A m) : TorSub B m :=
  ⟨f.toFun a.1, by
    have hnsmul_map : ∀ k x, f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
      intro k x
      induction k with
      | zero => exact f.map_zero
      | succ j ih =>
        show f.toFun (A.add (nsmul A j x) x) = B.add (nsmul B j (f.toFun x)) (f.toFun x)
        rw [f.map_add, ih]
    rw [← hnsmul_map, a.2, f.map_zero]⟩

/-! ## 2. Exterior square Λ²(A/m) -/

/-- Formal expressions for elements of `Λ²(A/m)`. -/
inductive Ext2Expr (A : AbGroup) : Type
  | zero : Ext2Expr A
  | wedge : A.Carrier → A.Carrier → Ext2Expr A
  | add : Ext2Expr A → Ext2Expr A → Ext2Expr A
  | neg : Ext2Expr A → Ext2Expr A

/-- Natural-number scalar multiplication on `Ext2Expr`. -/
def ext2ExprNsmul {A : AbGroup} : Nat → Ext2Expr A → Ext2Expr A
  | 0, _ => Ext2Expr.zero
  | k + 1, x => Ext2Expr.add (ext2ExprNsmul k x) x

/-- Defining relations of the mod-`m` exterior square `Λ²(A/m)`. -/
inductive Ext2Rel (A : AbGroup) (m : Nat) : Ext2Expr A → Ext2Expr A → Prop
  | add_assoc (x y z) : Ext2Rel A m (Ext2Expr.add (Ext2Expr.add x y) z)
      (Ext2Expr.add x (Ext2Expr.add y z))
  | zero_add (x) : Ext2Rel A m (Ext2Expr.add Ext2Expr.zero x) x
  | add_comm (x y) : Ext2Rel A m (Ext2Expr.add x y) (Ext2Expr.add y x)
  | add_left_neg (x) : Ext2Rel A m (Ext2Expr.add (Ext2Expr.neg x) x) Ext2Expr.zero
  | nsmul_zero (x) : Ext2Rel A m (ext2ExprNsmul m x) Ext2Expr.zero
  | wedge_add_left (a b c) : Ext2Rel A m (Ext2Expr.wedge (A.add a b) c)
      (Ext2Expr.add (Ext2Expr.wedge a c) (Ext2Expr.wedge b c))
  | wedge_add_right (a b c) : Ext2Rel A m (Ext2Expr.wedge a (A.add b c))
      (Ext2Expr.add (Ext2Expr.wedge a b) (Ext2Expr.wedge a c))
  | wedge_diag (a) : Ext2Rel A m (Ext2Expr.wedge a a) Ext2Expr.zero
  | add_cong {x₁ x₂ y₁ y₂} : Ext2Rel A m x₁ x₂ → Ext2Rel A m y₁ y₂ →
      Ext2Rel A m (Ext2Expr.add x₁ y₁) (Ext2Expr.add x₂ y₂)
  | neg_cong {x₁ x₂} : Ext2Rel A m x₁ x₂ → Ext2Rel A m (Ext2Expr.neg x₁) (Ext2Expr.neg x₂)
  | refl (x) : Ext2Rel A m x x

/-- The mod-`m` exterior square `Λ²(A/m)`. -/
def Ext2 (A : AbGroup) (m : Nat) : Type :=
  Quot (Ext2Rel A m)

/-- Zero element of `Λ²(A/m)`. -/
def ext2Zero (A : AbGroup) (m : Nat) : Ext2 A m :=
  Quot.mk _ Ext2Expr.zero

/-- Wedge generator `a ∧ b` in `Λ²(A/m)`. -/
def ext2Wedge {A : AbGroup} (m : Nat) (a b : A.Carrier) : Ext2 A m :=
  Quot.mk _ (Ext2Expr.wedge a b)

/-- Addition in `Λ²(A/m)`. -/
def ext2Add {A : AbGroup} {m : Nat} : Ext2 A m → Ext2 A m → Ext2 A m :=
  Quot.lift₂ (fun x y => Quot.mk _ (Ext2Expr.add x y))
    (fun x _ _ h => Quot.sound (Ext2Rel.add_cong (Ext2Rel.refl x) h))
    (fun _ _ y h => Quot.sound (Ext2Rel.add_cong h (Ext2Rel.refl y)))

/-- Negation in `Λ²(A/m)`. -/
def ext2Neg {A : AbGroup} {m : Nat} : Ext2 A m → Ext2 A m :=
  Quot.lift (fun x => Quot.mk _ (Ext2Expr.neg x))
    (fun _ _ h => Quot.sound (Ext2Rel.neg_cong h))

/-- Expression-level pushforward for `Ext2`. -/
def ext2ExprMap {A B : AbGroup} (f : AbHom A B) : Ext2Expr A → Ext2Expr B
  | Ext2Expr.zero => Ext2Expr.zero
  | Ext2Expr.wedge a b => Ext2Expr.wedge (f.toFun a) (f.toFun b)
  | Ext2Expr.add x y => Ext2Expr.add (ext2ExprMap f x) (ext2ExprMap f y)
  | Ext2Expr.neg x => Ext2Expr.neg (ext2ExprMap f x)

/-- Functorial pushforward on `Λ²(A/m)`. -/
def ext2Map {A B : AbGroup} {m : Nat} (f : AbHom A B) : Ext2 A m → Ext2 B m :=
  Quot.lift (fun x => Quot.mk _ (ext2ExprMap f x)) (by
    intro x y h
    induction h with
    | add_assoc a b c => exact Quot.sound (Ext2Rel.add_assoc _ _ _)
    | zero_add a => exact Quot.sound (Ext2Rel.zero_add _)
    | add_comm a b => exact Quot.sound (Ext2Rel.add_comm _ _)
    | add_left_neg a => exact Quot.sound (Ext2Rel.add_left_neg _)
    | nsmul_zero a =>
      have hns : ∀ k u, ext2ExprMap f (ext2ExprNsmul k u) = ext2ExprNsmul k (ext2ExprMap f u) := by
        intro k u
        induction k with
        | zero => rfl
        | succ j ih => show Ext2Expr.add _ _ = _; rw [ih]; rfl
      rw [hns]
      exact Quot.sound (Ext2Rel.nsmul_zero _)
    | wedge_add_left a b c =>
      show Quot.mk _ (Ext2Expr.wedge (f.toFun (A.add a b)) (f.toFun c)) = _
      rw [f.map_add]
      exact Quot.sound (Ext2Rel.wedge_add_left _ _ _)
    | wedge_add_right a b c =>
      show Quot.mk _ (Ext2Expr.wedge (f.toFun a) (f.toFun (A.add b c))) = _
      rw [f.map_add]
      exact Quot.sound (Ext2Rel.wedge_add_right _ _ _)
    | wedge_diag a => exact Quot.sound (Ext2Rel.wedge_diag _)
    | add_cong _ _ ih1 ih2 =>
      show ext2Add (Quot.mk _ _) (Quot.mk _ _) = ext2Add (Quot.mk _ _) (Quot.mk _ _)
      rw [ih1, ih2]
    | neg_cong _ ih => exact congrArg ext2Neg ih
    | refl _ => rfl)

/-! ## 3. Normalized bar complex and genuine mod-m homology H₂(A, Z/m) -/

/-- Formal integral 1-chains in the normalized bar complex `B̄₁(A, Z)`. -/
inductive Bar1Expr (A : AbGroup) : Type
  | zero : Bar1Expr A
  | gen : A.Carrier → Bar1Expr A
  | add : Bar1Expr A → Bar1Expr A → Bar1Expr A
  | neg : Bar1Expr A → Bar1Expr A

/-- Relations of `B̄₁(A, Z)` (abelian group laws + normalization `[0] = 0`). -/
inductive Bar1Rel (A : AbGroup) : Bar1Expr A → Bar1Expr A → Prop
  | add_assoc (x y z) : Bar1Rel A (Bar1Expr.add (Bar1Expr.add x y) z)
      (Bar1Expr.add x (Bar1Expr.add y z))
  | zero_add (x) : Bar1Rel A (Bar1Expr.add Bar1Expr.zero x) x
  | add_comm (x y) : Bar1Rel A (Bar1Expr.add x y) (Bar1Expr.add y x)
  | add_left_neg (x) : Bar1Rel A (Bar1Expr.add (Bar1Expr.neg x) x) Bar1Expr.zero
  | gen_zero : Bar1Rel A (Bar1Expr.gen A.zero) Bar1Expr.zero
  | add_cong {x₁ x₂ y₁ y₂} : Bar1Rel A x₁ x₂ → Bar1Rel A y₁ y₂ →
      Bar1Rel A (Bar1Expr.add x₁ y₁) (Bar1Expr.add x₂ y₂)
  | neg_cong {x₁ x₂} : Bar1Rel A x₁ x₂ → Bar1Rel A (Bar1Expr.neg x₁) (Bar1Expr.neg x₂)
  | refl (x) : Bar1Rel A x x

/-- Normalized bar 1-chains `B̄₁(A, Z)`. -/
def Bar1 (A : AbGroup) : Type := Quot (Bar1Rel A)

def bar1Zero (A : AbGroup) : Bar1 A := Quot.mk _ Bar1Expr.zero
def bar1Gen {A : AbGroup} (a : A.Carrier) : Bar1 A := Quot.mk _ (Bar1Expr.gen a)

def bar1Add {A : AbGroup} : Bar1 A → Bar1 A → Bar1 A :=
  Quot.lift₂ (fun x y => Quot.mk _ (Bar1Expr.add x y))
    (fun x _ _ h => Quot.sound (Bar1Rel.add_cong (Bar1Rel.refl x) h))
    (fun _ _ y h => Quot.sound (Bar1Rel.add_cong h (Bar1Rel.refl y)))

def bar1Neg {A : AbGroup} : Bar1 A → Bar1 A :=
  Quot.lift (fun x => Quot.mk _ (Bar1Expr.neg x))
    (fun _ _ h => Quot.sound (Bar1Rel.neg_cong h))

/-- `B̄₁(A, Z)` packaged as an `AbGroup`. -/
def bar1Group (A : AbGroup) : AbGroup where
  Carrier := Bar1 A
  zero := bar1Zero A
  add := bar1Add
  neg := bar1Neg
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c => exact Quot.sound (Bar1Rel.add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (Bar1Rel.zero_add a)
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (Bar1Rel.add_comm a b)
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (Bar1Rel.add_left_neg a)

def bar1Nsmul {A : AbGroup} (m : Nat) (x : Bar1 A) : Bar1 A :=
  nsmul (bar1Group A) m x

/-- Canonical evaluation `B̄₁(A, Z) -> A`, sending `[a] ↦ a`. -/
def bar1EvalExpr {A : AbGroup} : Bar1Expr A → A.Carrier
  | Bar1Expr.zero => A.zero
  | Bar1Expr.gen a => a
  | Bar1Expr.add x y => A.add (bar1EvalExpr x) (bar1EvalExpr y)
  | Bar1Expr.neg x => A.neg (bar1EvalExpr x)

def bar1Eval {A : AbGroup} : Bar1 A → A.Carrier :=
  Quot.lift bar1EvalExpr (by
    intro x y h
    induction h with
    | add_assoc a b c => exact A.add_assoc _ _ _
    | zero_add a => exact A.zero_add _
    | add_comm a b => exact A.add_comm _ _
    | add_left_neg a => exact A.add_left_neg _
    | gen_zero => rfl
    | add_cong _ _ ih1 ih2 => show A.add _ _ = A.add _ _; rw [ih1, ih2]
    | neg_cong _ ih => show A.neg _ = A.neg _; rw [ih]
    | refl _ => rfl)

/-- Formal integral 2-chains in the normalized bar complex `B̄₂(A, Z)`. -/
inductive Bar2Expr (A : AbGroup) : Type
  | zero : Bar2Expr A
  | gen : A.Carrier → A.Carrier → Bar2Expr A
  | add : Bar2Expr A → Bar2Expr A → Bar2Expr A
  | neg : Bar2Expr A → Bar2Expr A

/-- Relations of `B̄₂(A, Z)` (abelian group laws + normalization `[0|b] = [a|0] = 0`). -/
inductive Bar2Rel (A : AbGroup) : Bar2Expr A → Bar2Expr A → Prop
  | add_assoc (x y z) : Bar2Rel A (Bar2Expr.add (Bar2Expr.add x y) z)
      (Bar2Expr.add x (Bar2Expr.add y z))
  | zero_add (x) : Bar2Rel A (Bar2Expr.add Bar2Expr.zero x) x
  | add_comm (x y) : Bar2Rel A (Bar2Expr.add x y) (Bar2Expr.add y x)
  | add_left_neg (x) : Bar2Rel A (Bar2Expr.add (Bar2Expr.neg x) x) Bar2Expr.zero
  | gen_zero_left (b) : Bar2Rel A (Bar2Expr.gen A.zero b) Bar2Expr.zero
  | gen_zero_right (a) : Bar2Rel A (Bar2Expr.gen a A.zero) Bar2Expr.zero
  | add_cong {x₁ x₂ y₁ y₂} : Bar2Rel A x₁ x₂ → Bar2Rel A y₁ y₂ →
      Bar2Rel A (Bar2Expr.add x₁ y₁) (Bar2Expr.add x₂ y₂)
  | neg_cong {x₁ x₂} : Bar2Rel A x₁ x₂ → Bar2Rel A (Bar2Expr.neg x₁) (Bar2Expr.neg x₂)
  | refl (x) : Bar2Rel A x x

/-- Normalized bar 2-chains `B̄₂(A, Z)`. -/
def Bar2 (A : AbGroup) : Type := Quot (Bar2Rel A)

def bar2Zero (A : AbGroup) : Bar2 A := Quot.mk _ Bar2Expr.zero
def bar2Gen {A : AbGroup} (a b : A.Carrier) : Bar2 A := Quot.mk _ (Bar2Expr.gen a b)

def bar2Add {A : AbGroup} : Bar2 A → Bar2 A → Bar2 A :=
  Quot.lift₂ (fun x y => Quot.mk _ (Bar2Expr.add x y))
    (fun x _ _ h => Quot.sound (Bar2Rel.add_cong (Bar2Rel.refl x) h))
    (fun _ _ y h => Quot.sound (Bar2Rel.add_cong h (Bar2Rel.refl y)))

def bar2Neg {A : AbGroup} : Bar2 A → Bar2 A :=
  Quot.lift (fun x => Quot.mk _ (Bar2Expr.neg x))
    (fun _ _ h => Quot.sound (Bar2Rel.neg_cong h))

/-- `B̄₂(A, Z)` packaged as an `AbGroup`. -/
def bar2Group (A : AbGroup) : AbGroup where
  Carrier := Bar2 A
  zero := bar2Zero A
  add := bar2Add
  neg := bar2Neg
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c => exact Quot.sound (Bar2Rel.add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (Bar2Rel.zero_add a)
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (Bar2Rel.add_comm a b)
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (Bar2Rel.add_left_neg a)

def bar2Nsmul {A : AbGroup} (m : Nat) (x : Bar2 A) : Bar2 A :=
  nsmul (bar2Group A) m x

/-- Normalized bar differential `d₂ : B̄₂(A, Z) -> B̄₁(A, Z)`, `[a|b] ↦ [b] - [a+b] + [a]`. -/
def barD2Expr {A : AbGroup} : Bar2Expr A → Bar1 A
  | Bar2Expr.zero => bar1Zero A
  | Bar2Expr.gen a b => bar1Add (bar1Add (bar1Gen b) (bar1Neg (bar1Gen (A.add a b)))) (bar1Gen a)
  | Bar2Expr.add x y => bar1Add (barD2Expr x) (barD2Expr y)
  | Bar2Expr.neg x => bar1Neg (barD2Expr x)

/-- Normalized bar differential `d₂ : B̄₂(A, Z) -> B̄₁(A, Z)` as an `AbHom`. -/
def barD2Hom (A : AbGroup) : AbHom (bar2Group A) (bar1Group A) where
  toFun := Quot.lift barD2Expr (by
    intro x y h
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_left_neg : ∀ u : Bar1 A, bar1Add (bar1Neg u) u = bar1Zero A := G.add_left_neg
    have hadd_right_neg : ∀ u : Bar1 A, bar1Add u (bar1Neg u) = bar1Zero A :=
      fun u => Eq.trans (G.add_comm u (bar1Neg u)) (G.add_left_neg u)
    induction h with
    | add_assoc a b c => exact G.add_assoc _ _ _
    | zero_add a => exact G.zero_add _
    | add_comm a b => exact G.add_comm _ _
    | add_left_neg a => exact G.add_left_neg _
    | gen_zero_left b =>
      show bar1Add (bar1Add (bar1Gen b) (bar1Neg (bar1Gen (A.add A.zero b)))) (bar1Gen A.zero) =
        bar1Zero A
      rw [A.zero_add, hadd_right_neg, hzero_add]
      exact Quot.sound Bar1Rel.gen_zero
    | gen_zero_right a =>
      show bar1Add (bar1Add (bar1Gen A.zero) (bar1Neg (bar1Gen (A.add a A.zero)))) (bar1Gen a) =
        bar1Zero A
      have h0 : bar1Gen A.zero = bar1Zero A := Quot.sound Bar1Rel.gen_zero
      rw [h0, hzero_add, A.add_comm a A.zero, A.zero_add, hadd_left_neg]
    | add_cong _ _ ih1 ih2 => show bar1Add _ _ = bar1Add _ _; rw [ih1, ih2]
    | neg_cong _ ih => show bar1Neg _ = bar1Neg _; rw [ih]
    | refl _ => rfl)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => rfl
  map_neg x := by
    induction x using Quot.ind with
    | _ a => rfl

def barD2 {A : AbGroup} (x : Bar2 A) : Bar1 A :=
  (barD2Hom A).toFun x

/-- Normalized bar 3-boundary `d₃([a|b|c]) = [b|c] - [a+b|c] + [a|b+c] - [a|b]` in `B̄₂(A, Z)`. -/
def barD3 {A : AbGroup} (a b c : A.Carrier) : Bar2 A :=
  bar2Add (bar2Add (bar2Gen b c) (bar2Neg (bar2Gen (A.add a b) c)))
    (bar2Add (bar2Gen a (A.add b c)) (bar2Neg (bar2Gen a b)))

/-- Integral lift presentation of mod-`m` bar 2-cycles: pairs `(z, w)` with `d₂ z = m • w`. -/
def Z2Mod (A : AbGroup) (m : Nat) : Type :=
  { p : Bar2 A × Bar1 A // barD2 p.1 = bar1Nsmul m p.2 }

/-- Zero 2-cycle in `Z2Mod A m`. -/
def z2Zero (A : AbGroup) (m : Nat) : Z2Mod A m :=
  ⟨(bar2Zero A, bar1Zero A), by
    change bar1Zero A = nsmul (bar1Group A) m (bar1Zero A)
    induction m with
    | zero => rfl
    | succ k ih =>
      have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := (bar1Group A).zero_add
      show bar1Zero A = bar1Add (nsmul (bar1Group A) k (bar1Zero A)) (bar1Zero A)
      rw [← ih, hzero_add]⟩

/-- Addition of 2-cycles in `Z2Mod A m`. -/
def z2Add {A : AbGroup} {m : Nat} (x y : Z2Mod A m) : Z2Mod A m :=
  ⟨(bar2Add x.1.1 y.1.1, bar1Add x.1.2 y.1.2), by
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_comm : ∀ u v : Bar1 A, bar1Add u v = bar1Add v u := G.add_comm
    have hadd_assoc : ∀ u v w : Bar1 A, bar1Add (bar1Add u v) w = bar1Add u (bar1Add v w) := G.add_assoc
    have hd_add : ∀ u v : Bar2 A, barD2 (bar2Add u v) = bar1Add (barD2 u) (barD2 v) := (barD2Hom A).map_add
    have hns : ∀ k (u v : Bar1 A), bar1Nsmul k (bar1Add u v) = bar1Add (bar1Nsmul k u) (bar1Nsmul k v) := by
      intro k u v
      induction k with
      | zero => exact (hzero_add (bar1Zero A)).symm
      | succ j ih =>
        show bar1Add (bar1Nsmul j (bar1Add u v)) (bar1Add u v) =
          bar1Add (bar1Add (bar1Nsmul j u) u) (bar1Add (bar1Nsmul j v) v)
        rw [ih, hadd_assoc (bar1Nsmul j u), ← hadd_assoc (bar1Nsmul j v) u v,
            hadd_comm (bar1Nsmul j v) u, hadd_assoc u (bar1Nsmul j v) v, ← hadd_assoc]
    show barD2 (bar2Add x.1.1 y.1.1) = bar1Nsmul m (bar1Add x.1.2 y.1.2)
    rw [hd_add, hns]
    exact Eq.trans (congrArg (fun t => bar1Add t _) x.2) (congrArg (fun t => bar1Add _ t) y.2)⟩

/-- Negation of 2-cycles in `Z2Mod A m`. -/
def z2Neg {A : AbGroup} {m : Nat} (x : Z2Mod A m) : Z2Mod A m :=
  ⟨(bar2Neg x.1.1, bar1Neg x.1.2), by
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_comm : ∀ u v : Bar1 A, bar1Add u v = bar1Add v u := G.add_comm
    have hadd_assoc : ∀ u v w : Bar1 A, bar1Add (bar1Add u v) w = bar1Add u (bar1Add v w) := G.add_assoc
    have hadd_left_neg : ∀ u : Bar1 A, bar1Add (bar1Neg u) u = bar1Zero A := G.add_left_neg
    have hadd_zero : ∀ u : Bar1 A, bar1Add u (bar1Zero A) = u :=
      fun u => Eq.trans (hadd_comm u (bar1Zero A)) (hzero_add u)
    have hadd_right_neg : ∀ u : Bar1 A, bar1Add u (bar1Neg u) = bar1Zero A :=
      fun u => Eq.trans (hadd_comm u (bar1Neg u)) (hadd_left_neg u)
    have hneg_zero : bar1Neg (bar1Zero A) = bar1Zero A := by
      have h : bar1Add (bar1Neg (bar1Zero A)) (bar1Zero A) = bar1Zero A := hadd_left_neg (bar1Zero A)
      rw [hadd_zero] at h; exact h
    have hneg_add : ∀ u v : Bar1 A, bar1Neg (bar1Add u v) = bar1Add (bar1Neg v) (bar1Neg u) := by
      intro u v
      have h : bar1Add (bar1Add (bar1Neg v) (bar1Neg u)) (bar1Add u v) = bar1Zero A := by
        rw [hadd_assoc, ← hadd_assoc (bar1Neg u) u v, hadd_left_neg, hzero_add, hadd_left_neg]
      have h2 := congrArg (fun t => bar1Add t (bar1Neg (bar1Add u v))) h
      rw [hadd_assoc, hadd_right_neg, hadd_zero, hzero_add] at h2
      exact h2.symm
    have hns : ∀ k (u : Bar1 A), bar1Nsmul k (bar1Neg u) = bar1Neg (bar1Nsmul k u) := by
      intro k u
      induction k with
      | zero => exact hneg_zero.symm
      | succ j ih =>
        have hadd_comm : ∀ a b : Bar1 A, bar1Add a b = bar1Add b a := G.add_comm
        show bar1Add (bar1Nsmul j (bar1Neg u)) (bar1Neg u) = bar1Neg (bar1Add (bar1Nsmul j u) u)
        rw [ih, hneg_add, hadd_comm]
    have hd_neg : ∀ u : Bar2 A, barD2 (bar2Neg u) = bar1Neg (barD2 u) := (barD2Hom A).map_neg
    show barD2 (bar2Neg x.1.1) = bar1Nsmul m (bar1Neg x.1.2)
    rw [hd_neg, hns]
    exact congrArg bar1Neg x.2⟩

/-- The 3-boundary cycle `(d₃([a|b|c]), 0)` in `Z2Mod A m`. -/
def d3Cycle {A : AbGroup} (m : Nat) (a b c : A.Carrier) : Z2Mod A m :=
  ⟨(barD3 a b c, bar1Zero A), by
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_comm : ∀ u v : Bar1 A, bar1Add u v = bar1Add v u := G.add_comm
    have hadd_assoc : ∀ u v w : Bar1 A, bar1Add (bar1Add u v) w = bar1Add u (bar1Add v w) := G.add_assoc
    have hadd_left_neg : ∀ u : Bar1 A, bar1Add (bar1Neg u) u = bar1Zero A := G.add_left_neg
    have hadd_zero : ∀ u : Bar1 A, bar1Add u (bar1Zero A) = u :=
      fun u => Eq.trans (hadd_comm u (bar1Zero A)) (hzero_add u)
    have hadd_right_neg : ∀ u : Bar1 A, bar1Add u (bar1Neg u) = bar1Zero A :=
      fun u => Eq.trans (hadd_comm u (bar1Neg u)) (hadd_left_neg u)
    have hneg_add : ∀ u v : Bar1 A, bar1Neg (bar1Add u v) = bar1Add (bar1Neg v) (bar1Neg u) := by
      intro u v
      have h : bar1Add (bar1Add (bar1Neg v) (bar1Neg u)) (bar1Add u v) = bar1Zero A := by
        rw [hadd_assoc, ← hadd_assoc (bar1Neg u) u v, hadd_left_neg, hzero_add, hadd_left_neg]
      have h2 := congrArg (fun t => bar1Add t (bar1Neg (bar1Add u v))) h
      rw [hadd_assoc, hadd_right_neg, hadd_zero, hzero_add] at h2
      exact h2.symm
    have hnn : ∀ u : Bar1 A, bar1Neg (bar1Neg u) = u := by
      intro u
      have h := congrArg (fun t => bar1Add (bar1Neg (bar1Neg u)) t) (hadd_left_neg u)
      rw [hadd_zero, ← hadd_assoc, hadd_left_neg, hzero_add] at h
      exact h.symm
    have hns0 : bar1Nsmul m (bar1Zero A) = bar1Zero A := by
      induction m with
      | zero => rfl
      | succ k ih => show bar1Add (bar1Nsmul k (bar1Zero A)) (bar1Zero A) = bar1Zero A; rw [ih, hzero_add]
    have hd_add : ∀ u v : Bar2 A, barD2 (bar2Add u v) = bar1Add (barD2 u) (barD2 v) := (barD2Hom A).map_add
    have hd_neg : ∀ u : Bar2 A, barD2 (bar2Neg u) = bar1Neg (barD2 u) := (barD2Hom A).map_neg
    rw [hns0]
    show barD2 (barD3 a b c) = bar1Zero A
    unfold barD3
    rw [hd_add, hd_add, hd_add, hd_neg, hd_neg]
    change bar1Add
        (bar1Add
          (bar1Add (bar1Add (bar1Gen c) (bar1Neg (bar1Gen (A.add b c)))) (bar1Gen b))
          (bar1Neg (bar1Add (bar1Add (bar1Gen c) (bar1Neg (bar1Gen (A.add (A.add a b) c)))) (bar1Gen (A.add a b)))))
        (bar1Add
          (bar1Add (bar1Add (bar1Gen (A.add b c)) (bar1Neg (bar1Gen (A.add a (A.add b c))))) (bar1Gen a))
          (bar1Neg (bar1Add (bar1Add (bar1Gen b) (bar1Neg (bar1Gen (A.add a b)))) (bar1Gen a)))) =
      bar1Zero A
    rw [A.add_assoc a b c]
    let gc := bar1Gen c
    let gbc := bar1Gen (A.add b c)
    let gb := bar1Gen b
    let gabc := bar1Gen (A.add a (A.add b c))
    let gab := bar1Gen (A.add a b)
    let ga := bar1Gen a
    change bar1Add
        (bar1Add (bar1Add (bar1Add gc (bar1Neg gbc)) gb)
          (bar1Neg (bar1Add (bar1Add gc (bar1Neg gabc)) gab)))
        (bar1Add (bar1Add (bar1Add gbc (bar1Neg gabc)) ga)
          (bar1Neg (bar1Add (bar1Add gb (bar1Neg gab)) ga))) = bar1Zero A
    rw [hneg_add, hneg_add, hnn, hneg_add, hneg_add, hnn]
    have h1 : bar1Add (bar1Add (bar1Add gc (bar1Neg gbc)) gb)
        (bar1Add (bar1Neg gab) (bar1Add gabc (bar1Neg gc))) =
        bar1Add (bar1Add (bar1Neg gbc) gb) (bar1Add (bar1Neg gab) gabc) := by
      rw [hadd_comm gc (bar1Neg gbc), hadd_assoc (bar1Neg gbc) gc gb,
          hadd_comm gc gb, ← hadd_assoc (bar1Neg gbc) gb gc,
          hadd_assoc (bar1Add (bar1Neg gbc) gb) gc,
          hadd_comm gc (bar1Add (bar1Neg gab) (bar1Add gabc (bar1Neg gc))),
          hadd_assoc (bar1Neg gab) (bar1Add gabc (bar1Neg gc)) gc,
          hadd_assoc gabc (bar1Neg gc) gc, hadd_left_neg, hadd_zero]
    have h2 : bar1Add (bar1Add (bar1Add gbc (bar1Neg gabc)) ga)
        (bar1Add (bar1Neg ga) (bar1Add gab (bar1Neg gb))) =
        bar1Add (bar1Add gbc (bar1Neg gabc)) (bar1Add gab (bar1Neg gb)) := by
      rw [hadd_assoc (bar1Add gbc (bar1Neg gabc)) ga,
          ← hadd_assoc ga (bar1Neg ga), hadd_right_neg, hzero_add]
    rw [h1, h2]
    have hpair : ∀ u v : Bar1 A, bar1Add (bar1Add u v) (bar1Add (bar1Neg u) (bar1Neg v)) = bar1Zero A := by
      intro u v
      rw [hadd_assoc u v, ← hadd_assoc v (bar1Neg u), hadd_comm v (bar1Neg u),
          hadd_assoc (bar1Neg u) v (bar1Neg v), hadd_right_neg, hadd_zero, hadd_right_neg]
    have hswap : bar1Add (bar1Add (bar1Neg gbc) gb) (bar1Add (bar1Neg gab) gabc) =
        bar1Add (bar1Add (bar1Neg gbc) gabc) (bar1Add (bar1Neg gab) gb) := by
      rw [hadd_assoc (bar1Neg gbc) gb, ← hadd_assoc gb (bar1Neg gab) gabc,
          hadd_comm gb (bar1Neg gab), hadd_assoc (bar1Neg gab) gb gabc,
          hadd_comm gb gabc, ← hadd_assoc (bar1Neg gab) gabc gb,
          hadd_comm (bar1Neg gab) gabc, hadd_assoc gabc (bar1Neg gab) gb,
          ← hadd_assoc (bar1Neg gbc) gabc (bar1Add (bar1Neg gab) gb)]
    have hswap2 : bar1Add (bar1Add gbc (bar1Neg gabc)) (bar1Add gab (bar1Neg gb)) =
        bar1Add (bar1Neg (bar1Add (bar1Neg gbc) gabc)) (bar1Neg (bar1Add (bar1Neg gab) gb)) := by
      rw [hneg_add, hneg_add, hnn, hnn, hadd_comm (bar1Neg gabc) gbc, hadd_comm (bar1Neg gb) gab]
    rw [hswap, hswap2]
    exact hpair _ _⟩

/-- The mod-`m` shift cycle `(m • u, d₂ u)` in `Z2Mod A m`. -/
def modCycle {A : AbGroup} (m : Nat) (u : Bar2 A) : Z2Mod A m :=
  ⟨(bar2Nsmul m u, barD2 u), by
    have hd_add : ∀ x y : Bar2 A, barD2 (bar2Add x y) = bar1Add (barD2 x) (barD2 y) := (barD2Hom A).map_add
    induction m with
    | zero => rfl
    | succ k ih =>
      show barD2 (bar2Add (bar2Nsmul k u) u) = bar1Add (bar1Nsmul k (barD2 u)) (barD2 u)
      rw [hd_add]
      exact congrArg (fun t => bar1Add t (barD2 u)) ih⟩

/-- Homology equivalence relation on `Z2Mod A m`: modulo `im d₃` and `(m • u, d₂ u)`. -/
inductive H2Rel (A : AbGroup) (m : Nat) : Z2Mod A m → Z2Mod A m → Prop
  | d3_zero (a b c) : H2Rel A m (d3Cycle m a b c) (z2Zero A m)
  | mod_zero (u) : H2Rel A m (modCycle m u) (z2Zero A m)
  | add_cong {x₁ x₂ y₁ y₂} : H2Rel A m x₁ x₂ → H2Rel A m y₁ y₂ →
      H2Rel A m (z2Add x₁ y₁) (z2Add x₂ y₂)
  | neg_cong {x₁ x₂} : H2Rel A m x₁ x₂ → H2Rel A m (z2Neg x₁) (z2Neg x₂)
  | refl (x) : H2Rel A m x x

/-- The genuine normalized bar homology group `H₂(A, Z/m)`. -/
def H2 (A : AbGroup) (m : Nat) : Type :=
  Quot (H2Rel A m)

def h2Zero (A : AbGroup) (m : Nat) : H2 A m :=
  Quot.mk _ (z2Zero A m)

def h2Add {A : AbGroup} {m : Nat} : H2 A m → H2 A m → H2 A m :=
  Quot.lift₂ (fun x y => Quot.mk _ (z2Add x y))
    (fun x _ _ h => Quot.sound (H2Rel.add_cong (H2Rel.refl x) h))
    (fun _ _ y h => Quot.sound (H2Rel.add_cong h (H2Rel.refl y)))

def h2Neg {A : AbGroup} {m : Nat} : H2 A m → H2 A m :=
  Quot.lift (fun x => Quot.mk _ (z2Neg x))
    (fun _ _ h => Quot.sound (H2Rel.neg_cong h))

/-! ## 4. Functoriality of H₂, natural Pontryagin map, Bockstein, and section -/

def bar1ExprMap {A B : AbGroup} (f : AbHom A B) : Bar1Expr A → Bar1Expr B
  | Bar1Expr.zero => Bar1Expr.zero
  | Bar1Expr.gen a => Bar1Expr.gen (f.toFun a)
  | Bar1Expr.add x y => Bar1Expr.add (bar1ExprMap f x) (bar1ExprMap f y)
  | Bar1Expr.neg x => Bar1Expr.neg (bar1ExprMap f x)

def bar1MapHom {A B : AbGroup} (f : AbHom A B) : AbHom (bar1Group A) (bar1Group B) where
  toFun := Quot.lift (fun x => Quot.mk _ (bar1ExprMap f x)) (by
    intro x y h
    induction h with
    | add_assoc _ _ _ => exact Quot.sound (Bar1Rel.add_assoc _ _ _)
    | zero_add _ => exact Quot.sound (Bar1Rel.zero_add _)
    | add_comm _ _ => exact Quot.sound (Bar1Rel.add_comm _ _)
    | add_left_neg _ => exact Quot.sound (Bar1Rel.add_left_neg _)
    | gen_zero =>
      show Quot.mk _ (Bar1Expr.gen (f.toFun A.zero)) = _
      rw [f.map_zero]; exact Quot.sound Bar1Rel.gen_zero
    | add_cong _ _ ih1 ih2 =>
      show bar1Add (Quot.mk _ _) (Quot.mk _ _) = bar1Add (Quot.mk _ _) (Quot.mk _ _)
      rw [ih1, ih2]
    | neg_cong _ ih => exact congrArg bar1Neg ih
    | refl _ => rfl)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => rfl
  map_neg x := by
    induction x using Quot.ind with
    | _ a => rfl

def bar1Map {A B : AbGroup} (f : AbHom A B) (x : Bar1 A) : Bar1 B :=
  (bar1MapHom f).toFun x

def bar2ExprMap {A B : AbGroup} (f : AbHom A B) : Bar2Expr A → Bar2Expr B
  | Bar2Expr.zero => Bar2Expr.zero
  | Bar2Expr.gen a b => Bar2Expr.gen (f.toFun a) (f.toFun b)
  | Bar2Expr.add x y => Bar2Expr.add (bar2ExprMap f x) (bar2ExprMap f y)
  | Bar2Expr.neg x => Bar2Expr.neg (bar2ExprMap f x)

def bar2MapHom {A B : AbGroup} (f : AbHom A B) : AbHom (bar2Group A) (bar2Group B) where
  toFun := Quot.lift (fun x => Quot.mk _ (bar2ExprMap f x)) (by
    intro x y h
    induction h with
    | add_assoc _ _ _ => exact Quot.sound (Bar2Rel.add_assoc _ _ _)
    | zero_add _ => exact Quot.sound (Bar2Rel.zero_add _)
    | add_comm _ _ => exact Quot.sound (Bar2Rel.add_comm _ _)
    | add_left_neg _ => exact Quot.sound (Bar2Rel.add_left_neg _)
    | gen_zero_left b =>
      show Quot.mk _ (Bar2Expr.gen (f.toFun A.zero) (f.toFun b)) = _
      rw [f.map_zero]; exact Quot.sound (Bar2Rel.gen_zero_left _)
    | gen_zero_right a =>
      show Quot.mk _ (Bar2Expr.gen (f.toFun a) (f.toFun A.zero)) = _
      rw [f.map_zero]; exact Quot.sound (Bar2Rel.gen_zero_right _)
    | add_cong _ _ ih1 ih2 =>
      show bar2Add (Quot.mk _ _) (Quot.mk _ _) = bar2Add (Quot.mk _ _) (Quot.mk _ _)
      rw [ih1, ih2]
    | neg_cong _ ih => exact congrArg bar2Neg ih
    | refl _ => rfl)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => rfl
  map_neg x := by
    induction x using Quot.ind with
    | _ a => rfl

def bar2Map {A B : AbGroup} (f : AbHom A B) (x : Bar2 A) : Bar2 B :=
  (bar2MapHom f).toFun x

def z2Map {A B : AbGroup} {m : Nat} (f : AbHom A B) (x : Z2Mod A m) : Z2Mod B m :=
  ⟨(bar2Map f x.1.1, bar1Map f x.1.2), by
    have hd2_map : ∀ u : Bar2 A, barD2 (bar2Map f u) = bar1Map f (barD2 u) := by
      intro u
      induction u using Quot.ind with
      | _ e =>
        induction e with
        | zero => rfl
        | gen a b =>
          show bar1Add (bar1Add (bar1Gen (f.toFun b)) (bar1Neg (bar1Gen (B.add (f.toFun a) (f.toFun b)))))
              (bar1Gen (f.toFun a)) =
            bar1Add (bar1Add (bar1Gen (f.toFun b)) (bar1Neg (bar1Gen (f.toFun (A.add a b)))))
              (bar1Gen (f.toFun a))
          rw [f.map_add]
        | add p q ih1 ih2 =>
          have hdB : ∀ x y : Bar2 B, barD2 (bar2Add x y) = bar1Add (barD2 x) (barD2 y) := (barD2Hom B).map_add
          have hm1 : ∀ x y : Bar1 A, bar1Map f (bar1Add x y) = bar1Add (bar1Map f x) (bar1Map f y) := (bar1MapHom f).map_add
          show barD2 (bar2Add (bar2Map f (Quot.mk _ p)) (bar2Map f (Quot.mk _ q))) =
            bar1Map f (bar1Add (barD2 (Quot.mk _ p)) (barD2 (Quot.mk _ q)))
          rw [hdB, hm1, ih1, ih2]
        | neg p ih =>
          have hdB : ∀ x : Bar2 B, barD2 (bar2Neg x) = bar1Neg (barD2 x) := (barD2Hom B).map_neg
          have hm1 : ∀ x : Bar1 A, bar1Map f (bar1Neg x) = bar1Neg (bar1Map f x) := (bar1MapHom f).map_neg
          show barD2 (bar2Neg (bar2Map f (Quot.mk _ p))) =
            bar1Map f (bar1Neg (barD2 (Quot.mk _ p)))
          rw [hdB, hm1, ih]
    have hns_map : ∀ k (v : Bar1 A), bar1Map f (bar1Nsmul k v) = bar1Nsmul k (bar1Map f v) := by
      intro k v
      have hm1 : ∀ x y : Bar1 A, bar1Map f (bar1Add x y) = bar1Add (bar1Map f x) (bar1Map f y) := (bar1MapHom f).map_add
      induction k with
      | zero => rfl
      | succ j ih =>
        show bar1Map f (bar1Add (bar1Nsmul j v) v) = bar1Add (bar1Nsmul j (bar1Map f v)) (bar1Map f v)
        rw [hm1]
        exact congrArg (fun t => bar1Add t (bar1Map f v)) ih
    rw [hd2_map, x.2, hns_map]⟩

/-- Functorial pushforward `H₂(f, Z/m) : H₂(A, Z/m) -> H₂(B, Z/m)`. -/
def h2Map {A B : AbGroup} {m : Nat} (f : AbHom A B) : H2 A m → H2 B m :=
  Quot.lift (fun x => Quot.mk _ (z2Map f x)) (by
    intro x y h
    induction h with
    | d3_zero a b c =>
      have hd3 : z2Map f (d3Cycle m a b c) = d3Cycle m (f.toFun a) (f.toFun b) (f.toFun c) := by
        apply Subtype.ext; apply Prod.ext
        · change bar2Add (bar2Add (bar2Gen (f.toFun b) (f.toFun c))
              (bar2Neg (bar2Gen (f.toFun (A.add a b)) (f.toFun c))))
            (bar2Add (bar2Gen (f.toFun a) (f.toFun (A.add b c)))
              (bar2Neg (bar2Gen (f.toFun a) (f.toFun b)))) =
            barD3 (f.toFun a) (f.toFun b) (f.toFun c)
          rw [f.map_add, f.map_add]; rfl
        · rfl
      rw [hd3]
      exact Quot.sound (H2Rel.d3_zero _ _ _)
    | mod_zero u =>
      have hmod : z2Map f (modCycle m u) = modCycle m (bar2Map f u) := by
        apply Subtype.ext; apply Prod.ext
        · have hns2 : ∀ k, bar2Map f (bar2Nsmul k u) = bar2Nsmul k (bar2Map f u) := by
            intro k
            have hm2 : ∀ x y : Bar2 A, bar2Map f (bar2Add x y) = bar2Add (bar2Map f x) (bar2Map f y) := (bar2MapHom f).map_add
            induction k with
            | zero => rfl
            | succ j ih =>
              show bar2Map f (bar2Add (bar2Nsmul j u) u) = bar2Add (bar2Nsmul j (bar2Map f u)) (bar2Map f u)
              rw [hm2]
              exact congrArg (fun t => bar2Add t (bar2Map f u)) ih
          exact hns2 m
        · show bar1Map f (barD2 u) = barD2 (bar2Map f u)
          have hm1 : ∀ x y : Bar1 A, bar1Map f (bar1Add x y) = bar1Add (bar1Map f x) (bar1Map f y) := (bar1MapHom f).map_add
          have hm1n : ∀ x : Bar1 A, bar1Map f (bar1Neg x) = bar1Neg (bar1Map f x) := (bar1MapHom f).map_neg
          have hdB : ∀ x y : Bar2 B, barD2 (bar2Add x y) = bar1Add (barD2 x) (barD2 y) := (barD2Hom B).map_add
          have hdBn : ∀ x : Bar2 B, barD2 (bar2Neg x) = bar1Neg (barD2 x) := (barD2Hom B).map_neg
          induction u using Quot.ind with
          | _ e =>
            induction e with
            | zero => rfl
            | gen a b =>
              show bar1Add (bar1Add (bar1Gen (f.toFun b)) (bar1Neg (bar1Gen (f.toFun (A.add a b)))))
                  (bar1Gen (f.toFun a)) =
                bar1Add (bar1Add (bar1Gen (f.toFun b)) (bar1Neg (bar1Gen (B.add (f.toFun a) (f.toFun b)))))
                  (bar1Gen (f.toFun a))
              rw [f.map_add]
            | add p q ih1 ih2 =>
              show bar1Map f (bar1Add (barD2 (Quot.mk _ p)) (barD2 (Quot.mk _ q))) =
                barD2 (bar2Add (bar2Map f (Quot.mk _ p)) (bar2Map f (Quot.mk _ q)))
              rw [hm1, hdB, ih1, ih2]
            | neg p ih =>
              show bar1Map f (bar1Neg (barD2 (Quot.mk _ p))) =
                barD2 (bar2Neg (bar2Map f (Quot.mk _ p)))
              rw [hm1n, hdBn, ih]
      rw [hmod]
      exact Quot.sound (H2Rel.mod_zero _)
    | add_cong _ _ ih1 ih2 =>
      have hadd : ∀ p q : Z2Mod A m, z2Map f (z2Add p q) = z2Add (z2Map f p) (z2Map f q) := by
        intro p q
        apply Subtype.ext; apply Prod.ext
        · exact (bar2MapHom f).map_add p.1.1 q.1.1
        · exact (bar1MapHom f).map_add p.1.2 q.1.2
      rw [hadd, hadd]
      show h2Add (Quot.mk _ _) (Quot.mk _ _) = h2Add (Quot.mk _ _) (Quot.mk _ _)
      rw [ih1, ih2]
    | neg_cong _ ih =>
      have hneg : ∀ p : Z2Mod A m, z2Map f (z2Neg p) = z2Neg (z2Map f p) := by
        intro p
        apply Subtype.ext; apply Prod.ext
        · exact (bar2MapHom f).map_neg p.1.1
        · exact (bar1MapHom f).map_neg p.1.2
      rw [hneg, hneg]
      exact congrArg h2Neg ih
    | refl _ => rfl)

/-- Pontryagin cycle `([a|b] - [b|a], 0)` in `Z2Mod A m`. -/
def pontryaginCycle {A : AbGroup} (m : Nat) (a b : A.Carrier) : Z2Mod A m :=
  ⟨(bar2Add (bar2Gen a b) (bar2Neg (bar2Gen b a)), bar1Zero A), by
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_comm : ∀ u v : Bar1 A, bar1Add u v = bar1Add v u := G.add_comm
    have hadd_assoc : ∀ u v w : Bar1 A, bar1Add (bar1Add u v) w = bar1Add u (bar1Add v w) := G.add_assoc
    have hns0 : bar1Nsmul m (bar1Zero A) = bar1Zero A := by
      induction m with
      | zero => rfl
      | succ k ih => show bar1Add (bar1Nsmul k (bar1Zero A)) (bar1Zero A) = bar1Zero A; rw [ih, hzero_add]
    have hadd_right_neg : ∀ u : Bar1 A, bar1Add u (bar1Neg u) = bar1Zero A :=
      fun u => Eq.trans (G.add_comm u (bar1Neg u)) (G.add_left_neg u)
    rw [hns0]
    have hd_add : ∀ u v : Bar2 A, barD2 (bar2Add u v) = bar1Add (barD2 u) (barD2 v) := (barD2Hom A).map_add
    have hd_neg : ∀ u : Bar2 A, barD2 (bar2Neg u) = bar1Neg (barD2 u) := (barD2Hom A).map_neg
    rw [hd_add, hd_neg]
    change bar1Add
      (bar1Add (bar1Add (bar1Gen b) (bar1Neg (bar1Gen (A.add a b)))) (bar1Gen a))
      (bar1Neg (bar1Add (bar1Add (bar1Gen a) (bar1Neg (bar1Gen (A.add b a)))) (bar1Gen b))) =
      bar1Zero A
    rw [A.add_comm b a]
    have hcomm : bar1Add (bar1Add (bar1Gen b) (bar1Neg (bar1Gen (A.add a b)))) (bar1Gen a) =
        bar1Add (bar1Add (bar1Gen a) (bar1Neg (bar1Gen (A.add a b)))) (bar1Gen b) := by
      rw [hadd_comm (bar1Gen b), hadd_assoc, hadd_comm (bar1Gen b),
          ← hadd_assoc, hadd_comm (bar1Neg _)]
    rw [hcomm, hadd_right_neg]⟩

/-- Canonical Bockstein map `β_A : H₂(A, Z/m) -> _m A`, sending `(z, w) ↦ eval(w)`. -/
def betaH2 (A : AbGroup) (m : Nat) : H2 A m → TorSub A m :=
  Quot.lift (fun x => ⟨bar1Eval x.1.2, by
    have heval_add : ∀ p q : Bar1 A, bar1Eval (bar1Add p q) = A.add (bar1Eval p) (bar1Eval q) := by
      intro p q
      induction p using Quot.ind with
      | _ a =>
        induction q using Quot.ind with
        | _ b => rfl
    have heval_neg : ∀ p : Bar1 A, bar1Eval (bar1Neg p) = A.neg (bar1Eval p) := by
      intro p
      induction p using Quot.ind with
      | _ a => rfl
    have heval_nsmul : ∀ k u, nsmul A k (bar1Eval u) = bar1Eval (bar1Nsmul k u) := by
      intro k u
      induction k with
      | zero => rfl
      | succ j ih =>
        show A.add (nsmul A j (bar1Eval u)) (bar1Eval u) = bar1Eval (bar1Add (bar1Nsmul j u) u)
        rw [heval_add, ih]
    have heval_d2 : ∀ z : Bar2 A, bar1Eval (barD2 z) = A.zero := by
      intro z
      induction z using Quot.ind with
      | _ e =>
        induction e with
        | zero => rfl
        | gen a b =>
          show A.add (A.add b (A.neg (A.add a b))) a = A.zero
          rw [A.add_comm b (A.neg (A.add a b)), A.add_assoc, A.add_comm b a, A.add_left_neg]
        | add u v ih1 ih2 =>
          show bar1Eval (bar1Add (barD2 (Quot.mk _ u)) (barD2 (Quot.mk _ v))) = A.zero
          rw [heval_add, ih1, ih2, A.zero_add]
        | neg u ih =>
          have hneg0 : A.neg A.zero = A.zero := by
            have h := A.add_left_neg A.zero; rw [A.add_comm, A.zero_add] at h; exact h
          show bar1Eval (bar1Neg (barD2 (Quot.mk _ u))) = A.zero
          rw [heval_neg, ih, hneg0]
    rw [heval_nsmul, ← x.2, heval_d2]⟩) (by
    intro x y h
    have heval_add : ∀ p q : Bar1 A, bar1Eval (bar1Add p q) = A.add (bar1Eval p) (bar1Eval q) := by
      intro p q
      induction p using Quot.ind with
      | _ a =>
        induction q using Quot.ind with
        | _ b => rfl
    have heval_neg : ∀ p : Bar1 A, bar1Eval (bar1Neg p) = A.neg (bar1Eval p) := by
      intro p
      induction p using Quot.ind with
      | _ a => rfl
    induction h with
    | d3_zero _ _ _ => rfl
    | mod_zero u =>
      apply Subtype.ext
      show bar1Eval (barD2 u) = A.zero
      induction u using Quot.ind with
      | _ e =>
        induction e with
        | zero => rfl
        | gen a b =>
          show A.add (A.add b (A.neg (A.add a b))) a = A.zero
          rw [A.add_comm b (A.neg (A.add a b)), A.add_assoc, A.add_comm b a, A.add_left_neg]
        | add p q ih1 ih2 =>
          show bar1Eval (bar1Add (barD2 (Quot.mk _ p)) (barD2 (Quot.mk _ q))) = A.zero
          rw [heval_add, ih1, ih2, A.zero_add]
        | neg p ih =>
          have hneg0 : A.neg A.zero = A.zero := by
            have h := A.add_left_neg A.zero; rw [A.add_comm, A.zero_add] at h; exact h
          show bar1Eval (bar1Neg (barD2 (Quot.mk _ p))) = A.zero
          rw [heval_neg, ih, hneg0]
    | add_cong _ _ ih1 ih2 =>
      apply Subtype.ext
      have h1 : bar1Eval _ = bar1Eval _ := congrArg Subtype.val ih1
      have h2 : bar1Eval _ = bar1Eval _ := congrArg Subtype.val ih2
      show bar1Eval (bar1Add _ _) = bar1Eval (bar1Add _ _)
      rw [heval_add, heval_add, h1, h2]
    | neg_cong _ ih =>
      apply Subtype.ext
      have h1 : bar1Eval _ = bar1Eval _ := congrArg Subtype.val ih
      show bar1Eval (bar1Neg _) = bar1Eval (bar1Neg _)
      rw [heval_neg, heval_neg, h1]
    | refl _ => rfl)

/-- The canonical bar 2-chain `c_m(a) = ∑_{k=0}^{m-1} [a | k • a]` in `B̄₂(A, Z)`. -/
def torChain (A : AbGroup) : Nat → A.Carrier → Bar2 A
  | 0, _ => bar2Zero A
  | k + 1, a => bar2Add (torChain A k a) (bar2Gen a (nsmul A k a))

/-- Canonical section `secH2 A m : _m A -> H₂(A, Z/m)`, sending `a ↦ (c_m(a), [a])`. -/
def secH2 (A : AbGroup) (m : Nat) (a : TorSub A m) : H2 A m :=
  Quot.mk _ ⟨(torChain A m a.1, bar1Gen a.1), by
    let G := bar1Group A
    have hzero_add : ∀ u : Bar1 A, bar1Add (bar1Zero A) u = u := G.zero_add
    have hadd_comm : ∀ u v : Bar1 A, bar1Add u v = bar1Add v u := G.add_comm
    have hadd_assoc : ∀ u v w : Bar1 A, bar1Add (bar1Add u v) w = bar1Add u (bar1Add v w) := G.add_assoc
    have hadd_left_neg : ∀ u : Bar1 A, bar1Add (bar1Neg u) u = bar1Zero A := G.add_left_neg
    have hadd_zero : ∀ u : Bar1 A, bar1Add u (bar1Zero A) = u :=
      fun u => Eq.trans (hadd_comm u (bar1Zero A)) (hzero_add u)
    have hneg_zero : bar1Neg (bar1Zero A) = bar1Zero A := by
      have h : bar1Add (bar1Neg (bar1Zero A)) (bar1Zero A) = bar1Zero A := hadd_left_neg (bar1Zero A)
      rw [hadd_zero] at h; exact h
    have hd_add : ∀ u v : Bar2 A, barD2 (bar2Add u v) = bar1Add (barD2 u) (barD2 v) := (barD2Hom A).map_add
    have hd : ∀ k, barD2 (torChain A k a.1) =
        bar1Add (bar1Nsmul k (bar1Gen a.1)) (bar1Neg (bar1Gen (nsmul A k a.1))) := by
      intro k
      induction k with
      | zero =>
        show bar1Zero A = bar1Add (bar1Zero A) (bar1Neg (bar1Gen A.zero))
        have h0 : bar1Gen A.zero = bar1Zero A := Quot.sound Bar1Rel.gen_zero
        rw [h0, hneg_zero, hzero_add]
      | succ j ih =>
        show barD2 (bar2Add (torChain A j a.1) (bar2Gen a.1 (nsmul A j a.1))) =
          bar1Add (bar1Add (bar1Nsmul j (bar1Gen a.1)) (bar1Gen a.1))
            (bar1Neg (bar1Gen (A.add (nsmul A j a.1) a.1)))
        rw [hd_add, ih]
        change bar1Add (bar1Add (bar1Nsmul j (bar1Gen a.1)) (bar1Neg (bar1Gen (nsmul A j a.1))))
            (bar1Add (bar1Add (bar1Gen (nsmul A j a.1)) (bar1Neg (bar1Gen (A.add a.1 (nsmul A j a.1)))))
              (bar1Gen a.1)) = _
        rw [A.add_comm a.1 (nsmul A j a.1)]
        rw [hadd_assoc (bar1Nsmul j (bar1Gen a.1)),
            ← hadd_assoc (bar1Neg (bar1Gen (nsmul A j a.1))),
            ← hadd_assoc (bar1Neg (bar1Gen (nsmul A j a.1))) (bar1Gen (nsmul A j a.1)),
            hadd_left_neg, hzero_add,
            hadd_comm (bar1Neg (bar1Gen (A.add (nsmul A j a.1) a.1))) (bar1Gen a.1),
            ← hadd_assoc]
    rw [hd m, a.2]
    have h0 : bar1Gen A.zero = bar1Zero A := Quot.sound Bar1Rel.gen_zero
    rw [h0, hneg_zero, hadd_zero]⟩

/-! ## 5. Concrete witness abelian groups: Z/2, Z/2 × Z/2, Z/3, Z/3 × Z/3 -/

/-- The cyclic group `Z/2` on `Bool`. -/
def z2Group : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg a := by cases a <;> rfl

/-- The Klein four-group `V₄ = Z/2 × Z/2` on `Bool × Bool`. -/
def v4Group : AbGroup where
  Carrier := Bool × Bool
  zero := (false, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg := id
  add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_left_neg a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

/-- The cyclic group `Z/3` on `Fin 3`. -/
def z3Group : AbGroup where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  add x y := ⟨(x.1 + y.1) % 3, Nat.mod_lt _ (by decide)⟩
  neg x := ⟨(3 - x.1) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc a b c := by revert a b c; decide
  zero_add a := by revert a; decide
  add_comm a b := by revert a b; decide
  add_left_neg a := by revert a; decide

/-- The elementary abelian group `Z/3 × Z/3` on `Fin 3 × Fin 3`. -/
def z3SqGroup : AbGroup where
  Carrier := Fin 3 × Fin 3
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  add x y := (z3Group.add x.1 y.1, z3Group.add x.2 y.2)
  neg x := (z3Group.neg x.1, z3Group.neg x.2)
  add_assoc a b c := by
    apply Prod.ext <;> exact z3Group.add_assoc _ _ _
  zero_add a := by
    apply Prod.ext <;> exact z3Group.zero_add _
  add_comm a b := by
    apply Prod.ext <;> exact z3Group.add_comm _ _
  add_left_neg a := by
    apply Prod.ext <;> exact z3Group.add_left_neg _

/-! ## 6. Cartan's functorial filtration in all degrees n ≥ 0 -/

/--
A cyclic summand specification `m : Nat`:
- `m = 0` represents the infinite cyclic group `Z` (so `C/2 = F₂`, `_2 C = 0`),
- `m > 0` even represents `Z/m` (so `C/2 = F₂`, `_2 C = F₂`),
- `m > 0` odd represents `Z/m` (so `C/2 = 0`, `_2 C = 0`).
-/
def cycHasMod2 (m : Nat) : Bool :=
  m == 0 || m % 2 == 0

def cycHasTor2 (m : Nat) : Bool :=
  m != 0 && m % 2 == 0

/--
Basis elements of the genuine Künneth mod-2 homology `H_n(⊕_{i=1}^r C_{m_i}, F₂)`
(computed from the tensor product of standard free resolutions `⊗_i (P_*(C_{m_i}) ⊗ F₂)`):
- for `m = 0` (`Z`), degrees `0, 1` have rank 1 (`d ≤ 1`),
- for `m > 0` even (`Z/m`), every degree `d ≥ 0` has rank 1,
- for `m > 0` odd (`Z/m`), only degree `d = 0` has rank 1.
-/
def cycDegValid (m d : Nat) : Bool :=
  if m == 0 then d <= 1
  else if m % 2 == 0 then true
  else d == 0

/-- Degree-`n` basis elements of `H_n(⊕ C_{m_i}, F₂)` as valid multi-degrees summing to `n`. -/
def KunnethBasis (L : List Nat) (n : Nat) : Type :=
  { ds : List Nat // ds.length = L.length ∧
    (List.zipWith cycDegValid L ds).all id = true ∧
    ds.foldl (· + ·) 0 = n }

/-- The Cartan divided-power weight of a multi-degree `ds`: `∑ ⌊d_i / 2⌋`. -/
def cartanWeight (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc + d / 2) 0

/-- The `k`-th Cartan filtration level `F_k H_n(⊕ C_{m_i}, F₂)` (`cartanWeight ≤ k`). -/
def CartanFilt (L : List Nat) (n k : Nat) : Type :=
  { x : KunnethBasis L n // cartanWeight x.1 ≤ k }

/-- The `k`-th Cartan associated graded basis `gr_k H_n(⊕ C_{m_i}, F₂)` (`cartanWeight = k`). -/
def CartanGr (L : List Nat) (n k : Nat) : Type :=
  { x : KunnethBasis L n // cartanWeight x.1 = k }

/-- Number of summands with nontrivial `A/2` (i.e. `dim_{F₂}(A/2)`). -/
def dimMod2 (L : List Nat) : Nat :=
  (L.filter cycHasMod2).length

/-- Number of summands with nontrivial `_2 A` (i.e. `dim_{F₂}(_2 A)`). -/
def dimTor2 (L : List Nat) : Nat :=
  (L.filter cycHasTor2).length

/-- Exterior basis `Λ^p(F₂^d)`: length-`d` bit-vectors of Hamming weight `p`. -/
def ExtBasis (d p : Nat) : Type :=
  { bs : List Bool // bs.length = d ∧ (bs.filter id).length = p }

/-- Divided-power basis `Γ^k(F₂^t)`: length-`t` exponent vectors summing to `k`. -/
def GammaBasis (t k : Nat) : Type :=
  { es : List Nat // es.length = t ∧ es.foldl (· + ·) 0 = k }

/-! ## 7. Main theorem -/

/--
Main theorem for MathOverflow 259816 (*Functorial description of mod-2 homology of an
abelian group `A` in terms of `A/2` and `_2 A`*):

1. **Universal natural maps and quadratic Pontryagin-square law at `p = 2`**:
   For every abelian group `A`, there exists a natural homomorphism
   `iota_A : Λ²(A/2) -> H₂(A, Z/2)` sending `a ∧ b` to `([a|b] - [b|a], 0)` such that:
   - `iota_A` and the Bockstein `betaH2 A 2 : H₂(A, Z/2) -> _2 A` are natural in `A`;
   - `betaH2 A 2 (iota_A x) = 0` for all `x ∈ Λ²(A/2)`;
   - `betaH2 A 2 (secH2 A 2 a) = a` for all `a ∈ _2 A` (surjectivity);
   - **Quadratic Pontryagin-square law**: for all `a, b ∈ _2 A`,
     `secH2 A 2 (a + b) = secH2 A 2 a + secH2 A 2 b + iota_A (a ∧ b)` in `H₂(A, Z/2)`.

2. **Unconditional non-functoriality obstruction at `p = 2`**:
   - There exists NO natural additive splitting `s : ∀ A, _2 A -> H₂(A, Z/2)` of `betaH2`;
   - Even without requiring compatibility with `iota` or `betaH2`, there exists NO natural
     family of additive bijections `Φ : ∀ A, H₂(A, Z/2) ≃ Λ²(A/2) × _2 A`.

3. **Sharp contrast with odd prime `p = 3`**:
   For every abelian group `A`, `secH2 A 3 : _3 A -> H₂(A, Z/3)` IS a natural additive
   splitting of `betaH2 A 3` (`secH2 A 3 (a + b) = secH2 A 3 a + secH2 A 3 b`), and on
   `Z/3 × Z/3` the exterior class `([ (1,0) | (0,1) ] - [ (0,1) | (1,0) ], 0)` is nonzero.

4. **Cartan's functorial filtration in all degrees `n ≥ 0` + non-degenerate witnesses**:
   - For every cyclic decomposition `L` and every `n, k : Nat`:
     * Exhaustiveness: every element of `KunnethBasis L n` has `cartanWeight ≤ n / 2`;
     * Associated graded isomorphism depending ONLY on `dimMod2 L = dim(A/2)` and
       `dimTor2 L = dim(_2 A)`:
       `CartanGr L n k ≃ ExtBasis (dimMod2 L) (n - 2 * k) × GammaBasis (dimTor2 L) k`
       whenever `2 * k ≤ n`, and `CartanGr L n k → False` when `n < 2 * k`;
   - Non-degenerate witnesses:
     * `Z/2`: `secH2 z2Group 2 1 ≠ 0` and `∀ x : Ext2 z2Group 2, x = 0`;
     * `Z/2 × Z/2`: `pontryaginCycle 2 (1,0) (0,1)` represents a nonzero class in `H₂(V₄, Z/2)`;
     * `Z/3` at `p = 2`: every `a : TorSub z3Group 2` satisfies `a.1 = 0`.
-/
theorem main :
    -- (1) Universal natural maps, complex property, surjectivity, and quadratic Pontryagin law at p = 2
    (∃ iota : ∀ (A : AbGroup), Ext2 A 2 → H2 A 2,
      (∀ A a b, iota A (ext2Wedge 2 a b) = Quot.mk _ (pontryaginCycle 2 a b)) ∧
      (∀ A x y, iota A (ext2Add x y) = h2Add (iota A x) (iota A y)) ∧
      (∀ A B (f : AbHom A B) x, h2Map f (iota A x) = iota B (ext2Map f x)) ∧
      (∀ A B (f : AbHom A B) x, torMap f (betaH2 A 2 x) = betaH2 B 2 (h2Map f x)) ∧
      (∀ A x, betaH2 A 2 (iota A x) = torZero A 2) ∧
      (∀ A a, betaH2 A 2 (secH2 A 2 a) = a) ∧
      (∀ A (a b : TorSub A 2),
        secH2 A 2 (torAdd a b) =
          h2Add (h2Add (secH2 A 2 a) (secH2 A 2 b)) (iota A (ext2Wedge 2 a.1 b.1)))) ∧
    -- (2) Unconditional non-functoriality obstruction at p = 2
    ((¬ ∃ s : ∀ (A : AbGroup), TorSub A 2 → H2 A 2,
        (∀ A a, betaH2 A 2 (s A a) = a) ∧
        (∀ A a b, s A (torAdd a b) = h2Add (s A a) (s A b)) ∧
        (∀ A B (f : AbHom A B) a, h2Map f (s A a) = s B (torMap f a))) ∧
     (¬ ∃ Φ : ∀ (A : AbGroup), H2 A 2 ≃ Ext2 A 2 × TorSub A 2,
        (∀ A x y, Φ A (h2Add x y) =
          (ext2Add (Φ A x).1 (Φ A y).1, torAdd (Φ A x).2 (Φ A y).2)) ∧
        (∀ A B (f : AbHom A B) x,
          Φ B (h2Map f x) = (ext2Map f (Φ A x).1, torMap f (Φ A x).2)))) ∧
    -- (3) Sharp contrast at odd prime p = 3: natural additive splitting for all abelian groups
    ((∀ A a, betaH2 A 3 (secH2 A 3 a) = a) ∧
     (∀ A (a b : TorSub A 3),
       secH2 A 3 (torAdd a b) = h2Add (secH2 A 3 a) (secH2 A 3 b)) ∧
     (∀ A B (f : AbHom A B) a, h2Map f (secH2 A 3 a) = secH2 B 3 (torMap f a)) ∧
     (Quot.mk (H2Rel z3SqGroup 3)
        (pontryaginCycle 3 (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩)) ≠
      h2Zero z3SqGroup 3)) ∧
    -- (4) Cartan's functorial filtration in all degrees n ≥ 0 + non-degenerate witnesses
    ((∀ L n (x : KunnethBasis L n), cartanWeight x.1 ≤ n / 2) ∧
     (∀ L n k, 2 * k ≤ n →
       Nonempty (CartanGr L n k ≃
         ExtBasis (dimMod2 L) (n - 2 * k) × GammaBasis (dimTor2 L) k)) ∧
     (∀ L n k, n < 2 * k → CartanGr L n k → False) ∧
     (secH2 z2Group 2 ⟨true, rfl⟩ ≠ h2Zero z2Group 2) ∧
     (∀ x : Ext2 z2Group 2, x = ext2Zero z2Group 2) ∧
     (Quot.mk (H2Rel v4Group 2) (pontryaginCycle 2 (true, false) (false, true)) ≠
       h2Zero v4Group 2) ∧
     (∀ a : TorSub z3Group 2, a.1 = z3Group.zero)) := by
  sorry

end OMA.S_mo_259816
