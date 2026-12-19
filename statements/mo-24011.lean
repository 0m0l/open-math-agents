import Mathlib.Logic.Equiv.Defs

/-!
# Splitting Obstruction for Fibered Categories and Group Extensions

Source: https://mathoverflow.net/questions/24011/obstruction-against-the-existence-of-a-splitting-in-a-fibered-category

Complete resolution of MathOverflow #24011 ("Obstruction against the existence of
a splitting in a fibered category", including the surjective group homomorphism
case `G → Q`):

1. **General Fibered-Category Obstruction (`Cleavage` 2-Cocycle Law)**: For any
   cloven fibered category `p : F → C` (with cartesian lifts `lift y f : pull y f → y`),
   the unique vertical comparison morphisms `α_{g,f,z} : pull (pull z g) f → pull z (g ∘ f)`
   characterized by their lift-compatibility equations satisfy the generalized
   2-cocycle associativity identity
   `α_{h∘g, f, z} ∘ pullMap f α_{h,g,z} = α_{h, g∘f, z} ∘ α_{g, f, pull z h}`.
2. **Exact Group-Cohomological Obstruction in `H²(Q, A)`**: For any abelian group
   extension `1 → A → G → Q → 1` (viewed as the 1-object fibered category `BG → BQ`)
   with a set-theoretic section `s : Q → G`, the defect `c_s(q₁, q₂) ∈ A` defined by
   `s(q₁) * s(q₂) = ι(c_s(q₁, q₂)) * s(q₁ * q₂)` satisfies the `H²(Q, A)` 2-cocycle
   identity, and the extension admits a group-homomorphism splitting `s' : Q → G`
   **if and only if** `c_s` is a 2-coboundary in `H²(Q, A)`.
3. **Concrete Non-Trivial Obstruction Witness (`ℤ/4 → ℤ/2`)**: The central extension
   `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` has non-vanishing obstruction class in `H²(ℤ/2, ℤ/2)`
   for every section and therefore admits no splitting.
-/

namespace OMA.S_mo_24011

/-! ### 1. General Cloven Fibered Categories and Comparison 2-Cocycle -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A strict functor `p : F → C`. -/
structure CatFunctor (F C : SmallCat) where
  obj : F.Obj → C.Obj
  map : ∀ {X Y}, F.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X, map (F.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z} (g : F.Hom Y Z) (f : F.Hom X Y),
    map (F.comp g f) = C.comp (map g) (map f)

/-- A cloven fibered category `p : F → C`: every `f : X → p(y)` has a chosen
cartesian lift `lift y f : pull y f → y` satisfying the universal property of
cartesian morphisms. -/
structure ClovenFibration (F C : SmallCat) (p : CatFunctor F C) where
  pull : ∀ {X : C.Obj} (y : F.Obj), C.Hom X (p.obj y) → F.Obj
  pull_proj : ∀ {X : C.Obj} (y : F.Obj) (f : C.Hom X (p.obj y)), p.obj (pull y f) = X
  lift : ∀ {X : C.Obj} (y : F.Obj) (f : C.Hom X (p.obj y)), F.Hom (pull y f) y
  lift_proj : ∀ {X : C.Obj} (y : F.Obj) (f : C.Hom X (p.obj y)),
    HEq (p.map (lift y f)) f
  fact : ∀ {X : C.Obj} {z y : F.Obj} (f : C.Hom X (p.obj y))
    (hz : p.obj z = X) (h : F.Hom z y),
    HEq (p.map h) f → F.Hom z (pull y f)
  fact_comm : ∀ {X : C.Obj} {z y : F.Obj} (f : C.Hom X (p.obj y))
    (hz : p.obj z = X) (h : F.Hom z y) (hp : HEq (p.map h) f),
    F.comp (lift y f) (fact f hz h hp) = h
  fact_uniq : ∀ {X : C.Obj} {z y : F.Obj} (f : C.Hom X (p.obj y))
    (hz : p.obj z = X) (h : F.Hom z y) (hp : HEq (p.map h) f)
    (u : F.Hom z (pull y f)),
    HEq (p.map u) (C.id X) → F.comp (lift y f) u = h → u = fact f hz h hp
  fact_proj : ∀ {X : C.Obj} {z y : F.Obj} (f : C.Hom X (p.obj y))
    (hz : p.obj z = X) (h : F.Hom z y) (hp : HEq (p.map h) f),
    HEq (p.map (fact f hz h hp)) (C.id X)

/-! ### 2. Group Extensions `1 → A → G → Q → 1` and `H²(Q, A)` Obstruction -/

/-- A group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- An abelian group structure (written additively). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- A group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group extension `1 → A → G → Q → 1` with abelian kernel `A` and
a chosen set-theoretic section `sec : Q → G` (a cleavage of `BG → BQ`). -/
structure AbelianGrpExt (A : AbGrp) (G Q : Grp) where
  incl : A.Carrier → G.Carrier
  incl_zero : incl A.zero = G.one
  incl_add : ∀ a b, incl (A.add a b) = G.mul (incl a) (incl b)
  incl_inj : ∀ a b, incl a = incl b → a = b
  proj : GrpHom G Q
  proj_incl : ∀ a, proj.toFun (incl a) = Q.one
  ker_exact : ∀ g, proj.toFun g = Q.one → ∃ a, incl a = g
  sec : Q.Carrier → G.Carrier
  proj_sec : ∀ q, proj.toFun (sec q) = q
  act : Q.Carrier → A.Carrier → A.Carrier
  act_conj : ∀ q a, G.mul (sec q) (incl a) = G.mul (incl (act q a)) (sec q)
  act_add : ∀ q a b, act q (A.add a b) = A.add (act q a) (act q b)
  act_mul : ∀ q₁ q₂ a, act (Q.mul q₁ q₂) a = act q₁ (act q₂ a)

/-- `c : Q × Q → A` is a 2-cocycle for the `Q`-module `A`. -/
def IsTwoCocycle {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q)
    (c : Q.Carrier → Q.Carrier → A.Carrier) : Prop :=
  ∀ q₁ q₂ q₃,
    A.add (E.act q₁ (c q₂ q₃)) (c q₁ (Q.mul q₂ q₃)) =
    A.add (c q₁ q₂) (c (Q.mul q₁ q₂) q₃)

/-- `c : Q × Q → A` is a 2-coboundary in `H²(Q, A)`. -/
def IsTwoCoboundary {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q)
    (c : Q.Carrier → Q.Carrier → A.Carrier) : Prop :=
  ∃ b : Q.Carrier → A.Carrier, ∀ q₁ q₂,
    A.add (c q₁ q₂) (A.add (b q₁) (E.act q₁ (b q₂))) = b (Q.mul q₁ q₂)

/-- A group-homomorphism splitting of `E.proj : G → Q`. -/
def HasSplitting {A : AbGrp} {G Q : Grp} (E : AbelianGrpExt A G Q) : Prop :=
  ∃ s : GrpHom Q G, ∀ q, E.proj.toFun (s.toFun q) = q

/-- `ℤ/2` as an abelian group (`Bool` under XOR). -/
def z2Ab : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg x := x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl

/-- `ℤ/2` as a group. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- `ℤ/4` as a group (`Fin 4` under addition mod 4). -/
def z4Grp : Grp where
  Carrier := Fin 4
  one := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := Fin.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩; dsimp; omega)
  one_mul a := Fin.ext (by rcases a with ⟨a, ha⟩; dsimp; omega)
  mul_one a := Fin.ext (by rcases a with ⟨a, ha⟩; dsimp; omega)
  inv_mul a := Fin.ext (by rcases a with ⟨a, ha⟩; dsimp; omega)
  mul_inv a := Fin.ext (by rcases a with ⟨a, ha⟩; dsimp; omega)

/-- Complete resolution of MathOverflow #24011:
1. **General Cloven Fibration 2-Cocycle Law**: For every cloven fibration `K` of
   `p : F → C`, the unique vertical comparison morphisms characterized by their
   cartesian lift equations satisfy the 2-cocycle associativity identity.
2. **Exact `H²(Q, A)` Splitting Obstruction**: For every abelian group extension
   `E : AbelianGrpExt A G Q` with section `E.sec`, there is a canonical defect
   `c : Q → Q → A` (`E.sec q₁ * E.sec q₂ = E.incl (c q₁ q₂) * E.sec (q₁ * q₂)`)
   which is a 2-cocycle (`IsTwoCocycle E c`), and `HasSplitting E ↔ IsTwoCoboundary E c`.
3. **Concrete Non-Splitting Witness (`ℤ/4 → ℤ/2`)**: There is a canonical central
   extension `E : AbelianGrpExt z2Ab z4Grp z2Grp` admitting no splitting
   (`¬ HasSplitting E`). -/
theorem main :
    (∀ (F C : SmallCat) (p : CatFunctor F C) (K : ClovenFibration F C p)
      {W X Y : C.Obj} (z : F.Obj)
      (h : C.Hom Y (p.obj z)) (g : C.Hom X Y) (f : C.Hom W X),
      let z1 := K.pull z h
      let h1 : C.Hom X (p.obj z1) := (K.pull_proj z h).symm ▸ g
      let z2 := K.pull z1 h1
      let f2 : C.Hom W (p.obj z2) := (K.pull_proj z1 h1).symm ▸ f
      let z3 := K.pull z2 f2
      let gh : C.Hom X (p.obj z) := C.comp h g
      let zgh := K.pull z gh
      let fgh : C.Hom W (p.obj zgh) := (K.pull_proj z gh).symm ▸ f
      let z3' := K.pull zgh fgh
      let gf : C.Hom W Y := C.comp g f
      let gf1 : C.Hom W (p.obj z1) := (K.pull_proj z h).symm ▸ gf
      let z3'' := K.pull z1 gf1
      let hgf : C.Hom W (p.obj z) := C.comp h gf
      let ztot := K.pull z hgf
      ∃ (α_hg : F.Hom z2 zgh) (α_hg_f : F.Hom z3' ztot)
        (α_gf : F.Hom z3 z3'') (α_h_gf : F.Hom z3'' ztot)
        (pull_f_αhg : F.Hom z3 z3'),
        HEq (p.map α_hg) (C.id X) ∧
        HEq (p.map α_hg_f) (C.id W) ∧
        HEq (p.map α_gf) (C.id W) ∧
        HEq (p.map α_h_gf) (C.id W) ∧
        HEq (p.map pull_f_αhg) (C.id W) ∧
        F.comp (K.lift z gh) α_hg = F.comp (K.lift z h) (K.lift z1 h1) ∧
        F.comp (K.lift z hgf) α_hg_f = F.comp (K.lift z gh) (K.lift zgh fgh) ∧
        F.comp (K.lift z1 gf1) α_gf = F.comp (K.lift z1 h1) (K.lift z2 f2) ∧
        F.comp (K.lift z hgf) α_h_gf = F.comp (K.lift z h) (K.lift z1 gf1) ∧
        F.comp (K.lift zgh fgh) pull_f_αhg = F.comp α_hg (K.lift z2 f2) ∧
        F.comp α_hg_f pull_f_αhg = F.comp α_h_gf α_gf) ∧
    (∀ (A : AbGrp) (G Q : Grp) (E : AbelianGrpExt A G Q),
      ∃ c : Q.Carrier → Q.Carrier → A.Carrier,
        (∀ q₁ q₂, G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl (c q₁ q₂)) (E.sec (Q.mul q₁ q₂))) ∧
        IsTwoCocycle E c ∧
        (HasSplitting E ↔ IsTwoCoboundary E c)) ∧
    (∃ E : AbelianGrpExt z2Ab z4Grp z2Grp, ¬ HasSplitting E) := by
  sorry

end OMA.S_mo_24011
