import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_419650

/-!
# Fundamental Group of a Galois Category via Pro-Representability (`mo-419650`)

We formalize the pro-representability proof (SGA 1, Exposé V) that the fundamental
group `Aut(F)` of a Galois category `(C, F)` is a profinite group — an inverse
limit of finite groups:
1. For a small category `C` and a finite-set-valued fibre functor `F : C → FinSet`
   pro-represented by a cofiltered inverse system `(P_i, φ_{ij}, a_i)_{i ∈ I}` of
   Galois objects (meaning `Aut_C(P_i)` acts simply transitively on the finite set
   `F(P_i)` via evaluation at `a_i`), we show:
   - Each `Aut_C(P_i)` is finite (`Equiv (AutObj C (P_i)) (Fin (card (P_i)))`),
     and the transition morphisms `φ_{ij} : P_j → P_i` induce an inverse system of
     finite groups `(Aut_C(P_i)ᵒᵖ, π_{ij})`.
   - Every natural endomorphism `σ ∈ End(F)` is automatically a natural automorphism
     (invertible in `End(F)`).
   - There is an explicit group isomorphism `Aut(F) ≃* lim_← Aut_C(P_i)ᵒᵖ`, proving
     that `Aut(F)` is profinite, and for every object `X : C.Obj`, the action of
     `Aut(F)` on the finite fibre `F(X)` factors through a finite quotient `Aut_C(P_i)ᵒᵖ`.
2. Non-degenerate positive witness (`dyadicGaloisCat`): the 2-adic tower of finite
   cyclic coverings `Z/2^n Z` with fibre functor `F(n) = Fin (2^n)`. It forms a
   pro-representing Galois system whose fundamental group `Aut(F) ≅ Z_2` is an
   infinite profinite group with unbounded finite quotients `|Aut(P_n)| = 2^n`.
3. Non-degenerate negative witness (`nonGaloisCat`): a representable (hence
   pro-representable) finite-set-valued fibre functor whose representing object
   is NOT Galois, admitting a non-invertible natural endomorphism (`End(F) ≠ Aut(F)`).
-/

/-! ## Part 1: Categories, Finite-Set Fibre Functors, Natural Endomorphisms & Automorphisms -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- An automorphism of an object `X` in a category `C`. -/
structure AutObj (C : SmallCat) (X : C.Obj) where
  hom : C.Hom X X
  inv : C.Hom X X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id X

/-- Identity automorphism of `X`. -/
def AutObj.refl (C : SmallCat) (X : C.Obj) : AutObj C X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

/-- Composition of automorphisms of `X`. -/
def AutObj.mul {C : SmallCat} {X : C.Obj} (g h : AutObj C X) : AutObj C X where
  hom := C.comp g.hom h.hom
  inv := C.comp h.inv g.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc h.hom, h.hom_inv, C.id_comp, g.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc g.inv, g.inv_hom, C.id_comp, h.inv_hom]

/-- Inverse of an automorphism of `X`. -/
def AutObj.symm {C : SmallCat} {X : C.Obj} (g : AutObj C X) : AutObj C X where
  hom := g.inv
  inv := g.hom
  hom_inv := g.inv_hom
  inv_hom := g.hom_inv

/-- A finite-set-valued fibre functor `F : C → FinSet`, represented by `obj X := Fin (card X)`. -/
structure FinSetFunctor (C : SmallCat) where
  card : C.Obj → Nat
  map : ∀ {X Y : C.Obj}, C.Hom X Y → Fin (card X) → Fin (card Y)
  map_id : ∀ (X : C.Obj) (x : Fin (card X)), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (x : Fin (card X)),
    map (C.comp g f) x = map g (map f x)

/-- A natural endomorphism `σ : F ⇒ F`. -/
structure NatEnd {C : SmallCat} (F : FinSetFunctor C) where
  app : ∀ (X : C.Obj), Fin (F.card X) → Fin (F.card X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (x : Fin (F.card X)),
    app Y (F.map f x) = F.map f (app X x)

/-- Identity natural endomorphism. -/
def NatEnd.id {C : SmallCat} (F : FinSetFunctor C) : NatEnd F where
  app _ x := x
  nat _ _ := rfl

/-- Composition of natural endomorphisms. -/
def NatEnd.comp {C : SmallCat} {F : FinSetFunctor C} (σ τ : NatEnd F) : NatEnd F where
  app X x := σ.app X (τ.app X x)
  nat f x := by
    rw [τ.nat f x, σ.nat f (τ.app _ x)]

/-- A natural automorphism of `F` (element of the fundamental group `Aut(F)`). -/
structure NatAut {C : SmallCat} (F : FinSetFunctor C) where
  toEnd : NatEnd F
  invEnd : NatEnd F
  left_inv : ∀ (X : C.Obj) (x : Fin (F.card X)), invEnd.app X (toEnd.app X x) = x
  right_inv : ∀ (X : C.Obj) (x : Fin (F.card X)), toEnd.app X (invEnd.app X x) = x

/-- Identity natural automorphism. -/
def NatAut.id {C : SmallCat} (F : FinSetFunctor C) : NatAut F where
  toEnd := NatEnd.id F
  invEnd := NatEnd.id F
  left_inv _ _ := rfl
  right_inv _ _ := rfl

/-- Group multiplication in `Aut(F)`. -/
def NatAut.mul {C : SmallCat} {F : FinSetFunctor C} (σ τ : NatAut F) : NatAut F where
  toEnd := σ.toEnd.comp τ.toEnd
  invEnd := τ.invEnd.comp σ.invEnd
  left_inv X x := by
    dsimp [NatEnd.comp]
    rw [σ.left_inv, τ.left_inv]
  right_inv X x := by
    dsimp [NatEnd.comp]
    rw [τ.right_inv, σ.right_inv]

/-- Group inverse in `Aut(F)`. -/
def NatAut.inv {C : SmallCat} {F : FinSetFunctor C} (σ : NatAut F) : NatAut F where
  toEnd := σ.invEnd
  invEnd := σ.toEnd
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-! ## Part 2: Directed Preorders, Finite Group Inverse Systems, and Profinite Groups -/

/-- A directed preorder indexing an inverse system. -/
structure DirectedIdx where
  Idx : Type
  le : Idx → Idx → Prop
  le_refl : ∀ i : Idx, le i i
  le_trans : ∀ {i j k : Idx}, le i j → le j k → le i k
  directed : ∀ i j : Idx, ∃ k : Idx, le i k ∧ le j k

/-- A finite group (explicitly witnessed by a bijection with `Fin card`). -/
structure FinGroup where
  Carrier : Type
  card : Nat
  equivFin : Equiv Carrier (Fin card)
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

/-- A homomorphism of finite groups. -/
structure FinGroupHom (G H : FinGroup) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- An inverse system of finite groups indexed by a directed preorder `I`. -/
structure FinGroupInvSys (I : DirectedIdx) where
  grp : I.Idx → FinGroup
  trans : ∀ {i j : I.Idx}, I.le i j → FinGroupHom (grp j) (grp i)
  trans_refl : ∀ (i : I.Idx) (x : (grp i).Carrier), (trans (I.le_refl i)).toFun x = x
  trans_comp : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (x : (grp k).Carrier),
    (trans hij).toFun ((trans hjk).toFun x) = (trans (I.le_trans hij hjk)).toFun x

/-- The inverse limit (profinite group) `lim_← G_i` of a finite group inverse system. -/
structure ProfiniteLimit {I : DirectedIdx} (S : FinGroupInvSys I) where
  val : ∀ i : I.Idx, (S.grp i).Carrier
  compat : ∀ {i j : I.Idx} (h : I.le i j), (S.trans h).toFun (val j) = val i

/-- Identity element in `lim_← G_i`. -/
def ProfiniteLimit.one {I : DirectedIdx} (S : FinGroupInvSys I) : ProfiniteLimit S where
  val i := (S.grp i).one
  compat h := (S.trans h).map_one

/-- Componentwise multiplication in `lim_← G_i`. -/
def ProfiniteLimit.mul {I : DirectedIdx} {S : FinGroupInvSys I}
    (x y : ProfiniteLimit S) : ProfiniteLimit S where
  val i := (S.grp i).mul (x.val i) (y.val i)
  compat h := by
    rw [(S.trans h).map_mul, x.compat h, y.compat h]

/-- Componentwise inverse in `lim_← G_i`. -/
def ProfiniteLimit.inv {I : DirectedIdx} {S : FinGroupInvSys I}
    (x : ProfiniteLimit S) : ProfiniteLimit S where
  val i := (S.grp i).inv (x.val i)
  compat {i j} h := by
    have hmul : (S.grp i).mul ((S.trans h).toFun ((S.grp j).inv (x.val j))) (x.val i) =
        (S.grp i).one := by
      rw [← x.compat h, ← (S.trans h).map_mul, (S.grp j).inv_mul, (S.trans h).map_one]
    have h1 := congrArg (fun t => (S.grp i).mul t ((S.grp i).inv (x.val i))) hmul
    rw [(S.grp i).mul_assoc, (S.grp i).mul_inv, (S.grp i).mul_one, (S.grp i).one_mul] at h1
    exact h1

/-- A group isomorphism between `NatAut F` and a profinite limit `ProfiniteLimit S`. -/
structure AutProfiniteIso {C : SmallCat} (F : FinSetFunctor C)
    {I : DirectedIdx} (S : FinGroupInvSys I) where
  equiv : Equiv (NatAut F) (ProfiniteLimit S)
  map_one : equiv.toFun (NatAut.id F) = ProfiniteLimit.one S
  map_mul : ∀ σ τ : NatAut F,
    equiv.toFun (σ.mul τ) = (equiv.toFun σ).mul (equiv.toFun τ)

/-! ## Part 3: Pro-Representing Galois Systems -/

/-- A pro-representing system of Galois objects for a fibre functor `F : C → FinSet`
(SGA 1, Exposé V):
- `(P_i, trans_{ij})` is a cofiltered inverse system in `C` with compatible basepoints
  `pt_i ∈ F(P_i)`.
- `F` is pro-represented by `(P_i, pt_i)`: every `x ∈ F(X)` is realized by a morphism
  `repHom X x : P_{repIdx X x} → X` sending `pt` to `x`, and any two morphisms
  `f : P_i → X`, `g : P_j → X` agreeing on basepoints equalize at some `k ≥ i, j`.
- Each `P_i` is a Galois object: `Aut_C(P_i)` acts simply transitively on `F(P_i)`
  via evaluation at `pt_i`, and for `i ≤ j` every `g ∈ Aut_C(P_j)` descends uniquely
  along `trans_{ij}` to an automorphism of `P_i` (automatic from Galois normality). -/
structure ProGaloisSystem (C : SmallCat) (F : FinSetFunctor C) where
  I : DirectedIdx
  P : I.Idx → C.Obj
  trans : ∀ {i j : I.Idx}, I.le i j → C.Hom (P j) (P i)
  trans_refl : ∀ i : I.Idx, trans (I.le_refl i) = C.id (P i)
  trans_comp : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k),
    C.comp (trans hij) (trans hjk) = trans (I.le_trans hij hjk)
  pt : ∀ i : I.Idx, Fin (F.card (P i))
  pt_compat : ∀ {i j : I.Idx} (h : I.le i j), F.map (trans h) (pt j) = pt i
  -- Pro-representability:
  repIdx : ∀ (X : C.Obj), Fin (F.card X) → I.Idx
  repHom : ∀ (X : C.Obj) (x : Fin (F.card X)), C.Hom (P (repIdx X x)) X
  rep_eval : ∀ (X : C.Obj) (x : Fin (F.card X)),
    F.map (repHom X x) (pt (repIdx X x)) = x
  rep_unique : ∀ {X : C.Obj} {i j : I.Idx} (f : C.Hom (P i) X) (g : C.Hom (P j) X),
    F.map f (pt i) = F.map g (pt j) →
    ∃ (k : I.Idx) (hi : I.le i k) (hj : I.le j k),
      C.comp f (trans hi) = C.comp g (trans hj)
  -- Galois object property (simple transitivity of Aut(P_i) on F(P_i)):
  galoisAct : ∀ (i : I.Idx), Fin (F.card (P i)) → AutObj C (P i)
  galoisAct_eval : ∀ (i : I.Idx) (y : Fin (F.card (P i))),
    F.map (galoisAct i y).hom (pt i) = y
  galoisAct_unique : ∀ (i : I.Idx) (g : AutObj C (P i)) (y : Fin (F.card (P i))),
    F.map g.hom (pt i) = y → g = galoisAct i y
  -- Galois normality along transition maps:
  trans_equivariant : ∀ {i j : I.Idx} (h : I.le i j) (g : AutObj C (P j)),
    C.comp (trans h) g.hom =
      C.comp (galoisAct i (F.map (trans h) (F.map g.hom (pt j)))).hom (trans h)

/-- A fibre functor `F` is merely pro-representable (without requiring Galois objects). -/
structure ProRepSystem (C : SmallCat) (F : FinSetFunctor C) where
  I : DirectedIdx
  P : I.Idx → C.Obj
  trans : ∀ {i j : I.Idx}, I.le i j → C.Hom (P j) (P i)
  trans_refl : ∀ i : I.Idx, trans (I.le_refl i) = C.id (P i)
  trans_comp : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k),
    C.comp (trans hij) (trans hjk) = trans (I.le_trans hij hjk)
  pt : ∀ i : I.Idx, Fin (F.card (P i))
  pt_compat : ∀ {i j : I.Idx} (h : I.le i j), F.map (trans h) (pt j) = pt i
  repIdx : ∀ (X : C.Obj), Fin (F.card X) → I.Idx
  repHom : ∀ (X : C.Obj) (x : Fin (F.card X)), C.Hom (P (repIdx X x)) X
  rep_eval : ∀ (X : C.Obj) (x : Fin (F.card X)),
    F.map (repHom X x) (pt (repIdx X x)) = x
  rep_unique : ∀ {X : C.Obj} {i j : I.Idx} (f : C.Hom (P i) X) (g : C.Hom (P j) X),
    F.map f (pt i) = F.map g (pt j) →
    ∃ (k : I.Idx) (hi : I.le i k) (hj : I.le j k),
      C.comp f (trans hi) = C.comp g (trans hj)

/-- Continuous factorization of the `Aut(F)` action on a finite fibre `F(X)` through
a single finite quotient `S.grp i` of the profinite group `lim_← S`. -/
def ActionFactorsThroughFinite {C : SmallCat} (F : FinSetFunctor C)
    {I : DirectedIdx} (S : FinGroupInvSys I) (iso : AutProfiniteIso F S) : Prop :=
  ∀ (X : C.Obj) (x : Fin (F.card X)),
    ∃ (i : I.Idx) (act : (S.grp i).Carrier → Fin (F.card X)),
      ∀ (σ : NatAut F), σ.toEnd.app X x = act ((iso.equiv.toFun σ).val i)

/-! ## Part 4: Non-Degenerate Positive Witness (`dyadicGaloisCat`, `Aut(F) ≅ Z_2`) -/

/-- The 2-adic tower Galois category:
objects are `n : Nat` (representing the finite `Z/2^n Z`-torsor `Fin (2^n)`),
morphisms `n → m` exist for `m ≤ n` and are parameterized by shifts `c : Fin (2^m)`
representing `x ↦ (x + c) mod 2^m`. -/
def dyadicGaloisCat : SmallCat where
  Obj := Nat
  Hom n m := PLift (m ≤ n) × Fin (2 ^ m)
  id n := ⟨PLift.up (Nat.le_refl n), ⟨0, Nat.pow_pos (by decide)⟩⟩
  comp {_ _ m} g f :=
    ⟨PLift.up (Nat.le_trans g.1.down f.1.down),
     ⟨(f.2.1 + g.2.1) % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩
  id_comp {_ m} f := by
    rcases f with ⟨⟨h⟩, ⟨c, hc⟩⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp
      exact Nat.mod_eq_of_lt hc
  comp_id {_ m} f := by
    rcases f with ⟨⟨h⟩, ⟨c, hc⟩⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp
      rw [Nat.zero_add, Nat.mod_eq_of_lt hc]
  comp_assoc {_ _ _ m} h g f := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp
      have hpow : 2 ^ m ∣ 2 ^ _ := Nat.pow_dvd_pow 2 h.1.down
      have hmod : ((f.2.1 + g.2.1) % 2 ^ _) % 2 ^ m = (f.2.1 + g.2.1) % 2 ^ m :=
        Nat.mod_mod_of_dvd (f.2.1 + g.2.1) hpow
      rw [Nat.add_mod f.2.1 ((g.2.1 + h.2.1) % 2 ^ m), Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((f.2.1 + g.2.1) % 2 ^ _), hmod, ← Nat.add_mod, Nat.add_assoc]

/-- Fibre functor `F(n) = Fin (2^n)` on `dyadicGaloisCat`. -/
def dyadicFibreFunctor : FinSetFunctor dyadicGaloisCat where
  card (n : Nat) := 2 ^ n
  map {_} {m : Nat} f x := ⟨(x.1 + f.2.1) % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  map_id (_ : Nat) x := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt x.2
  map_comp {_} {k : Nat} {m : Nat} g f x := by
    apply Fin.ext
    dsimp [dyadicGaloisCat]
    have hpow : 2 ^ m ∣ 2 ^ k := Nat.pow_dvd_pow 2 g.1.down
    have hmod : ((x.1 + f.2.1) % 2 ^ k) % 2 ^ m = (x.1 + f.2.1) % 2 ^ m :=
      Nat.mod_mod_of_dvd (x.1 + f.2.1) hpow
    rw [Nat.add_mod x.1 ((f.2.1 + g.2.1) % 2 ^ m), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((x.1 + f.2.1) % 2 ^ k), hmod, ← Nat.add_mod, Nat.add_assoc]

/-! ## Part 5: Non-Degenerate Negative Witness (`nonGaloisCat`, `End(F) ≠ Aut(F)`) -/

/-- A one-object category whose endomorphism monoid is `(Bool, &&)` (with `true = id`,
`false` an idempotent non-invertible morphism). -/
def nonGaloisCat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp g f := g && f
  id_comp f := Bool.true_and f
  comp_id f := Bool.and_true f
  comp_assoc h g f := Bool.and_assoc h g f

/-- The representable fibre functor `Hom(⋆, -) : nonGaloisCat → FinSet` (card 2). -/
def nonGaloisFibre : FinSetFunctor nonGaloisCat where
  card _ := 2
  map (f : Bool) x :=
    if f then x
    else ⟨0, by decide⟩
  map_id _ _ := rfl
  map_comp g f x := by
    cases g <;> cases f <;> rfl

/-! ## Part 6: Main Theorem -/

/--
**Fundamental Group of a Galois Category is Profinite via Pro-Representability (`mo-419650`)**:
1. **Pro-Representability ⇒ Profiniteness**: Given any small category `C`, finite-set
   fibre functor `F : C → FinSet`, and pro-representing Galois system `G : ProGaloisSystem C F`:
   - Every natural endomorphism `σ : NatEnd F` is automatically invertible (admits a
     two-sided inverse in `NatEnd F`).
   - There exists an inverse system `S` of finite groups indexed by `G.I` with
     `(S.grp i).card = F.card (G.P i)` (realizing `Aut_C(G.P i)ᵒᵖ`) and an explicit
     group isomorphism `iso : AutProfiniteIso F S` (`Aut(F) ≃* lim_← Aut_C(P_i)ᵒᵖ`).
   - The canonical action of `Aut(F)` on every finite fibre `F(X)` factors continuously
     through a single finite quotient `S.grp i` (`ActionFactorsThroughFinite F S iso`).
2. **Non-Degenerate Positive Witness (`dyadicGaloisCat`, `Aut(F) ≅ Z_2`)**:
   `dyadicFibreFunctor` admits a `ProGaloisSystem` whose fundamental group `Aut(F)`
   is isomorphic to an inverse limit of finite groups of unbounded sizes `2^n` and
   possesses a non-trivial automorphism (`∃ σ : NatAut dyadicFibreFunctor, σ ≠ NatAut.id _`).
3. **Non-Degenerate Negative Witness (`nonGaloisCat`, Necessity of Galois Objects)**:
   `nonGaloisFibre` admits a `ProRepSystem` (it is representable, hence pro-representable),
   yet admits a non-invertible natural endomorphism (`End(F) ≠ Aut(F)`), and therefore
   admits NO `ProGaloisSystem`.
-/
theorem main :
    (∀ (C : SmallCat) (F : FinSetFunctor C) (G : ProGaloisSystem C F),
      (∀ σ : NatEnd F, ∃ τ : NatEnd F,
        (∀ X x, τ.app X (σ.app X x) = x) ∧ (∀ X x, σ.app X (τ.app X x) = x)) ∧
      ∃ (S : FinGroupInvSys G.I) (iso : AutProfiniteIso F S),
        (∀ i : G.I.Idx, (S.grp i).card = F.card (G.P i)) ∧
        ActionFactorsThroughFinite F S iso) ∧
    (∃ (G : ProGaloisSystem dyadicGaloisCat dyadicFibreFunctor)
       (S : FinGroupInvSys G.I) (iso : AutProfiniteIso dyadicFibreFunctor S),
      (∀ n : Nat, ∃ i : G.I.Idx, (S.grp i).card = 2 ^ n) ∧
      ∃ σ : NatAut dyadicFibreFunctor, σ ≠ NatAut.id dyadicFibreFunctor) ∧
    (Nonempty (ProRepSystem nonGaloisCat nonGaloisFibre) ∧
      (∃ σ : NatEnd nonGaloisFibre,
        ¬ ∃ τ : NatEnd nonGaloisFibre, ∀ X x, σ.app X (τ.app X x) = x) ∧
      IsEmpty (ProGaloisSystem nonGaloisCat nonGaloisFibre)) := by
  sorry

end OMA.S_mo_419650
