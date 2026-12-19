import Mathlib.Init

/-!
# MathOverflow 403448: In search of lost graded rings

We formalize the 3×2 commutative diagram of skeletal monoidal groupoids and braided strong
monoidal functors from MathOverflow 403448 ("In search of lost graded rings"):

  ℕ_disc ──→ ℤ_disc
    │           │
    ↓           ↓
    𝔹   ──→ τ_{≤1} Ω²S²
    │           │
    ↓           ↓
    𝔽   ──→ τ_{≤1} 𝕊

together with:
1. Full braided/symmetric monoidal groupoid and 2-group structures on all six categories
   (with Artin braid groups `B_n`, symmetric groups `Σ_n`, `τ_{≤1} Ω²S²` having `π₀ = π₁ = ℤ`
   and braiding `c(m,n) = m*n`, and `τ_{≤1} 𝕊` having `π₀ = ℤ`, `π₁ = ℤ/2ℤ`, and symmetry
   `c(m,n) = m*n mod 2`), plus strict non-symmetry of `τ_{≤1} Ω²S²` and non-triviality of `τ_{≤1} 𝕊`.
2. All seven braided/monoidal functors (`writhe : B_n → ℤ`, `braidToPerm : B_n → Σ_n`,
   `permSign : Σ_n → ℤ/2ℤ`, parity `ℤ → ℤ/2ℤ`, and inclusions) and exact commutativity of
   both squares in the 3×2 diagram.
3. Universal properties of `τ_{≤1} Ω²S²` as the free braided 2-group on a point and of
   `τ_{≤1} 𝕊` as the free symmetric 2-group (Picard groupoid) on a point.
4. Classification of `τ_{≤1} Ω²S²`-graded braided-commutative `k`-algebras (`a·b = q^{|a||b|} b·a`):
   - Specialization at `q = 1` recovers ordinary `ℤ_disc`-graded commutative algebras;
   - Specialization at `q = -1` recovers `τ_{≤1} 𝕊`-graded supercommutative algebras;
   - Double-braiding obstruction: `(q^{2mn} - 1) · (a · b) = 0` for all `a ∈ A_m, b ∈ A_n`;
   - Collapse over `ℤ`: since `ℤ× = {±1}`, every `τ_{≤1} Ω²S²`-graded braided-commutative
     `ℤ`-algebra is either ordinary commutative or supercommutative (explaining why these
     graded rings are "lost" over `ℤ`);
   - Genuine non-collapsed witness over `ℤ/5ℤ` with `q = 2 ∈ (ℤ/5ℤ)×`: an explicit 4-dimensional
     `τ_{≤1} Ω²S²`-graded braided-commutative algebra that is neither ordinary commutative nor
     supercommutative.
-/

namespace OMA.S_mo_403448

/-! ## Section 1: Commutative Rings, Units, and Integer Powers -/

/-- A commutative ring with `1`, defined from first principles. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A multiplicative unit in a commutative ring `k`. -/
structure UnitElem (k : CommRing) where
  val : k.Carrier
  inv : k.Carrier
  mul_inv : k.mul val inv = k.one

/-- The trivial unit `1 ∈ k×`. -/
def unitOne (k : CommRing) : UnitElem k where
  val := k.one
  inv := k.one
  mul_inv := k.one_mul k.one

/-- The sign unit `-1 ∈ k×`. -/
def unitNegOne (k : CommRing) : UnitElem k where
  val := k.neg k.one
  inv := k.neg k.one
  mul_inv := by
    have h0 : ∀ x : k.Carrier, k.mul k.zero x = k.zero := fun x => by
      have h1 : k.add (k.mul k.zero x) (k.mul k.zero x) = k.mul k.zero x := by
        rw [k.mul_comm k.zero x, ← k.left_distrib, k.zero_add, k.mul_comm]
      have h2 := congrArg (k.add (k.neg (k.mul k.zero x))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    have hneg : ∀ x y : k.Carrier, k.mul (k.neg x) y = k.neg (k.mul x y) := fun x y => by
      have h1 : k.add (k.mul (k.neg x) y) (k.mul x y) = k.zero := by
        rw [k.mul_comm (k.neg x) y, k.mul_comm x y, ← k.left_distrib, k.add_left_neg,
            k.mul_comm, h0]
      have h2 := congrArg (fun t => k.add t (k.neg (k.mul x y))) h1
      rw [k.add_assoc, k.add_comm (k.mul x y), k.add_left_neg, k.add_comm _ k.zero,
          k.zero_add, k.zero_add] at h2
      exact h2
    have hnn : ∀ x : k.Carrier, k.neg (k.neg x) = x := fun x => by
      have h1 := congrArg (fun t => k.add t x) (k.add_left_neg (k.neg x))
      rw [k.add_assoc, k.add_left_neg, k.add_comm _ k.zero, k.zero_add, k.zero_add] at h1
      exact h1
    rw [hneg, k.one_mul, hnn]

/-- Natural-number powers in `k`. -/
def npow (k : CommRing) (x : k.Carrier) : Nat → k.Carrier
  | 0 => k.one
  | n + 1 => k.mul x (npow k x n)

/-- Integer powers of a unit `u ∈ k×`. -/
def zpow (k : CommRing) (u : UnitElem k) : Int → k.Carrier
  | Int.ofNat n => npow k u.val n
  | Int.negSucc n => npow k u.inv (n + 1)

/-- The ring of integers `ℤ`. -/
def intCommRing : CommRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- The finite field `ℤ/5ℤ` as a commutative ring. -/
def zmod5CommRing : CommRing where
  Carrier := Fin 5
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c; apply Fin.ext; dsimp only; omega
  zero_add := fun a => by
    cases a; apply Fin.ext; dsimp only; omega
  add_comm := fun a b => by
    cases a; cases b; apply Fin.ext; dsimp only; omega
  add_left_neg := fun a => by
    cases a; apply Fin.ext; dsimp only; omega
  mul_assoc := fun a b c => by
    cases a; cases b; cases c; apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := fun a => by
    cases a; apply Fin.ext; dsimp only; rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
  mul_comm := fun a b => by
    cases a; cases b; apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  left_distrib := fun a b c => by
    cases a; cases b; cases c; apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

/-- The non-sign unit `q = 2 ∈ (ℤ/5ℤ)×` (with inverse `3`). -/
def zmod5Unit2 : UnitElem zmod5CommRing where
  val := ⟨2, by omega⟩
  inv := ⟨3, by omega⟩
  mul_inv := by apply Fin.ext; decide

/-! ## Section 2: Skeletal Monoidal Groupoids, Braidings, and Functors -/

/-- Reindexing an element along an equality of indices. -/
def reidx {ι : Type} (F : ι → Type) {a b : ι} (h : a = b) (x : F a) : F b :=
  h ▸ x

/-- A skeletal monoidal groupoid: objects form a commutative monoid `(Ob, +, 0)`,
morphisms are automorphisms `Aut x` on each object `x`, with a monoidal product
`tensor : Aut x → Aut y → Aut (add x y)` and a braiding `braid x y : Aut (add x y)`
representing `x ⊗ y → y ⊗ x`. -/
structure SkeletalMonoidalGroupoid where
  Ob : Type
  zeroOb : Ob
  addOb : Ob → Ob → Ob
  addOb_assoc : ∀ a b c, addOb (addOb a b) c = addOb a (addOb b c)
  zeroOb_add : ∀ a, addOb zeroOb a = a
  addOb_zero : ∀ a, addOb a zeroOb = a
  addOb_comm : ∀ a b, addOb a b = addOb b a
  Aut : Ob → Type
  id : (x : Ob) → Aut x
  comp : {x : Ob} → Aut x → Aut x → Aut x
  inv : {x : Ob} → Aut x → Aut x
  tensor : {x y : Ob} → Aut x → Aut y → Aut (addOb x y)
  braid : (x y : Ob) → Aut (addOb x y)

/-- Groupoid and monoidal axioms for a `SkeletalMonoidalGroupoid`. -/
def IsValidMonoidalGroupoid (M : SkeletalMonoidalGroupoid) : Prop :=
  (∀ x (f : M.Aut x), M.comp (M.id x) f = f) ∧
  (∀ x (f : M.Aut x), M.comp f (M.id x) = f) ∧
  (∀ x (f g h : M.Aut x), M.comp (M.comp f g) h = M.comp f (M.comp g h)) ∧
  (∀ x (f : M.Aut x), M.comp (M.inv f) f = M.id x) ∧
  (∀ x (f : M.Aut x), M.comp f (M.inv f) = M.id x) ∧
  (∀ x y, M.tensor (M.id x) (M.id y) = M.id (M.addOb x y)) ∧
  (∀ x y (f₁ g₁ : M.Aut x) (f₂ g₂ : M.Aut y),
    M.tensor (M.comp f₁ g₁) (M.comp f₂ g₂) = M.comp (M.tensor f₁ f₂) (M.tensor g₁ g₂)) ∧
  (∀ x y z (f : M.Aut x) (g : M.Aut y) (h : M.Aut z),
    reidx M.Aut (M.addOb_assoc x y z) (M.tensor (M.tensor f g) h) =
      M.tensor f (M.tensor g h)) ∧
  (∀ x (f : M.Aut x), reidx M.Aut (M.zeroOb_add x) (M.tensor (M.id M.zeroOb) f) = f) ∧
  (∀ x (f : M.Aut x), reidx M.Aut (M.addOb_zero x) (M.tensor f (M.id M.zeroOb)) = f)

/-- Braiding axioms (naturality and both hexagons) for a `SkeletalMonoidalGroupoid`. -/
def IsBraided (M : SkeletalMonoidalGroupoid) : Prop :=
  (∀ x y (f : M.Aut x) (g : M.Aut y),
    M.comp (reidx M.Aut (M.addOb_comm y x) (M.tensor g f)) (M.braid x y) =
      M.comp (M.braid x y) (M.tensor f g)) ∧
  (∀ x y z,
    M.braid x (M.addOb y z) =
      M.comp
        (reidx M.Aut (by rw [← M.addOb_assoc, M.addOb_comm y x, M.addOb_assoc] :
          M.addOb y (M.addOb x z) = M.addOb x (M.addOb y z))
          (M.tensor (M.id y) (M.braid x z)))
        (reidx M.Aut (M.addOb_assoc x y z) (M.tensor (M.braid x y) (M.id z)))) ∧
  (∀ x y z,
    M.braid (M.addOb x y) z =
      M.comp
        (reidx M.Aut (by rw [M.addOb_assoc x z y, M.addOb_comm z y, ← M.addOb_assoc] :
          M.addOb (M.addOb x z) y = M.addOb (M.addOb x y) z)
          (M.tensor (M.braid x z) (M.id y)))
        (reidx M.Aut (M.addOb_assoc x y z).symm (M.tensor (M.id x) (M.braid y z))))

/-- Symmetry axiom: `c_{y,x} ∘ c_{x,y} = id_{x+y}`. -/
def IsSymmetric (M : SkeletalMonoidalGroupoid) : Prop :=
  ∀ x y, M.comp (reidx M.Aut (M.addOb_comm y x) (M.braid y x)) (M.braid x y) = M.id (M.addOb x y)

/-- 2-group axiom: every object has a tensor inverse. -/
def Is2Group (M : SkeletalMonoidalGroupoid) : Prop :=
  ∀ x : M.Ob, ∃ y : M.Ob, M.addOb x y = M.zeroOb

/-- A strict monoidal functor between skeletal monoidal groupoids. -/
structure MonoidalFunctor (M₁ M₂ : SkeletalMonoidalGroupoid) where
  mapOb : M₁.Ob → M₂.Ob
  mapZero : mapOb M₁.zeroOb = M₂.zeroOb
  mapAdd : ∀ x y, mapOb (M₁.addOb x y) = M₂.addOb (mapOb x) (mapOb y)
  mapAut : {x : M₁.Ob} → M₁.Aut x → M₂.Aut (mapOb x)

/-- Monoidal functoriality axioms. -/
def IsMonoidalFunctor {M₁ M₂ : SkeletalMonoidalGroupoid}
    (F : MonoidalFunctor M₁ M₂) : Prop :=
  (∀ x, F.mapAut (M₁.id x) = M₂.id (F.mapOb x)) ∧
  (∀ x (f g : M₁.Aut x), F.mapAut (M₁.comp f g) = M₂.comp (F.mapAut f) (F.mapAut g)) ∧
  (∀ x y (f : M₁.Aut x) (g : M₁.Aut y),
    reidx M₂.Aut (F.mapAdd x y) (F.mapAut (M₁.tensor f g)) =
      M₂.tensor (F.mapAut f) (F.mapAut g))

/-- Braided monoidal functor axiom: preserves the braiding. -/
def PreservesBraiding {M₁ M₂ : SkeletalMonoidalGroupoid}
    (F : MonoidalFunctor M₁ M₂) : Prop :=
  ∀ x y, reidx M₂.Aut (F.mapAdd x y) (F.mapAut (M₁.braid x y)) =
    M₂.braid (F.mapOb x) (F.mapOb y)

/-- Composition of monoidal functors. -/
def MonoidalFunctor.comp {M₁ M₂ M₃ : SkeletalMonoidalGroupoid}
    (G : MonoidalFunctor M₂ M₃) (F : MonoidalFunctor M₁ M₂) : MonoidalFunctor M₁ M₃ where
  mapOb := fun x => G.mapOb (F.mapOb x)
  mapZero := by rw [F.mapZero, G.mapZero]
  mapAdd := fun x y => by rw [F.mapAdd, G.mapAdd]
  mapAut := fun f => G.mapAut (F.mapAut f)

/-- Extensional equality of monoidal functors. -/
def MonoidalFunctor.Eqv {M₁ M₂ : SkeletalMonoidalGroupoid}
    (F G : MonoidalFunctor M₁ M₂) : Prop :=
  ∃ hOb : ∀ x, F.mapOb x = G.mapOb x,
    ∀ x (f : M₁.Aut x), reidx M₂.Aut (hOb x) (F.mapAut f) = G.mapAut f

/-! ## Section 3: The Six Categories in the 3×2 Diagram -/

/-- (1,1) `ℕ_disc`: the discrete monoidal category on `ℕ`. -/
def NDisc : SkeletalMonoidalGroupoid where
  Ob := Nat
  zeroOb := 0
  addOb := Nat.add
  addOb_assoc := Nat.add_assoc
  zeroOb_add := Nat.zero_add
  addOb_zero := Nat.add_zero
  addOb_comm := Nat.add_comm
  Aut := fun _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  inv := fun _ => PUnit.unit
  tensor := fun _ _ => PUnit.unit
  braid := fun _ _ => PUnit.unit

/-- (1,2) `ℤ_disc`: the discrete 2-group on `ℤ`. -/
def ZDisc : SkeletalMonoidalGroupoid where
  Ob := Int
  zeroOb := 0
  addOb := Int.add
  addOb_assoc := Int.add_assoc
  zeroOb_add := Int.zero_add
  addOb_zero := Int.add_zero
  addOb_comm := Int.add_comm
  Aut := fun _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  inv := fun _ => PUnit.unit
  tensor := fun _ _ => PUnit.unit
  braid := fun _ _ => PUnit.unit

/-- Artin braid words on `n` strands: signed generators `(i, true) = σ_i`, `(i, false) = σ_i⁻¹`. -/
abbrev BraidWord (n : Nat) : Type := List (Fin (n - 1) × Bool)

/-- Equivalence relation generated by free-group cancellation, far commutativity, and Artin
braid relations on `n` strands. -/
inductive BraidRel (n : Nat) : BraidWord n → BraidWord n → Prop
  | refl (w : BraidWord n) : BraidRel n w w
  | symm {w₁ w₂ : BraidWord n} : BraidRel n w₁ w₂ → BraidRel n w₂ w₁
  | trans {w₁ w₂ w₃ : BraidWord n} : BraidRel n w₁ w₂ → BraidRel n w₂ w₃ → BraidRel n w₁ w₃
  | cong_append {u₁ u₂ v₁ v₂ : BraidWord n} :
      BraidRel n u₁ u₂ → BraidRel n v₁ v₂ → BraidRel n (u₁ ++ v₁) (u₂ ++ v₂)
  | inv_right (i : Fin (n - 1)) : BraidRel n [(i, true), (i, false)] []
  | inv_left (i : Fin (n - 1)) : BraidRel n [(i, false), (i, true)] []
  | far_comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
      BraidRel n [(i, true), (j, true)] [(j, true), (i, true)]
  | artin (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      BraidRel n [(i, true), (j, true), (i, true)] [(j, true), (i, true), (j, true)]

/-- The Artin braid group `B_n` on `n` strands. -/
def Braid (n : Nat) : Type := Quot (BraidRel n)

/-- Word-level inverse of a braid word. -/
def braidWordInv {n : Nat} : BraidWord n → BraidWord n
  | [] => []
  | (i, s) :: rest => braidWordInv rest ++ [(i, !s)]

/-- Word-level disjoint union (tensor product) of braid words. -/
def braidWordTensor {a b : Nat} (w₁ : BraidWord a) (w₂ : BraidWord b) : BraidWord (a + b) :=
  w₁.map (fun p => (⟨p.1.val, by omega⟩, p.2)) ++
  w₂.map (fun p => (⟨a + p.1.val, by omega⟩, p.2))

/-- Single-strand pass moving strand `k` over `b` strands to its right:
`[σ_{k+b-1}, ..., σ_{k+1}, σ_k]`. -/
def singlePassWord {n : Nat} (k : Nat) : (b : Nat) → k + b < n → BraidWord n
  | 0, _ => []
  | b + 1, h =>
    (⟨k + b, by omega⟩, true) :: singlePassWord k b (by omega)

/-- Canonical block-crossing braid word `β_{a,b}` on `a + b` strands. -/
def blockBraidWord (a b : Nat) : BraidWord (a + b) :=
  match a with
  | 0 => []
  | a' + 1 =>
    singlePassWord 0 b (by omega) ++
    (blockBraidWord a' b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2))

/-- Composition in `B_n` via quotient lift of word concatenation. -/
def braidComp {n : Nat} (x y : Braid n) : Braid n :=
  Quot.lift
    (fun w₁ => Quot.lift (fun w₂ => Quot.mk (BraidRel n) (w₁ ++ w₂))
      (fun _ _ h => Quot.sound (BraidRel.cong_append (BraidRel.refl w₁) h)) y)
    (fun w₁ w₁' h => by
      refine Quot.inductionOn y (fun w₂ => ?_)
      exact Quot.sound (BraidRel.cong_append h (BraidRel.refl w₂)))
    x

/-- Inverse in `B_n`. -/
def braidInv {n : Nat} (x : Braid n) : Braid n :=
  Quot.lift (fun w => Quot.mk (BraidRel n) (braidWordInv w))
    (fun _ _ h => Quot.sound (by
      have hinv_app : ∀ u v : BraidWord n, braidWordInv (u ++ v) = braidWordInv v ++ braidWordInv u := by
        intro u v
        induction u with
        | nil => simp [braidWordInv]
        | cons p u ih =>
          rcases p with ⟨i, s⟩
          simp [braidWordInv, ih, List.append_assoc]
      induction h with
      | refl w => exact BraidRel.refl _
      | symm _ ih => exact BraidRel.symm ih
      | trans _ _ ih₁ ih₂ => exact BraidRel.trans ih₁ ih₂
      | cong_append _ _ ih₁ ih₂ =>
        rw [hinv_app, hinv_app]
        exact BraidRel.cong_append ih₂ ih₁
      | inv_right i =>
        dsimp [braidWordInv]
        exact BraidRel.inv_right i
      | inv_left i =>
        dsimp [braidWordInv]
        exact BraidRel.inv_left i
      | far_comm i j hij =>
        dsimp [braidWordInv]
        have hswap_ji : BraidRel n [(i, false), (j, false)]
            ([(j, false), (i, false)] ++ ([(i, true), (j, true)] ++ [(i, false), (j, false)])) := by
          have hcancel : BraidRel n ([(j, false)] ++ ([(i, false), (i, true)] ++ [(j, true)])) [] := by
            have s1 : BraidRel n ([(j, false)] ++ ([(i, false), (i, true)] ++ [(j, true)]))
                ([(j, false)] ++ ([] ++ [(j, true)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_left i) (BraidRel.refl _))
            exact BraidRel.trans s1 (BraidRel.inv_left j)
          have s2 := BraidRel.cong_append (BraidRel.symm hcancel) (BraidRel.refl [(i, false), (j, false)])
          simpa using s2
        have hstepD : BraidRel n ([(j, false), (i, false)] ++ ([(j, true), (i, true)] ++ [(i, false), (j, false)]))
            [(j, false), (i, false)] := by
          have hcancel : BraidRel n ([(j, true)] ++ ([(i, true), (i, false)] ++ [(j, false)])) [] := by
            have s1 : BraidRel n ([(j, true)] ++ ([(i, true), (i, false)] ++ [(j, false)]))
                ([(j, true)] ++ ([] ++ [(j, false)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_right i) (BraidRel.refl _))
            exact BraidRel.trans s1 (BraidRel.inv_right j)
          have s2 := BraidRel.cong_append (BraidRel.refl [(j, false), (i, false)]) hcancel
          simpa using s2
        have hstepE : BraidRel n [(i, false), (j, false)] [(j, false), (i, false)] :=
          BraidRel.trans hswap_ji
            (BraidRel.trans
              (BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.far_comm i j hij) (BraidRel.refl _)))
              hstepD)
        exact BraidRel.symm hstepE
      | artin i j hij =>
        dsimp [braidWordInv]
        have hL : BraidRel n [(i, false), (j, false), (i, false)]
            ([(j, false), (i, false), (j, false)] ++
              ([(j, true), (i, true), (j, true)] ++ [(i, false), (j, false), (i, false)])) := by
          have hc : BraidRel n ([(j, false), (i, false), (j, false)] ++ [(j, true), (i, true), (j, true)]) [] := by
            have s1 : BraidRel n ([(j, false), (i, false)] ++ ([(j, false), (j, true)] ++ [(i, true), (j, true)]))
                ([(j, false), (i, false)] ++ ([] ++ [(i, true), (j, true)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_left j) (BraidRel.refl _))
            have s2 : BraidRel n ([(j, false)] ++ ([(i, false), (i, true)] ++ [(j, true)]))
                ([(j, false)] ++ ([] ++ [(j, true)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_left i) (BraidRel.refl _))
            exact BraidRel.trans s1 (BraidRel.trans s2 (BraidRel.inv_left j))
          have s3 := BraidRel.cong_append (BraidRel.symm hc) (BraidRel.refl [(i, false), (j, false), (i, false)])
          simpa using s3
        have hM : BraidRel n
            ([(j, false), (i, false), (j, false)] ++
              ([(j, true), (i, true), (j, true)] ++ [(i, false), (j, false), (i, false)]))
            ([(j, false), (i, false), (j, false)] ++
              ([(i, true), (j, true), (i, true)] ++ [(i, false), (j, false), (i, false)])) :=
          BraidRel.cong_append (BraidRel.refl _)
            (BraidRel.cong_append (BraidRel.symm (BraidRel.artin i j hij)) (BraidRel.refl _))
        have hR : BraidRel n
            ([(j, false), (i, false), (j, false)] ++
              ([(i, true), (j, true), (i, true)] ++ [(i, false), (j, false), (i, false)]))
            [(j, false), (i, false), (j, false)] := by
          have hc : BraidRel n ([(i, true), (j, true), (i, true)] ++ [(i, false), (j, false), (i, false)]) [] := by
            have s1 : BraidRel n ([(i, true), (j, true)] ++ ([(i, true), (i, false)] ++ [(j, false), (i, false)]))
                ([(i, true), (j, true)] ++ ([] ++ [(j, false), (i, false)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_right i) (BraidRel.refl _))
            have s2 : BraidRel n ([(i, true)] ++ ([(j, true), (j, false)] ++ [(i, false)]))
                ([(i, true)] ++ ([] ++ [(i, false)])) :=
              BraidRel.cong_append (BraidRel.refl _)
                (BraidRel.cong_append (BraidRel.inv_right j) (BraidRel.refl _))
            exact BraidRel.trans s1 (BraidRel.trans s2 (BraidRel.inv_right i))
          have s3 := BraidRel.cong_append (BraidRel.refl [(j, false), (i, false), (j, false)]) hc
          simpa using s3
        exact BraidRel.trans hL (BraidRel.trans hM hR))) x

/-- Tensor product of braids `B_a × B_b → B_{a+b}`. -/
def braidTensor {a b : Nat} (x : Braid a) (y : Braid b) : Braid (a + b) :=
  have braidWord_map_shift_rel : ∀ {m n : Nat} (off : Nat) (_hoff : off + m ≤ n)
      {w₁ w₂ : BraidWord m}, BraidRel m w₁ w₂ →
      BraidRel n
        (w₁.map (fun p => (⟨off + p.1.val, by omega⟩, p.2)))
        (w₂.map (fun p => (⟨off + p.1.val, by omega⟩, p.2))) := by
    intro m n off hoff w₁ w₂ h
    induction h with
    | refl w => exact BraidRel.refl _
    | symm _ ih => exact BraidRel.symm ih
    | trans _ _ ih₁ ih₂ => exact BraidRel.trans ih₁ ih₂
    | cong_append _ _ ih₁ ih₂ =>
      rw [List.map_append, List.map_append]
      exact BraidRel.cong_append ih₁ ih₂
    | inv_right i => exact BraidRel.inv_right ⟨off + i.val, by omega⟩
    | inv_left i => exact BraidRel.inv_left ⟨off + i.val, by omega⟩
    | far_comm i j hij =>
      exact BraidRel.far_comm ⟨off + i.val, by omega⟩ ⟨off + j.val, by omega⟩ (by dsimp only; omega)
    | artin i j hij =>
      exact BraidRel.artin ⟨off + i.val, by omega⟩ ⟨off + j.val, by omega⟩ (by dsimp only; omega)
  Quot.lift
    (fun w₁ => Quot.lift (fun w₂ => Quot.mk (BraidRel (a + b)) (braidWordTensor w₁ w₂))
      (fun w₂ w₂' h₂ => by
        apply Quot.sound
        dsimp [braidWordTensor]
        exact BraidRel.cong_append (BraidRel.refl _)
          (braidWord_map_shift_rel a (by omega) h₂)) y)
    (fun w₁ w₁' h₁ => by
      refine Quot.inductionOn y (fun w₂ => ?_)
      apply Quot.sound
      dsimp [braidWordTensor]
      have h0 := braidWord_map_shift_rel (m := a) (n := a + b) 0 (by omega) h₁
      have hsimp : ∀ w : BraidWord a,
          w.map (fun p : Fin (a - 1) × Bool => ((⟨0 + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)) =
          w.map (fun p : Fin (a - 1) × Bool => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)) := by
        intro w; induction w with
        | nil => rfl
        | cons p ws ih =>
          simp only [List.map_cons, Nat.zero_add]
      rw [hsimp w₁, hsimp w₁'] at h0
      exact BraidRel.cong_append h0 (BraidRel.refl _))
    x

/-- (2,1) `𝔹`: the free braided monoidal category on a point (Artin braid groups `B_n`). -/
def BraidCat : SkeletalMonoidalGroupoid where
  Ob := Nat
  zeroOb := 0
  addOb := Nat.add
  addOb_assoc := Nat.add_assoc
  zeroOb_add := Nat.zero_add
  addOb_zero := Nat.add_zero
  addOb_comm := Nat.add_comm
  Aut := Braid
  id := fun n => Quot.mk (BraidRel n) []
  comp := braidComp
  inv := braidInv
  tensor := braidTensor
  braid := fun a b => Quot.mk (BraidRel (a + b)) (blockBraidWord a b)

/-- (2,2) `τ_{≤1} Ω²S²`: the free braided 2-group on a point, with `π₀ = ℤ`, `π₁ = ℤ`,
and braiding `c(m, n) = m * n ∈ ℤ`. -/
def FreeBraided2Grp : SkeletalMonoidalGroupoid where
  Ob := Int
  zeroOb := 0
  addOb := Int.add
  addOb_assoc := Int.add_assoc
  zeroOb_add := Int.zero_add
  addOb_zero := Int.add_zero
  addOb_comm := Int.add_comm
  Aut := fun _ => Int
  id := fun _ => 0
  comp := Int.add
  inv := Int.neg
  tensor := Int.add
  braid := fun m n => m * n

/-- A bijection `Fin n ≃ Fin n` (element of the symmetric group `Σ_n`). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation. -/
def Perm.id (n : Nat) : Perm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations. -/
def Perm.comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun i => by rw [τ.right_inv, σ.right_inv]

/-- Inverse permutation. -/
def Perm.inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Block direct sum (tensor product) of permutations `Σ_a × Σ_b → Σ_{a+b}`. -/
def Perm.tensor {a b : Nat} (σ : Perm a) (τ : Perm b) : Perm (a + b) where
  toFun := fun i =>
    if h : i.val < a then
      ⟨(σ.toFun ⟨i.val, h⟩).val, by omega⟩
    else
      ⟨a + (τ.toFun ⟨i.val - a, by omega⟩).val, by omega⟩
  invFun := fun i =>
    if h : i.val < a then
      ⟨(σ.invFun ⟨i.val, h⟩).val, by omega⟩
    else
      ⟨a + (τ.invFun ⟨i.val - a, by omega⟩).val, by omega⟩
  left_inv := fun i => by
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : (σ.toFun ⟨i.val, h⟩).val < a := (σ.toFun ⟨i.val, h⟩).isLt
      simp only [dif_pos h, dif_pos h1]
      exact Fin.ext (by dsimp only; exact congrArg Fin.val (σ.left_inv ⟨i.val, h⟩))
    · have h1 : ¬ (a + (τ.toFun ⟨i.val - a, by omega⟩).val < a) := by omega
      simp only [dif_neg h, dif_neg h1]
      apply Fin.ext
      have hfin : (⟨a + (τ.toFun ⟨i.val - a, by omega⟩).val - a, by omega⟩ : Fin b) =
          τ.toFun ⟨i.val - a, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 := congrArg (fun x => (τ.invFun x).val) hfin
      have h3 := congrArg Fin.val (τ.left_inv ⟨i.val - a, by omega⟩)
      dsimp only at h2 h3 ⊢
      omega
  right_inv := fun i => by
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : (σ.invFun ⟨i.val, h⟩).val < a := (σ.invFun ⟨i.val, h⟩).isLt
      simp only [dif_pos h, dif_pos h1]
      exact Fin.ext (by dsimp only; exact congrArg Fin.val (σ.right_inv ⟨i.val, h⟩))
    · have h1 : ¬ (a + (τ.invFun ⟨i.val - a, by omega⟩).val < a) := by omega
      simp only [dif_neg h, dif_neg h1]
      apply Fin.ext
      have hfin : (⟨a + (τ.invFun ⟨i.val - a, by omega⟩).val - a, by omega⟩ : Fin b) =
          τ.invFun ⟨i.val - a, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 := congrArg (fun x => (τ.toFun x).val) hfin
      have h3 := congrArg Fin.val (τ.right_inv ⟨i.val - a, by omega⟩)
      dsimp only at h2 h3 ⊢
      omega

/-- Block-swap permutation `τ_{a,b} ∈ Σ_{a+b}` swapping the first `a` elements with the last `b`. -/
def Perm.blockSwap (a b : Nat) : Perm (a + b) where
  toFun := fun i =>
    if h : i.val < a then ⟨i.val + b, by omega⟩ else ⟨i.val - a, by omega⟩
  invFun := fun i =>
    if h : i.val < b then ⟨i.val + a, by omega⟩ else ⟨i.val - b, by omega⟩
  left_inv := fun i => by
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : ¬ (i.val + b < b) := by omega
      simp only [dif_pos h, dif_neg h1]; apply Fin.ext; dsimp only; omega
    · have h1 : i.val - a < b := by omega
      simp only [dif_neg h, dif_pos h1]; apply Fin.ext; dsimp only; omega
  right_inv := fun i => by
    rcases Decidable.em (i.val < b) with h | h
    · have h1 : ¬ (i.val + a < a) := by omega
      simp only [dif_pos h, dif_neg h1]; apply Fin.ext; dsimp only; omega
    · have h1 : i.val - b < a := by omega
      simp only [dif_neg h, dif_pos h1]; apply Fin.ext; dsimp only; omega

/-- (3,1) `𝔽`: the free symmetric monoidal category on a point (finite sets & bijections `Σ_n`). -/
def FinBijCat : SkeletalMonoidalGroupoid where
  Ob := Nat
  zeroOb := 0
  addOb := Nat.add
  addOb_assoc := Nat.add_assoc
  zeroOb_add := Nat.zero_add
  addOb_zero := Nat.add_zero
  addOb_comm := Nat.add_comm
  Aut := Perm
  id := Perm.id
  comp := Perm.comp
  inv := Perm.inv
  tensor := Perm.tensor
  braid := Perm.blockSwap

/-- (3,2) `τ_{≤1} 𝕊`: the free symmetric 2-group (Picard groupoid) on a point, with
`π₀ = ℤ`, `π₁ = ℤ/2ℤ` (`Bool` with `xor`), and symmetry `c(m, n) = m * n mod 2`. -/
def FreePicard : SkeletalMonoidalGroupoid where
  Ob := Int
  zeroOb := 0
  addOb := Int.add
  addOb_assoc := Int.add_assoc
  zeroOb_add := Int.zero_add
  addOb_zero := Int.add_zero
  addOb_comm := Int.add_comm
  Aut := fun _ => Bool
  id := fun _ => false
  comp := xor
  inv := fun b => b
  tensor := xor
  braid := fun m n => decide ((m * n) % 2 ≠ 0)

/-! ## Section 4: The Seven Functors of the 3×2 Diagram -/

/-- Writhe (abelianization `B_n → ℤ`) of a braid word. -/
def braidWordWrithe {n : Nat} : BraidWord n → Int
  | [] => 0
  | (_, true) :: rest => 1 + braidWordWrithe rest
  | (_, false) :: rest => -1 + braidWordWrithe rest

/-- Writhe homomorphism `B_n → ℤ`. -/
def braidWrithe {n : Nat} : Braid n → Int :=
  Quot.lift braidWordWrithe (fun _ _ h => by
      have happ : ∀ u v : BraidWord n,
          braidWordWrithe (u ++ v) = braidWordWrithe u + braidWordWrithe v := by
        intro u v
        induction u with
        | nil => simp [braidWordWrithe]
        | cons p u ih =>
          rcases p with ⟨i, s⟩
          cases s <;> simp [braidWordWrithe, ih, Int.add_assoc]
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | cong_append _ _ ih₁ ih₂ => rw [happ, happ, ih₁, ih₂]
      | inv_right _ => dsimp [braidWordWrithe]
      | inv_left _ => dsimp [braidWordWrithe]
      | far_comm _ _ _ => dsimp [braidWordWrithe]
      | artin _ _ _ => dsimp [braidWordWrithe])

/-- Adjacent transposition `s_i = (i, i+1) ∈ Σ_n`. -/
def adjTransp {n : Nat} (i : Fin (n - 1)) : Perm n where
  toFun := fun x =>
    if x.val = i.val then ⟨i.val + 1, by omega⟩
    else if x.val = i.val + 1 then ⟨i.val, by omega⟩
    else x
  invFun := fun x =>
    if x.val = i.val then ⟨i.val + 1, by omega⟩
    else if x.val = i.val + 1 then ⟨i.val, by omega⟩
    else x
  left_inv := fun x => by
    rcases Decidable.em (x.val = i.val) with h1 | h1
    · have h2 : ¬ (i.val + 1 = i.val) := by omega
      simp only [if_pos h1, if_neg h2, ↓reduceIte]
      exact Fin.ext h1.symm
    · rcases Decidable.em (x.val = i.val + 1) with h2 | h2
      · simp only [if_neg h1, if_pos h2, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [if_neg h1, if_neg h2]
  right_inv := fun x => by
    rcases Decidable.em (x.val = i.val) with h1 | h1
    · have h2 : ¬ (i.val + 1 = i.val) := by omega
      simp only [if_pos h1, if_neg h2, ↓reduceIte]
      exact Fin.ext h1.symm
    · rcases Decidable.em (x.val = i.val + 1) with h2 | h2
      · simp only [if_neg h1, if_pos h2, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [if_neg h1, if_neg h2]

/-- Underlying permutation of a braid word. -/
def braidWordToPerm {n : Nat} : BraidWord n → Perm n
  | [] => Perm.id n
  | (i, _) :: rest => Perm.comp (adjTransp i) (braidWordToPerm rest)

/-- Underlying permutation homomorphism `B_n → Σ_n`. -/
def braidToPerm {n : Nat} : Braid n → Perm n :=
  Quot.lift braidWordToPerm (fun _ _ h => by
    have permExt : ∀ {σ τ : Perm n}, (∀ i, σ.toFun i = τ.toFun i) → σ = τ := by
      intro σ τ h
      have hfun : σ.toFun = τ.toFun := funext h
      have hinv : σ.invFun = τ.invFun := funext (fun i => by
        have := congrArg σ.invFun (τ.right_inv i)
        rw [← hfun, σ.left_inv] at this
        exact this.symm)
      cases σ; cases τ; cases hfun; cases hinv; rfl
    have happ : ∀ u v : BraidWord n,
        braidWordToPerm (u ++ v) = Perm.comp (braidWordToPerm u) (braidWordToPerm v) := by
      intro u v
      induction u with
      | nil => apply permExt; intro i; rfl
      | cons p u ih =>
        rcases p with ⟨i, s⟩
        dsimp [braidWordToPerm]
        rw [ih]
        apply permExt; intro x; rfl
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong_append _ _ ih₁ ih₂ => rw [happ, happ, ih₁, ih₂]
    | inv_right i =>
      apply permExt; intro x
      dsimp [braidWordToPerm, Perm.comp, Perm.id]
      exact (adjTransp i).left_inv x
    | inv_left i =>
      apply permExt; intro x
      dsimp [braidWordToPerm, Perm.comp, Perm.id]
      exact (adjTransp i).left_inv x
    | far_comm i j hij =>
      apply permExt; intro x
      dsimp [braidWordToPerm, Perm.comp, Perm.id, adjTransp]
      rcases Decidable.em (x.val = i.val) with hx1 | hx1
      · have hne1 : ¬ x.val = j.val := by omega
        have hne2 : ¬ x.val = j.val + 1 := by omega
        have hne3 : ¬ i.val + 1 = j.val := by omega
        have hne4 : ¬ i.val + 1 = j.val + 1 := by omega
        simp only [if_pos hx1, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
      · rcases Decidable.em (x.val = i.val + 1) with hx2 | hx2
        · have hne1 : ¬ x.val = j.val := by omega
          have hne2 : ¬ x.val = j.val + 1 := by omega
          have hne3 : ¬ i.val = j.val := by omega
          have hne4 : ¬ i.val = j.val + 1 := by omega
          simp only [if_neg hx1, if_pos hx2, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
        · rcases Decidable.em (x.val = j.val) with hx3 | hx3
          · have hne3 : ¬ j.val + 1 = i.val := by omega
            have hne4 : ¬ j.val + 1 = i.val + 1 := by omega
            simp only [if_neg hx1, if_neg hx2, if_pos hx3, if_neg hne3, if_neg hne4]
          · rcases Decidable.em (x.val = j.val + 1) with hx4 | hx4
            · have hne3 : ¬ j.val = i.val := by omega
              have hne4 : ¬ j.val = i.val + 1 := by omega
              simp only [if_neg hx1, if_neg hx2, if_neg hx3, if_pos hx4, if_neg hne3, if_neg hne4]
            · simp only [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4]
    | artin i j hij =>
      apply permExt; intro x
      dsimp [braidWordToPerm, Perm.comp, Perm.id, adjTransp]
      rcases Decidable.em (x.val = i.val) with hx0 | hx0
      · have h1 : ¬ i.val + 1 = i.val := by omega
        have h2 : i.val + 1 = j.val := hij
        have h3 : ¬ j.val + 1 = i.val := by omega
        have h4 : ¬ j.val + 1 = i.val + 1 := by omega
        have h5 : ¬ x.val = j.val := by omega
        have h6 : ¬ x.val = j.val + 1 := by omega
        simp only [if_pos hx0, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
      · rcases Decidable.em (x.val = i.val + 1) with hx1 | hx1
        · have h1 : ¬ i.val = j.val := by omega
          have h2 : ¬ i.val = j.val + 1 := by omega
          have h3 : x.val = j.val := by omega
          have h4 : ¬ j.val + 1 = i.val := by omega
          have h5 : ¬ j.val + 1 = i.val + 1 := by omega
          have h6 : ¬ j.val + 1 = j.val := by omega
          simp only [if_neg hx0, if_pos hx1, if_neg h1, if_neg h2, ↓reduceIte,
                     if_pos h3, if_neg h4, if_neg h5, if_neg h6]
          apply Fin.ext; dsimp only; omega
        · rcases Decidable.em (x.val = j.val + 1) with hx2 | hx2
          · have h1 : ¬ x.val = j.val := by omega
            have h2 : ¬ j.val = i.val := by omega
            have h3 : j.val = i.val + 1 := hij.symm
            have h4 : ¬ i.val = j.val := by omega
            have h5 : ¬ i.val = j.val + 1 := by omega
            simp only [if_neg hx0, if_neg hx1, if_pos hx2, if_neg h1, if_neg h2, if_pos h3,
                       if_neg h4, if_neg h5]
          · have h1 : ¬ x.val = j.val := by omega
            simp only [if_neg hx0, if_neg hx1, if_neg hx2, if_neg h1])

/-- Inversion parity helper over columns `j < k` for a fixed row `i`. -/
def invParityRow {n : Nat} (σ : Perm n) (i : Fin n) : Nat → Bool
  | 0 => false
  | j + 1 =>
    let rest := invParityRow σ i j
    if h : j < n then
      if i.val < j ∧ (σ.toFun ⟨j, h⟩).val < (σ.toFun i).val then !rest else rest
    else rest

/-- Inversion parity helper over rows `i < k`. -/
def invParityAux {n : Nat} (σ : Perm n) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let rest := invParityAux σ i
    if h : i < n then xor (invParityRow σ ⟨i, h⟩ n) rest else rest

/-- Sign homomorphism `Σ_n → ℤ/2ℤ` (`Bool`, `true` = odd permutation). -/
def permSign {n : Nat} (σ : Perm n) : Bool := invParityAux σ n

/-- Top horizontal functor `ℕ_disc → ℤ_disc`. -/
def F_N_to_Z : MonoidalFunctor NDisc ZDisc where
  mapOb := fun (n : Nat) => (n : Int)
  mapZero := rfl
  mapAdd := fun (a b : Nat) => Int.natCast_add a b
  mapAut := fun _ => PUnit.unit

/-- Left top vertical functor `ℕ_disc → 𝔹`. -/
def F_N_to_B : MonoidalFunctor NDisc BraidCat where
  mapOb := fun n => n
  mapZero := rfl
  mapAdd := fun _ _ => rfl
  mapAut := fun {n} _ => BraidCat.id n

/-- Right top vertical functor `ℤ_disc → τ_{≤1} Ω²S²`. -/
def F_Z_to_B2G : MonoidalFunctor ZDisc FreeBraided2Grp where
  mapOb := fun n => n
  mapZero := rfl
  mapAdd := fun _ _ => rfl
  mapAut := fun _ => (0 : Int)

/-- Middle horizontal functor `𝔹 → τ_{≤1} Ω²S²` (via writhe). -/
def F_B_to_B2G : MonoidalFunctor BraidCat FreeBraided2Grp where
  mapOb := fun (n : Nat) => (n : Int)
  mapZero := rfl
  mapAdd := fun (a b : Nat) => Int.natCast_add a b
  mapAut := fun b => braidWrithe b

/-- Left bottom vertical functor `𝔹 → 𝔽` (via underlying permutation). -/
def F_B_to_F : MonoidalFunctor BraidCat FinBijCat where
  mapOb := fun n => n
  mapZero := rfl
  mapAdd := fun _ _ => rfl
  mapAut := fun b => braidToPerm b

/-- Right bottom vertical functor `τ_{≤1} Ω²S² → τ_{≤1} 𝕊` (via `k ↦ k mod 2`). -/
def F_B2G_to_Pic : MonoidalFunctor FreeBraided2Grp FreePicard where
  mapOb := fun n => n
  mapZero := rfl
  mapAdd := fun _ _ => rfl
  mapAut := fun (k : Int) => decide (k % 2 ≠ 0)

/-- Bottom horizontal functor `𝔽 → τ_{≤1} 𝕊` (via permutation sign). -/
def F_F_to_Pic : MonoidalFunctor FinBijCat FreePicard where
  mapOb := fun (n : Nat) => (n : Int)
  mapZero := rfl
  mapAdd := fun (a b : Nat) => Int.natCast_add a b
  mapAut := fun σ => permSign σ

/-! ## Section 5: Universal Properties of Braided and Symmetric 2-Groups -/

/-- An abelian group from first principles. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A strict braided 2-group (braided categorical group with trivial boundary):
abelian groups `π₀`, `π₁` equipped with a bilinear braiding `c : π₀ × π₀ → π₁`. -/
structure Braided2Grp where
  pi0 : AbGrp
  pi1 : AbGrp
  braid : pi0.Carrier → pi0.Carrier → pi1.Carrier
  braid_add_left : ∀ a b c, braid (pi0.add a b) c = pi1.add (braid a c) (braid b c)
  braid_add_right : ∀ a b c, braid a (pi0.add b c) = pi1.add (braid a b) (braid a c)

/-- A braided 2-group is symmetric (a Picard groupoid) iff `c(a, b) + c(b, a) = 0`. -/
def IsSymmetric2Grp (G : Braided2Grp) : Prop :=
  ∀ a b, G.pi1.add (G.braid a b) (G.braid b a) = G.pi1.zero

/-- The free braided 2-group `τ_{≤1} Ω²S²` as a `Braided2Grp`. -/
def freeBraided2GrpObj : Braided2Grp where
  pi0 :=
    { Carrier := Int, zero := 0, add := Int.add, neg := Int.neg
      add_assoc := Int.add_assoc, zero_add := Int.zero_add
      add_comm := Int.add_comm, add_left_neg := Int.add_left_neg }
  pi1 :=
    { Carrier := Int, zero := 0, add := Int.add, neg := Int.neg
      add_assoc := Int.add_assoc, zero_add := Int.zero_add
      add_comm := Int.add_comm, add_left_neg := Int.add_left_neg }
  braid := Int.mul
  braid_add_left := Int.add_mul
  braid_add_right := Int.mul_add

/-- The free Picard groupoid `τ_{≤1} 𝕊` as a `Braided2Grp`. -/
def freePicardObj : Braided2Grp where
  pi0 :=
    { Carrier := Int, zero := 0, add := Int.add, neg := Int.neg
      add_assoc := Int.add_assoc, zero_add := Int.zero_add
      add_comm := Int.add_comm, add_left_neg := Int.add_left_neg }
  pi1 :=
    { Carrier := Bool, zero := false, add := xor, neg := fun b => b
      add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
      zero_add := fun a => by cases a <;> rfl
      add_comm := fun a b => by cases a <;> cases b <;> rfl
      add_left_neg := fun a => by cases a <;> rfl }
  braid := fun m n => decide ((m * n) % 2 ≠ 0)
  braid_add_left := fun (a b c : Int) => by
    change decide (((a + b) * c) % 2 ≠ 0) = xor (decide ((a * c) % 2 ≠ 0)) (decide ((b * c) % 2 ≠ 0))
    rw [Int.add_mul]
    cases h1 : decide ((a * c) % 2 ≠ 0) <;> cases h2 : decide ((b * c) % 2 ≠ 0)
    · simp only [decide_eq_false_iff_not] at h1 h2
      exact decide_eq_false (by omega)
    · simp only [decide_eq_false_iff_not, decide_eq_true_iff] at h1 h2
      exact decide_eq_true (by omega)
    · simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h1 h2
      exact decide_eq_true (by omega)
    · simp only [decide_eq_true_iff] at h1 h2
      exact decide_eq_false (by omega)
  braid_add_right := fun (a b c : Int) => by
    change decide ((a * (b + c)) % 2 ≠ 0) = xor (decide ((a * b) % 2 ≠ 0)) (decide ((a * c) % 2 ≠ 0))
    rw [Int.mul_add]
    cases h1 : decide ((a * b) % 2 ≠ 0) <;> cases h2 : decide ((a * c) % 2 ≠ 0)
    · simp only [decide_eq_false_iff_not] at h1 h2
      exact decide_eq_false (by omega)
    · simp only [decide_eq_false_iff_not, decide_eq_true_iff] at h1 h2
      exact decide_eq_true (by omega)
    · simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h1 h2
      exact decide_eq_true (by omega)
    · simp only [decide_eq_true_iff] at h1 h2
      exact decide_eq_false (by omega)

/-- A morphism of braided 2-groups. -/
structure Braided2GrpHom (G H : Braided2Grp) where
  f0 : G.pi0.Carrier → H.pi0.Carrier
  f1 : G.pi1.Carrier → H.pi1.Carrier
  f0_add : ∀ a b, f0 (G.pi0.add a b) = H.pi0.add (f0 a) (f0 b)
  f1_add : ∀ x y, f1 (G.pi1.add x y) = H.pi1.add (f1 x) (f1 y)
  map_braid : ∀ a b, f1 (G.braid a b) = H.braid (f0 a) (f0 b)

/-- Extensional equality of morphisms of braided 2-groups. -/
def Braided2GrpHom.Eqv {G H : Braided2Grp} (φ ψ : Braided2GrpHom G H) : Prop :=
  (∀ a, φ.f0 a = ψ.f0 a) ∧ (∀ x, φ.f1 x = ψ.f1 x)

/-! ## Section 6: Graded Commutative Algebras and the "Lost" `τ_{≤1} Ω²S²`-Graded Rings -/

/-- A `k`-module from first principles. -/
structure KMod (k : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul k.one x = x
  mul_smul : ∀ r s x, smul (k.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (k.add r s) x = add (smul r x) (smul s x)

/-- A `ℤ`-graded associative unital `k`-algebra. -/
structure ZGradedAlg (k : CommRing) where
  deg : Int → KMod k
  one : (deg 0).Carrier
  mul : {m n : Int} → (deg m).Carrier → (deg n).Carrier → (deg (m + n)).Carrier
  mul_add_left : ∀ {m n} (a₁ a₂ : (deg m).Carrier) (b : (deg n).Carrier),
    mul ((deg m).add a₁ a₂) b = (deg (m + n)).add (mul a₁ b) (mul a₂ b)
  mul_add_right : ∀ {m n} (a : (deg m).Carrier) (b₁ b₂ : (deg n).Carrier),
    mul a ((deg n).add b₁ b₂) = (deg (m + n)).add (mul a b₁) (mul a b₂)
  mul_smul_left : ∀ {m n} (r : k.Carrier) (a : (deg m).Carrier) (b : (deg n).Carrier),
    mul ((deg m).smul r a) b = (deg (m + n)).smul r (mul a b)
  mul_smul_right : ∀ {m n} (r : k.Carrier) (a : (deg m).Carrier) (b : (deg n).Carrier),
    mul a ((deg n).smul r b) = (deg (m + n)).smul r (mul a b)
  mul_assoc : ∀ {l m n} (a : (deg l).Carrier) (b : (deg m).Carrier) (c : (deg n).Carrier),
    reidx (fun d => (deg d).Carrier) (Int.add_assoc l m n) (mul (mul a b) c) =
      mul a (mul b c)
  one_mul : ∀ {n} (a : (deg n).Carrier),
    reidx (fun d => (deg d).Carrier) (Int.zero_add n) (mul one a) = a
  mul_one : ∀ {n} (a : (deg n).Carrier),
    reidx (fun d => (deg d).Carrier) (Int.add_zero n) (mul a one) = a

/-- Ordinary `ℤ_disc`-graded commutativity: `a · b = b · a`. -/
def IsOrdinaryGradedComm {k : CommRing} (A : ZGradedAlg k) : Prop :=
  ∀ {m n : Int} (a : (A.deg m).Carrier) (b : (A.deg n).Carrier),
    reidx (fun d => (A.deg d).Carrier) (Int.add_comm m n) (A.mul a b) = A.mul b a

/-- `τ_{≤1} 𝕊`-graded supercommutativity: `a · b = (-1)^{mn} (b · a)`. -/
def IsSuperGradedComm {k : CommRing} (A : ZGradedAlg k) : Prop :=
  ∀ {m n : Int} (a : (A.deg m).Carrier) (b : (A.deg n).Carrier),
    reidx (fun d => (A.deg d).Carrier) (Int.add_comm m n) (A.mul a b) =
      if (m * n) % 2 = 0 then A.mul b a else (A.deg (n + m)).neg (A.mul b a)

/-- `τ_{≤1} Ω²S²`-graded braided commutativity with parameter `q ∈ k×`:
`a · b = q^{mn} (b · a)`. -/
def IsBraided2GrpComm {k : CommRing} (q : UnitElem k) (A : ZGradedAlg k) : Prop :=
  ∀ {m n : Int} (a : (A.deg m).Carrier) (b : (A.deg n).Carrier),
    reidx (fun d => (A.deg d).Carrier) (Int.add_comm m n) (A.mul a b) =
      (A.deg (n + m)).smul (zpow k q (m * n)) (A.mul b a)

/-- Concrete `k`-module on `k` itself. -/
def KMod.self (k : CommRing) : KMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_comm := k.add_comm
  add_left_neg := k.add_left_neg
  one_smul := k.one_mul
  mul_smul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul := fun r s x => by
    rw [k.mul_comm, k.left_distrib, k.mul_comm x r, k.mul_comm x s]

/-- Concrete zero `k`-module. -/
def KMod.zeroMod (k : CommRing) : KMod k where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

/-- Helper module for our 4-dimensional witness algebra over `ℤ/5ℤ`: `ℤ/5ℤ` in degrees
`0, 1, 2, 3` and `0` elsewhere. -/
def optZMod5Mod (b : Bool) : KMod zmod5CommRing :=
  if b then KMod.self zmod5CommRing else KMod.zeroMod zmod5CommRing

/-- Helper boolean indicating whether `d ∈ {0, 1, 2, 3}`. -/
def inDeg0123 (d : Int) : Bool :=
  decide (d = 0) || decide (d = 1) || decide (d = 2) || decide (d = 3)

/-- Structure constant in `ℤ/5ℤ` for multiplying homogeneous elements of degrees `m, n`. -/
def zmod5MulCoeff (m n : Int) : zmod5CommRing.Carrier :=
  if m = 0 ∨ n = 0 then (⟨1, by omega⟩ : Fin 5)
  else if m = 2 ∧ n = 1 then (⟨1, by omega⟩ : Fin 5)
  else if m = 1 ∧ n = 2 then (⟨4, by omega⟩ : Fin 5)
  else (⟨0, by omega⟩ : Fin 5)

/-- Extract a `ℤ/5ℤ` scalar from `(optZMod5Mod b).Carrier` (zero when `b = false`). -/
def optZMod5ToFin5 : {b : Bool} → (optZMod5Mod b).Carrier → zmod5CommRing.Carrier
  | true, x => x
  | false, _ => zmod5CommRing.zero

/-- Inject a `ℤ/5ℤ` scalar into `(optZMod5Mod b).Carrier` (`PUnit.unit` when `b = false`). -/
def optZMod5OfFin5 : {b : Bool} → zmod5CommRing.Carrier → (optZMod5Mod b).Carrier
  | true, x => x
  | false, _ => PUnit.unit

/-- Explicit 4-dimensional `τ_{≤1} Ω²S²`-graded algebra over `ℤ/5ℤ` with `q = 2`:
`A_0 = (ℤ/5)·1`, `A_1 = (ℤ/5)·y`, `A_2 = (ℤ/5)·x`, `A_3 = (ℤ/5)·(xy)`, with
`x² = y² = 0` and `x · y = -(y · x) = 2^{2·1} (y · x)`. -/
def lostGradedRingZMod5 : ZGradedAlg zmod5CommRing where
  deg := fun d => optZMod5Mod (inDeg0123 d)
  one := zmod5CommRing.one
  mul := fun {m n} a b =>
    optZMod5OfFin5
      (zmod5CommRing.mul (zmod5MulCoeff m n)
        (zmod5CommRing.mul (optZMod5ToFin5 a) (optZMod5ToFin5 b)))
  mul_add_left := fun {m n} a₁ a₂ b => by
    have hto : ∀ {c : Bool} (x y : (optZMod5Mod c).Carrier),
        optZMod5ToFin5 ((optZMod5Mod c).add x y) =
          zmod5CommRing.add (optZMod5ToFin5 x) (optZMod5ToFin5 y) := fun {c} x y => by
      cases c <;> rfl
    have hof : ∀ {c : Bool} (x y : zmod5CommRing.Carrier),
        optZMod5OfFin5 (b := c) (zmod5CommRing.add x y) =
          (optZMod5Mod c).add (optZMod5OfFin5 x) (optZMod5OfFin5 y) := fun {c} x y => by
      cases c <;> rfl
    have hright : ∀ x y z : zmod5CommRing.Carrier,
        zmod5CommRing.mul (zmod5CommRing.add x y) z =
          zmod5CommRing.add (zmod5CommRing.mul x z) (zmod5CommRing.mul y z) := fun x y z => by
      rw [zmod5CommRing.mul_comm, zmod5CommRing.left_distrib,
          zmod5CommRing.mul_comm z x, zmod5CommRing.mul_comm z y]
    rw [hto, hright, zmod5CommRing.left_distrib, hof]
  mul_add_right := fun {m n} a b₁ b₂ => by
    have hto : ∀ {c : Bool} (x y : (optZMod5Mod c).Carrier),
        optZMod5ToFin5 ((optZMod5Mod c).add x y) =
          zmod5CommRing.add (optZMod5ToFin5 x) (optZMod5ToFin5 y) := fun {c} x y => by
      cases c <;> rfl
    have hof : ∀ {c : Bool} (x y : zmod5CommRing.Carrier),
        optZMod5OfFin5 (b := c) (zmod5CommRing.add x y) =
          (optZMod5Mod c).add (optZMod5OfFin5 x) (optZMod5OfFin5 y) := fun {c} x y => by
      cases c <;> rfl
    rw [hto, zmod5CommRing.left_distrib, zmod5CommRing.left_distrib, hof]
  mul_smul_left := fun {m n} r a b => by
    have hto : ∀ {c : Bool} (r : zmod5CommRing.Carrier) (x : (optZMod5Mod c).Carrier),
        optZMod5ToFin5 ((optZMod5Mod c).smul r x) =
          zmod5CommRing.mul r (optZMod5ToFin5 x) := fun {c} r x => by
      cases c
      · cases r; apply Fin.ext; dsimp [optZMod5ToFin5, zmod5CommRing]
      · rfl
    have hof : ∀ {c : Bool} (r x : zmod5CommRing.Carrier),
        optZMod5OfFin5 (b := c) (zmod5CommRing.mul r x) =
          (optZMod5Mod c).smul r (optZMod5OfFin5 x) := fun {c} r x => by
      cases c <;> rfl
    rw [hto, zmod5CommRing.mul_assoc, ← zmod5CommRing.mul_assoc (zmod5MulCoeff m n) r,
        zmod5CommRing.mul_comm (zmod5MulCoeff m n) r, zmod5CommRing.mul_assoc, hof]
  mul_smul_right := fun {m n} r a b => by
    have hto : ∀ {c : Bool} (r : zmod5CommRing.Carrier) (x : (optZMod5Mod c).Carrier),
        optZMod5ToFin5 ((optZMod5Mod c).smul r x) =
          zmod5CommRing.mul r (optZMod5ToFin5 x) := fun {c} r x => by
      cases c
      · cases r; apply Fin.ext; dsimp [optZMod5ToFin5, zmod5CommRing]
      · rfl
    have hof : ∀ {c : Bool} (r x : zmod5CommRing.Carrier),
        optZMod5OfFin5 (b := c) (zmod5CommRing.mul r x) =
          (optZMod5Mod c).smul r (optZMod5OfFin5 x) := fun {c} r x => by
      cases c <;> rfl
    rw [hto, ← zmod5CommRing.mul_assoc (optZMod5ToFin5 a) r,
        zmod5CommRing.mul_comm (optZMod5ToFin5 a) r, zmod5CommRing.mul_assoc,
        ← zmod5CommRing.mul_assoc (zmod5MulCoeff m n) r,
        zmod5CommRing.mul_comm (zmod5MulCoeff m n) r, zmod5CommRing.mul_assoc, hof]
  mul_assoc := fun {l m n} a b c => by
    have hreidx_of : ∀ {u v : Int} (h : u = v) (x : zmod5CommRing.Carrier),
        reidx (fun d => (optZMod5Mod (inDeg0123 d)).Carrier) h
          (optZMod5OfFin5 (b := inDeg0123 u) x) = optZMod5OfFin5 (b := inDeg0123 v) x :=
      fun h _ => by cases h; rfl
    rw [hreidx_of]
    have hto_of : ∀ (b : Bool) (x : zmod5CommRing.Carrier),
        optZMod5ToFin5 (optZMod5OfFin5 (b := b) x) = if b then x else zmod5CommRing.zero :=
      fun b x => by cases b <;> rfl
    have hmz_l : ∀ x : zmod5CommRing.Carrier,
        zmod5CommRing.mul zmod5CommRing.zero x = zmod5CommRing.zero := fun x => by
      cases x; apply Fin.ext; dsimp [zmod5CommRing]; omega
    have hmz_r : ∀ x : zmod5CommRing.Carrier,
        zmod5CommRing.mul x zmod5CommRing.zero = zmod5CommRing.zero := fun x => by
      rw [zmod5CommRing.mul_comm, hmz_l]
    have hto_false : ∀ {d : Int} (hd : inDeg0123 d = false) (x : (optZMod5Mod (inDeg0123 d)).Carrier),
        optZMod5ToFin5 x = zmod5CommRing.zero := by
      intro d hd x
      have : ∀ (b : Bool) (hb : b = false) (y : (optZMod5Mod b).Carrier),
          optZMod5ToFin5 y = zmod5CommRing.zero := fun b hb y => by cases hb; rfl
      exact this (inDeg0123 d) hd x
    cases htot : inDeg0123 (l + (m + n))
    · rfl
    · rcases Decidable.em (inDeg0123 l = true) with hl | hl
      · rcases Decidable.em (inDeg0123 m = true) with hm | hm
        · rcases Decidable.em (inDeg0123 n = true) with hn | hn
          · have hdeg_mem : ∀ d : Int, inDeg0123 d = true → d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
              intro d hd
              unfold inDeg0123 at hd
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
              omega
            have hlM := hdeg_mem l hl
            have hmM := hdeg_mem m hm
            have hnM := hdeg_mem n hn
            have htotM := hdeg_mem (l + (m + n)) htot
            have hlm_in : inDeg0123 (l + m) = true := by
              unfold inDeg0123; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
            have hmn_in : inDeg0123 (m + n) = true := by
              unfold inDeg0123; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
            rw [hto_of, hto_of, if_pos hlm_in, if_pos hmn_in]
            have hL : ∀ s₁ s₂ x y z : zmod5CommRing.Carrier,
                zmod5CommRing.mul s₁ (zmod5CommRing.mul (zmod5CommRing.mul s₂ (zmod5CommRing.mul x y)) z) =
                  zmod5CommRing.mul (zmod5CommRing.mul s₁ s₂)
                    (zmod5CommRing.mul x (zmod5CommRing.mul y z)) := fun s₁ s₂ x y z => by
              rw [zmod5CommRing.mul_assoc s₂, zmod5CommRing.mul_assoc x, ← zmod5CommRing.mul_assoc s₁]
            have hR : ∀ s₁ s₂ x y z : zmod5CommRing.Carrier,
                zmod5CommRing.mul s₁ (zmod5CommRing.mul x (zmod5CommRing.mul s₂ (zmod5CommRing.mul y z))) =
                  zmod5CommRing.mul (zmod5CommRing.mul s₁ s₂)
                    (zmod5CommRing.mul x (zmod5CommRing.mul y z)) := fun s₁ s₂ x y z => by
              rw [← zmod5CommRing.mul_assoc x s₂, zmod5CommRing.mul_comm x s₂,
                  zmod5CommRing.mul_assoc s₂, ← zmod5CommRing.mul_assoc s₁]
            rw [hL, hR]
            have hcoeff :
                zmod5CommRing.mul (zmod5MulCoeff (l + m) n) (zmod5MulCoeff l m) =
                zmod5CommRing.mul (zmod5MulCoeff l (m + n)) (zmod5MulCoeff m n) := by
              rcases hlM with rfl | rfl | rfl | rfl <;>
              rcases hmM with rfl | rfl | rfl | rfl <;>
              rcases hnM with rfl | rfl | rfl | rfl <;>
              first | omega | (apply Fin.ext; decide)
            rw [hcoeff]
          · have hnf : inDeg0123 n = false := by cases hb : inDeg0123 n <;> simp_all
            have htc := hto_false hnf c
            rw [hto_of, hto_of, htc, hmz_r, hmz_r, hmz_r]
            cases inDeg0123 (m + n) <;> simp [hmz_r]
        · have hmf : inDeg0123 m = false := by cases hb : inDeg0123 m <;> simp_all
          have htb := hto_false hmf b
          rw [hto_of, hto_of, htb, hmz_r, hmz_r, hmz_l, hmz_r]
          cases inDeg0123 (l + m) <;> cases inDeg0123 (m + n) <;> simp [hmz_l, hmz_r]
      · have hlf : inDeg0123 l = false := by cases hb : inDeg0123 l <;> simp_all
        have hta := hto_false hlf a
        rw [hto_of, hto_of, hta, hmz_l, hmz_r, hmz_l]
        cases inDeg0123 (l + m) <;> simp [hmz_l, hmz_r]
  one_mul := fun {n} a => by
    have hreidx_of : ∀ {u v : Int} (h : u = v) (x : zmod5CommRing.Carrier),
        reidx (fun d => (optZMod5Mod (inDeg0123 d)).Carrier) h
          (optZMod5OfFin5 (b := inDeg0123 u) x) = optZMod5OfFin5 (b := inDeg0123 v) x :=
      fun h _ => by cases h; rfl
    rw [hreidx_of]
    have hcoeff : zmod5MulCoeff 0 n = zmod5CommRing.one := by
      unfold zmod5MulCoeff; simp; rfl
    have hto1 : optZMod5ToFin5 (b := inDeg0123 0) zmod5CommRing.one = zmod5CommRing.one := rfl
    rw [hcoeff, hto1, zmod5CommRing.one_mul, zmod5CommRing.one_mul]
    have hof_to : ∀ (b : Bool) (x : (optZMod5Mod b).Carrier),
        optZMod5OfFin5 (optZMod5ToFin5 x) = x := fun b x => by
      cases b
      · cases x; rfl
      · rfl
    exact hof_to (inDeg0123 n) a
  mul_one := fun {n} a => by
    have hreidx_of : ∀ {u v : Int} (h : u = v) (x : zmod5CommRing.Carrier),
        reidx (fun d => (optZMod5Mod (inDeg0123 d)).Carrier) h
          (optZMod5OfFin5 (b := inDeg0123 u) x) = optZMod5OfFin5 (b := inDeg0123 v) x :=
      fun h _ => by cases h; rfl
    rw [hreidx_of]
    have hcoeff : zmod5MulCoeff n 0 = zmod5CommRing.one := by
      unfold zmod5MulCoeff; simp; rfl
    have hto1 : optZMod5ToFin5 (b := inDeg0123 0) zmod5CommRing.one = zmod5CommRing.one := rfl
    rw [hcoeff, hto1, zmod5CommRing.one_mul, zmod5CommRing.mul_comm, zmod5CommRing.one_mul]
    have hof_to : ∀ (b : Bool) (x : (optZMod5Mod b).Carrier),
        optZMod5OfFin5 (optZMod5ToFin5 x) = x := fun b x => by
      cases b
      · cases x; rfl
      · rfl
    exact hof_to (inDeg0123 n) a

/-! ## Section 7: Main Theorem -/

/-- Main theorem of MathOverflow 403448 ("In search of lost graded rings"):
1. All six categories in the 3×2 diagram are valid braided skeletal monoidal groupoids;
   the right column consists of 2-groups; `𝔽` and `τ_{≤1} 𝕊` are symmetric, `τ_{≤1} 𝕊`
   has non-trivial symmetry (`c_{1,1} ≠ id`), and `τ_{≤1} Ω²S²` is strictly non-symmetric.
2. All seven arrows of the 3×2 diagram are monoidal functors; the middle, bottom, and
   lower vertical arrows preserve the braiding; and both squares strictly commute.
3. Universal properties: `τ_{≤1} Ω²S²` is the free braided 2-group on a point, and
   `τ_{≤1} 𝕊` is the free symmetric 2-group (Picard groupoid) on a point.
4. Graded-ring classification:
   - `τ_{≤1} Ω²S²`-graded braided-commutativity specializes to ordinary `ℤ_disc`-graded
     commutativity at `q = 1` and to `τ_{≤1} 𝕊`-graded supercommutativity at `q = -1`;
   - Double-braiding obstruction: `(q^{2mn} - 1) · (a · b) = 0` for all homogeneous `a, b`;
   - Collapse over `ℤ`: every `τ_{≤1} Ω²S²`-graded braided-commutative `ℤ`-algebra is
     either ordinary commutative or supercommutative;
   - Existence of a genuinely "lost" `τ_{≤1} Ω²S²`-graded braided-commutative algebra:
     `lostGradedRingZMod5` over `ℤ/5ℤ` with `q = 2` is `τ_{≤1} Ω²S²`-graded braided-commutative
     yet neither ordinary commutative nor supercommutative. -/
theorem main :
    -- (1) All six categories in the 3×2 diagram
    (IsValidMonoidalGroupoid NDisc ∧ IsBraided NDisc ∧ IsSymmetric NDisc) ∧
    (IsValidMonoidalGroupoid ZDisc ∧ IsBraided ZDisc ∧ IsSymmetric ZDisc ∧ Is2Group ZDisc) ∧
    (IsValidMonoidalGroupoid BraidCat ∧ IsBraided BraidCat) ∧
    (IsValidMonoidalGroupoid FreeBraided2Grp ∧ IsBraided FreeBraided2Grp ∧
      Is2Group FreeBraided2Grp ∧ ¬ IsSymmetric FreeBraided2Grp) ∧
    (IsValidMonoidalGroupoid FinBijCat ∧ IsBraided FinBijCat ∧ IsSymmetric FinBijCat) ∧
    (IsValidMonoidalGroupoid FreePicard ∧ IsBraided FreePicard ∧
      IsSymmetric FreePicard ∧ Is2Group FreePicard ∧
      FreePicard.braid (1 : Int) (1 : Int) ≠ FreePicard.id (FreePicard.addOb (1 : Int) (1 : Int))) ∧
    -- (2) All seven braided/monoidal functors and commutativity of both squares
    (IsMonoidalFunctor F_N_to_Z ∧ IsMonoidalFunctor F_N_to_B ∧ IsMonoidalFunctor F_Z_to_B2G ∧
      IsMonoidalFunctor F_B_to_B2G ∧ PreservesBraiding F_B_to_B2G ∧
      IsMonoidalFunctor F_B_to_F ∧ PreservesBraiding F_B_to_F ∧
      IsMonoidalFunctor F_B2G_to_Pic ∧ PreservesBraiding F_B2G_to_Pic ∧
      IsMonoidalFunctor F_F_to_Pic ∧ PreservesBraiding F_F_to_Pic ∧
      MonoidalFunctor.Eqv (MonoidalFunctor.comp F_Z_to_B2G F_N_to_Z)
        (MonoidalFunctor.comp F_B_to_B2G F_N_to_B) ∧
      MonoidalFunctor.Eqv (MonoidalFunctor.comp F_B2G_to_Pic F_B_to_B2G)
        (MonoidalFunctor.comp F_F_to_Pic F_B_to_F)) ∧
    -- (3) Universal properties of τ_{≤1} Ω²S² and τ_{≤1} 𝕊
    (∀ G : Braided2Grp,
      ∃ inv : G.pi0.Carrier → Braided2GrpHom freeBraided2GrpObj G,
        (∀ x, (inv x).f0 (1 : Int) = x) ∧
        (∀ φ : Braided2GrpHom freeBraided2GrpObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ)) ∧
    (∀ G : Braided2Grp, IsSymmetric2Grp G →
      ∃ inv : G.pi0.Carrier → Braided2GrpHom freePicardObj G,
        (∀ x, (inv x).f0 (1 : Int) = x) ∧
        (∀ φ : Braided2GrpHom freePicardObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ)) ∧
    -- (4) Graded-ring specialization, double-braiding obstruction, ℤ-collapse, and ℤ/5ℤ witness
    (∀ (k : CommRing) (A : ZGradedAlg k),
      (IsBraided2GrpComm (unitOne k) A ↔ IsOrdinaryGradedComm A) ∧
      (IsBraided2GrpComm (unitNegOne k) A ↔ IsSuperGradedComm A)) ∧
    (∀ (k : CommRing) (q : UnitElem k) (A : ZGradedAlg k),
      IsBraided2GrpComm q A →
      ∀ (m n : Int) (a : (A.deg m).Carrier) (b : (A.deg n).Carrier),
        (A.deg (m + n)).smul (k.add (zpow k q (2 * (m * n))) (k.neg k.one)) (A.mul a b) =
          (A.deg (m + n)).zero) ∧
    (∀ (q : UnitElem intCommRing) (A : ZGradedAlg intCommRing),
      IsBraided2GrpComm q A → IsOrdinaryGradedComm A ∨ IsSuperGradedComm A) ∧
    (IsBraided2GrpComm zmod5Unit2 lostGradedRingZMod5 ∧
      ¬ IsOrdinaryGradedComm lostGradedRingZMod5 ∧
      ¬ IsSuperGradedComm lostGradedRingZMod5) := by
  sorry

end OMA.S_mo_403448
