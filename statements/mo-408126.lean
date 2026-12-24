import Mathlib.Algebra.Ring.Int.Defs

/-!
# Hochschild Cohomology of a Presheaf of Associative Algebras (`mo-408126`)

Following Gerstenhaber--Schack (1988) and Swan (1996), we formalize:
1. The general-degree Hochschild cochain complex `hochschildDiff` for an associative
   ring `A` and `A`-bimodule `M`, proving `δ² = 0` in every degree `q : Nat`, together
   with the exact characterizations of `0`-cocycles (bimodule center) and `1`-cocycles
   (derivations).
2. The diagonal enveloping-algebra action `(a, b) ↦ (m ↦ a · m · b)` of `A ⊗ A^op`
   on `M` and its equivariance under presheaf restrictions.
3. The Gerstenhaber--Schack simplicial--Hochschild bicomplex `(gsSimpDiff, gsHochDiff)`
   for a presheaf of associative algebras `A` and bimodules `M` over an arbitrary
   poset of opens `P`: both differentials square to zero in all bidegrees `(p, q)`,
   they commute (`gsSimpDiff ∘ gsHochDiff = gsHochDiff ∘ gsSimpDiff`), the total
   differential `D = d_S + (-1)^p δ_HH` satisfies `D² = 0`, `Z⁰_GS` consists of
   global central sections, and `Z¹_GS` consists of twisted glued local derivations
   whose gluing obstruction is an inner derivation given by a simplicial `1`-cocycle.
4. A concrete non-commutative presheaf witness (`T₂(ℤ) ↠ ℤ` over the Sierpinski
   poset `Bool`) demonstrating non-commutativity, strictness of `Z⁰_GS`, and a
   non-trivial total `1`-cocycle.
-/

namespace OMA.S_mo_408126

universe u v w

/-! ### 1. Associative Bimodules and Alternating Sums -/

/-- A bimodule over an associative unital ring `A`. -/
structure Bimodule (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] where
  lsmul : A → M → M
  rsmul : M → A → M
  lsmul_add : ∀ (a : A) (m₁ m₂ : M), lsmul a (m₁ + m₂) = lsmul a m₁ + lsmul a m₂
  add_lsmul : ∀ (a b : A) (m : M), lsmul (a + b) m = lsmul a m + lsmul b m
  mul_lsmul : ∀ (a b : A) (m : M), lsmul (a * b) m = lsmul a (lsmul b m)
  one_lsmul : ∀ (m : M), lsmul 1 m = m
  rsmul_add : ∀ (m₁ m₂ : M) (a : A), rsmul (m₁ + m₂) a = rsmul m₁ a + rsmul m₂ a
  add_rsmul : ∀ (m : M) (a b : A), rsmul m (a + b) = rsmul m a + rsmul m b
  mul_rsmul : ∀ (m : M) (a b : A), rsmul m (a * b) = rsmul (rsmul m a) b
  rsmul_one : ∀ (m : M), rsmul m 1 = m
  bimod_assoc : ∀ (a : A) (m : M) (b : A), lsmul a (rsmul m b) = rsmul (lsmul a m) b

/-- Alternating sign `(-1)^k • x` in an additive group. -/
def altSign {M : Type v} [AddCommGroup M] (k : Nat) (x : M) : M :=
  if k % 2 = 0 then x else -x

/-- Finite sum over `Fin n` in an additive group. -/
def sumFin {M : Type v} [AddCommGroup M] : (n : Nat) → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-! ### 2. General-Degree Hochschild Cochain Complex -/

/-- A Hochschild `q`-cochain on `A` with values in `M`. -/
def Cochain (A : Type u) (M : Type v) (q : Nat) : Type (max u v) :=
  (Fin q → A) → M

/-- Drop the first entry of a `(q + 1)`-tuple. -/
def tailTuple {A : Type u} {q : Nat} (a : Fin (q + 1) → A) : Fin q → A :=
  fun j => a j.succ

/-- Drop the last entry of a `(q + 1)`-tuple. -/
def initTuple {A : Type u} {q : Nat} (a : Fin (q + 1) → A) : Fin q → A :=
  fun j => a j.castSucc

/-- Multiply adjacent entries `i` and `i + 1` of a `(q + 1)`-tuple. -/
def mulFace {A : Type u} [Ring A] {q : Nat} (a : Fin (q + 1) → A) (i : Fin q) : Fin q → A :=
  fun j =>
    if j.val < i.val then a j.castSucc
    else if j.val = i.val then a i.castSucc * a i.succ
    else a j.succ

/-- Standard Hochschild coboundary `δ_HH^q : C^q(A, M) → C^{q+1}(A, M)`. -/
def hochschildDiff {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) {q : Nat} (f : Cochain A M q) : Cochain A M (q + 1) :=
  fun a =>
    B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a)) +
    sumFin q (fun i => altSign (i.val + 1) (f (mulFace a i))) +
    altSign (q + 1) (B.rsmul (f (initTuple a)) (a (Fin.last q)))

/-- Diagonal enveloping-algebra action of `A × A^op` on `M`: `(a, b) ↦ (m ↦ a · m · b)`. -/
def envAct {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (a b : A) (m : M) : M :=
  B.lsmul a (B.rsmul m b)

/-! ### 3. Presheaves of Associative Algebras and the Gerstenhaber--Schack Bicomplex -/

/-- A preorder / poset of opens `P`. -/
structure Poset (P : Type w) where
  le : P → P → Prop
  le_refl : ∀ x : P, le x x
  le_trans : ∀ {x y z : P}, le x y → le y z → le x z

/-- A decreasing chain `U_0 ≥ U_1 ≥ ... ≥ U_p` in `P`. -/
structure Chain {P : Type w} (O : Poset P) (p : Nat) where
  obj : Fin (p + 1) → P
  antitone : ∀ (i j : Fin (p + 1)), i.val ≤ j.val → O.le (obj j) (obj i)

/-- Largest open `U_0` in a chain. -/
abbrev chainHead {P : Type w} {O : Poset P} {p : Nat} (c : Chain O p) : P :=
  c.obj ⟨0, Nat.succ_pos p⟩

/-- Smallest open `U_p` in a chain. -/
abbrev chainLast {P : Type w} {O : Poset P} {p : Nat} (c : Chain O p) : P :=
  c.obj (Fin.last p)

/-- Order-preserving face injection `Fin (p + 1) → Fin (p + 2)` skipping `k`. -/
def skipIdx {p : Nat} (k : Fin (p + 2)) (j : Fin (p + 1)) : Fin (p + 2) :=
  if j.val < k.val then j.castSucc else j.succ

/-- Deleting vertex `k` from a `(p + 1)`-chain yields a `p`-chain. -/
def delChain {P : Type w} {O : Poset P} {p : Nat}
    (c : Chain O (p + 1)) (k : Fin (p + 2)) : Chain O p where
  obj j := c.obj (skipIdx k j)
  antitone i j hij := by
    apply c.antitone
    unfold skipIdx
    split
    · split
      · exact hij
      · exact Nat.le_trans hij (Nat.le_succ _)
    · split
      · omega
      · exact Nat.succ_le_succ hij

/-- A presheaf of associative unital rings `alg` and bimodules `mod` over `O`. -/
structure PresheafAlgBimod {P : Type w} (O : Poset P) where
  alg : P → Type u
  algRing : ∀ U : P, Ring (alg U)
  mod : P → Type u
  modGroup : ∀ U : P, AddCommGroup (mod U)
  bimod : ∀ U : P, @Bimodule (alg U) (algRing U) (mod U) (modGroup U)
  resAlg : ∀ {U V : P}, O.le V U → alg U → alg V
  resAlg_refl : ∀ (U : P) (a : alg U), resAlg (O.le_refl U) a = a
  resAlg_comp : ∀ {U V W : P} (hVU : O.le V U) (hWV : O.le W V) (a : alg U),
    resAlg hWV (resAlg hVU a) = resAlg (O.le_trans hWV hVU) a
  resAlg_add : ∀ {U V : P} (h : O.le V U) (a b : alg U),
    letI := algRing U; letI := algRing V
    resAlg h (a + b) = resAlg h a + resAlg h b
  resAlg_mul : ∀ {U V : P} (h : O.le V U) (a b : alg U),
    letI := algRing U; letI := algRing V
    resAlg h (a * b) = resAlg h a * resAlg h b
  resAlg_one : ∀ {U V : P} (h : O.le V U),
    letI := algRing U; letI := algRing V
    resAlg h 1 = 1
  resMod : ∀ {U V : P}, O.le V U → mod U → mod V
  resMod_refl : ∀ (U : P) (m : mod U), resMod (O.le_refl U) m = m
  resMod_comp : ∀ {U V W : P} (hVU : O.le V U) (hWV : O.le W V) (m : mod U),
    resMod hWV (resMod hVU m) = resMod (O.le_trans hWV hVU) m
  resMod_add : ∀ {U V : P} (h : O.le V U) (m₁ m₂ : mod U),
    letI := modGroup U; letI := modGroup V
    resMod h (m₁ + m₂) = resMod h m₁ + resMod h m₂
  resMod_lsmul : ∀ {U V : P} (h : O.le V U) (a : alg U) (m : mod U),
    resMod h ((bimod U).lsmul a m) = (bimod V).lsmul (resAlg h a) (resMod h m)
  resMod_rsmul : ∀ {U V : P} (h : O.le V U) (m : mod U) (a : alg U),
    resMod h ((bimod U).rsmul m a) = (bimod V).rsmul (resMod h m) (resAlg h a)

/-- Bimodule structure on `F.mod V` over `F.alg U` obtained by restricting scalars along `V ≤ U`. -/
def restrictBimod {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {U V : P} (h : O.le V U) :
    @Bimodule (F.alg U) (F.algRing U) (F.mod V) (F.modGroup V) :=
  letI := F.algRing U
  letI := F.algRing V
  letI := F.modGroup V
  { lsmul := fun a m => (F.bimod V).lsmul (F.resAlg h a) m
    rsmul := fun m a => (F.bimod V).rsmul m (F.resAlg h a)
    lsmul_add := fun a m₁ m₂ => (F.bimod V).lsmul_add (F.resAlg h a) m₁ m₂
    add_lsmul := fun a b m => by
      rw [F.resAlg_add h a b]
      exact (F.bimod V).add_lsmul (F.resAlg h a) (F.resAlg h b) m
    mul_lsmul := fun a b m => by
      rw [F.resAlg_mul h a b]
      exact (F.bimod V).mul_lsmul (F.resAlg h a) (F.resAlg h b) m
    one_lsmul := fun m => by
      rw [F.resAlg_one h]
      exact (F.bimod V).one_lsmul m
    rsmul_add := fun m₁ m₂ a => (F.bimod V).rsmul_add m₁ m₂ (F.resAlg h a)
    add_rsmul := fun m a b => by
      rw [F.resAlg_add h a b]
      exact (F.bimod V).add_rsmul m (F.resAlg h a) (F.resAlg h b)
    mul_rsmul := fun m a b => by
      rw [F.resAlg_mul h a b]
      exact (F.bimod V).mul_rsmul m (F.resAlg h a) (F.resAlg h b)
    rsmul_one := fun m => by
      rw [F.resAlg_one h]
      exact (F.bimod V).rsmul_one m
    bimod_assoc := fun a m b => (F.bimod V).bimod_assoc (F.resAlg h a) m (F.resAlg h b) }

/-- A Gerstenhaber--Schack `(p, q)`-cochain assigns to each chain `c : U_0 ≥ ... ≥ U_p`
    a `q`-cochain `A(U_0)^q → M(U_p)`. -/
abbrev GSCochain {P : Type w} {O : Poset P} (F : PresheafAlgBimod O) (p q : Nat) :=
  (c : Chain O p) → Cochain (F.alg (chainHead c)) (F.mod (chainLast c)) q

/-- The `k`-th face term of the Gerstenhaber--Schack simplicial differential. -/
def gsFaceTerm {P : Type w} {O : Poset P} (F : PresheafAlgBimod O) {p q : Nat}
    (f : GSCochain F p q) (c : Chain O (p + 1)) (k : Fin (p + 2))
    (a : Fin q → F.alg (chainHead c)) : F.mod (chainLast c) :=
  have hHead : O.le (chainHead (delChain c k)) (chainHead c) :=
    c.antitone ⟨0, Nat.succ_pos (p + 1)⟩ (skipIdx k ⟨0, Nat.succ_pos p⟩) (Nat.zero_le _)
  have hLast : O.le (chainLast c) (chainLast (delChain c k)) := by
    apply c.antitone
    unfold skipIdx
    split
    · exact Nat.le_of_lt (Nat.lt_succ_self p)
    · exact Nat.le_refl (p + 1)
  F.resMod hLast (f (delChain c k) (fun j => F.resAlg hHead (a j)))

/-- Horizontal (simplicial) differential `d_S : C^{p,q} → C^{p+1,q}` of the
    Gerstenhaber--Schack bicomplex. -/
def gsSimpDiff {P : Type w} {O : Poset P} (F : PresheafAlgBimod O) {p q : Nat}
    (f : GSCochain F p q) : GSCochain F (p + 1) q :=
  fun c a =>
    letI := F.modGroup (chainLast c)
    sumFin (p + 2) (fun k => altSign k.val (gsFaceTerm F f c k a))

/-- Vertical (Hochschild) differential `δ_HH : C^{p,q} → C^{p,q+1}` of the
    Gerstenhaber--Schack bicomplex. -/
def gsHochDiff {P : Type w} {O : Poset P} (F : PresheafAlgBimod O) {p q : Nat}
    (f : GSCochain F p q) : GSCochain F p (q + 1) :=
  fun c =>
    letI := F.algRing (chainHead c)
    letI := F.modGroup (chainLast c)
    have hHL : O.le (chainLast c) (chainHead c) :=
      c.antitone ⟨0, Nat.succ_pos p⟩ (Fin.last p) (Nat.zero_le _)
    hochschildDiff (restrictBimod F hHL) (f c)

/-- A `0`-chain consisting of a single open `U`. -/
abbrev singletonChain {P : Type w} (O : Poset P) (U : P) : Chain O 0 where
  obj _ := U
  antitone _ _ _ := O.le_refl U

/-- A `1`-chain `U ≥ V` associated with `h : O.le V U`. -/
abbrev edgeChain {P : Type w} (O : Poset P) {U V : P} (h : O.le V U) : Chain O 1 where
  obj i := if i.val = 0 then U else V
  antitone i j hij := by
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp only [hi, hj, ↓reduceIte]; exact O.le_refl U
      · simp only [hi, hj, ↓reduceIte]; exact h
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte]; exact O.le_refl V

/-! ### 4. Concrete Non-Commutative Witness: `T₂(ℤ) ↠ ℤ` over the Sierpinski Poset -/

/-- Upper-triangular `2 × 2` integer matrices `((a, b), (0, c))`. -/
structure T2Z where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

instance : Zero T2Z := ⟨⟨0, 0, 0⟩⟩
instance : One T2Z := ⟨⟨1, 0, 1⟩⟩
instance : Add T2Z := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg T2Z := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Mul T2Z := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩⟩

instance : Ring T2Z where
  add_assoc
    | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.add_assoc a₁ a₂ a₃, Int.add_assoc b₁ b₂ b₃, Int.add_assoc c₁ c₂ c₃⟩
  zero_add
    | ⟨a, b, c⟩ => (T2Z.mk.injEq ..).mpr ⟨Int.zero_add a, Int.zero_add b, Int.zero_add c⟩
  add_zero
    | ⟨a, b, c⟩ => (T2Z.mk.injEq ..).mpr ⟨Int.add_zero a, Int.add_zero b, Int.add_zero c⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel
    | ⟨a, b, c⟩ => (T2Z.mk.injEq ..).mpr ⟨Int.add_left_neg a, Int.add_left_neg b, Int.add_left_neg c⟩
  add_comm
    | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.add_comm a₁ a₂, Int.add_comm b₁ b₂, Int.add_comm c₁ c₂⟩
  mul_assoc
    | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.mul_assoc a₁ a₂ a₃,
        show (a₁ * a₂) * b₃ + (a₁ * b₂ + b₁ * c₂) * c₃ = a₁ * (a₂ * b₃ + b₂ * c₃) + b₁ * (c₂ * c₃) by grind,
        Int.mul_assoc c₁ c₂ c₃⟩
  one_mul
    | ⟨a, b, c⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.one_mul a, show 1 * b + 0 * c = b by grind, Int.one_mul c⟩
  mul_one
    | ⟨a, b, c⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.mul_one a, show a * 0 + b * 1 = b by grind, Int.mul_one c⟩
  left_distrib
    | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.mul_add a₁ a₂ a₃,
        show a₁ * (b₂ + b₃) + b₁ * (c₂ + c₃) = (a₁ * b₂ + b₁ * c₂) + (a₁ * b₃ + b₁ * c₃) by grind,
        Int.mul_add c₁ c₂ c₃⟩
  right_distrib
    | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.add_mul a₁ a₂ a₃,
        show (a₁ + a₂) * b₃ + (b₁ + b₂) * c₃ = (a₁ * b₃ + b₁ * c₃) + (a₂ * b₃ + b₂ * c₃) by grind,
        Int.add_mul c₁ c₂ c₃⟩
  zero_mul
    | ⟨a, b, c⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.zero_mul a, show 0 * b + 0 * c = 0 by grind, Int.zero_mul c⟩
  mul_zero
    | ⟨a, b, c⟩ =>
      (T2Z.mk.injEq ..).mpr ⟨Int.mul_zero a, show a * 0 + b * 0 = 0 by grind, Int.mul_zero c⟩

/-- Regular bimodule of an associative ring over itself. -/
def regularBimod (A : Type u) [Ring A] : Bimodule A A where
  lsmul a m := a * m
  rsmul m a := m * a
  lsmul_add := mul_add
  add_lsmul := add_mul
  mul_lsmul := mul_assoc
  one_lsmul := one_mul
  rsmul_add := add_mul
  add_rsmul := mul_add
  mul_rsmul := fun m a b => (mul_assoc m a b).symm
  rsmul_one := mul_one
  bimod_assoc := fun a m b => (mul_assoc a m b).symm

/-- The Sierpinski poset on `Bool` (`false ≤ true`, representing `V ⊂ U`). -/
def sierpPoset : Poset Bool where
  le x y := x = false ∨ y = true
  le_refl x := by cases x <;> simp
  le_trans hxy hyz := by
    rcases hxy with rfl | h1
    · exact Or.inl rfl
    · rcases hyz with h2 | h3
      · rw [h1] at h2; cases h2
      · exact Or.inr h3

/-- Presheaf of associative rings assigning `T₂(ℤ)` to `true` and `ℤ` to `false`,
    with restriction `((a, b), (0, c)) ↦ a`, and its regular bimodule. -/
def t2Presheaf : PresheafAlgBimod sierpPoset where
  alg
    | true => T2Z
    | false => Int
  algRing
    | true => inferInstance
    | false => inferInstance
  mod
    | true => T2Z
    | false => Int
  modGroup
    | true => inferInstance
    | false => inferInstance
  bimod
    | true => regularBimod T2Z
    | false => regularBimod Int
  resAlg {U V} h :=
    match U, V, h with
    | true, true, _ => fun x => x
    | false, false, _ => fun x => x
    | true, false, _ => fun x => x.a
    | false, true, h => False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resAlg_refl U a := by cases U <;> rfl
  resAlg_comp {U V W} hVU hWV a := by
    cases U <;> cases V <;> cases W <;> try rfl
    all_goals exact False.elim (by
      cases hVU with
      | inl h1 => cases h1 <;> try cases hWV with | inl h3 => cases h3 | inr h4 => cases h4
      | inr h2 => cases h2 <;> try cases hWV with | inl h3 => cases h3 | inr h4 => cases h4)
  resAlg_add {U V} h a b := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resAlg_mul {U V} h a b := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resAlg_one {U V} h := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resMod {U V} h :=
    match U, V, h with
    | true, true, _ => fun x => x
    | false, false, _ => fun x => x
    | true, false, _ => fun x => x.a
    | false, true, h => False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resMod_refl U m := by cases U <;> rfl
  resMod_comp {U V W} hVU hWV m := by
    cases U <;> cases V <;> cases W <;> try rfl
    all_goals exact False.elim (by
      cases hVU with
      | inl h1 => cases h1 <;> try cases hWV with | inl h3 => cases h3 | inr h4 => cases h4
      | inr h2 => cases h2 <;> try cases hWV with | inl h3 => cases h3 | inr h4 => cases h4)
  resMod_add {U V} h m₁ m₂ := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resMod_lsmul {U V} h a m := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
  resMod_rsmul {U V} h m a := by
    cases U <;> cases V <;> try rfl
    exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)

/-- Main theorem establishing the Hochschild cochain complex, diagonal enveloping
    action, Gerstenhaber--Schack bicomplex for presheaves of associative algebras,
    and a concrete non-commutative witness. -/
theorem main :
    -- Part 1: General-degree Hochschild cochain complex (δ² = 0, Z⁰, Z¹)
    (∀ {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] (B : Bimodule A M),
      (∀ (q : Nat) (f : Cochain A M q) (a : Fin (q + 2) → A),
        hochschildDiff B (hochschildDiff B f) a = 0) ∧
      (∀ (f : Cochain A M 0),
        (∀ a : Fin 1 → A, hochschildDiff B f a = 0) ↔
          ∀ x : A, B.lsmul x (f Fin.elim0) = B.rsmul (f Fin.elim0) x) ∧
      (∀ (f : Cochain A M 1),
        (∀ a : Fin 2 → A, hochschildDiff B f a = 0) ↔
          ∀ x y : A,
            f (fun _ => x * y) =
              B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y)) ∧
    -- Part 2: Diagonal enveloping-algebra action A ⊗ A^op on M and restriction equivariance
    (∀ {P : Type w} (O : Poset P) (F : PresheafAlgBimod O),
      (∀ (U : P),
        letI := F.algRing U
        letI := F.modGroup U
        let B := F.bimod U
        (∀ m : F.mod U, envAct B 1 1 m = m) ∧
        (∀ (a₁ a₂ b₁ b₂ : F.alg U) (m : F.mod U),
          envAct B (a₁ * a₂) (b₂ * b₁) m = envAct B a₁ b₁ (envAct B a₂ b₂ m)) ∧
        (∀ (a₁ a₂ b : F.alg U) (m : F.mod U),
          envAct B (a₁ + a₂) b m = envAct B a₁ b m + envAct B a₂ b m) ∧
        (∀ (a b₁ b₂ : F.alg U) (m : F.mod U),
          envAct B a (b₁ + b₂) m = envAct B a b₁ m + envAct B a b₂ m) ∧
        (∀ (a b : F.alg U) (m₁ m₂ : F.mod U),
          envAct B a b (m₁ + m₂) = envAct B a b m₁ + envAct B a b m₂)) ∧
      (∀ {U V : P} (h : O.le V U) (a b : F.alg U) (m : F.mod U),
        letI := F.algRing U; letI := F.algRing V
        letI := F.modGroup U; letI := F.modGroup V
        F.resMod h (envAct (F.bimod U) a b m) =
          envAct (F.bimod V) (F.resAlg h a) (F.resAlg h b) (F.resMod h m))) ∧
    -- Part 3: Gerstenhaber--Schack bicomplex for presheaves of associative algebras
    (∀ {P : Type w} (O : Poset P) (F : PresheafAlgBimod O),
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 2))
          (a : Fin q → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        gsSimpDiff F (gsSimpDiff F f) c a = 0) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O p)
          (a : Fin (q + 2) → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        gsHochDiff F (gsHochDiff F f) c a = 0) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
          (a : Fin (q + 1) → F.alg (chainHead c)),
        gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
          (a : Fin (q + 1) → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        altSign p (gsSimpDiff F (gsHochDiff F f) c a) +
          altSign (p + 1) (gsHochDiff F (gsSimpDiff F f) c a) = 0) ∧
      (∀ (m : GSCochain F 0 0),
        ((∀ (c : Chain O 1) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F m c a = 0) ∧
          (∀ (c : Chain O 0) (a : Fin 1 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsHochDiff F m c a = 0)) ↔
        ((∀ {U V : P} (h : O.le V U),
            F.resMod h (m (singletonChain O U) Fin.elim0) =
              m (singletonChain O V) Fin.elim0) ∧
          (∀ (U : P) (x : F.alg U),
            letI := F.algRing U; letI := F.modGroup U
            (F.bimod U).lsmul x (m (singletonChain O U) Fin.elim0) =
              (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) x))) ∧
      (∀ (c₁ : GSCochain F 1 0) (d₁ : GSCochain F 0 1),
        ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
          (∀ (c : Chain O 1) (a : Fin 1 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c)
            gsSimpDiff F d₁ c a - gsHochDiff F c₁ c a = 0) ∧
          (∀ (c : Chain O 0) (a : Fin 2 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsHochDiff F d₁ c a = 0)) ↔
        ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
          (∀ {U V : P} (h : O.le V U) (x : F.alg U),
            letI := F.algRing V; letI := F.modGroup V
            d₁ (singletonChain O V) (fun _ => F.resAlg h x) -
              F.resMod h (d₁ (singletonChain O U) (fun _ => x)) =
              (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) Fin.elim0) -
              (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h x)) ∧
          (∀ (U : P) (x y : F.alg U),
            letI := F.algRing U; letI := F.modGroup U
            d₁ (singletonChain O U) (fun _ => x * y) =
              (F.bimod U).lsmul x (d₁ (singletonChain O U) (fun _ => y)) +
              (F.bimod U).rsmul (d₁ (singletonChain O U) (fun _ => x)) y)))) ∧
    -- Part 4: Concrete non-commutative presheaf witness T₂(ℤ) ↠ ℤ over Bool
    ((⟨1, 0, 0⟩ : T2Z) * ⟨0, 1, 0⟩ ≠ (⟨0, 1, 0⟩ : T2Z) * ⟨1, 0, 0⟩ ∧
      (∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 1⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf m c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (¬ ∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (∃ (c₁ : GSCochain t2Presheaf 1 0) (d₁ : GSCochain t2Presheaf 0 1),
        c₁ (edgeChain sierpPoset (Or.inl rfl : sierpPoset.le false true)) Fin.elim0 = (1 : Int) ∧
        d₁ (singletonChain sierpPoset true) (fun _ => (⟨0, 1, 0⟩ : T2Z)) = (⟨0, 1, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 2) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c)
          gsSimpDiff t2Presheaf d₁ c a - gsHochDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 2 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf d₁ c a = 0))) := by
  sorry

end OMA.S_mo_408126
