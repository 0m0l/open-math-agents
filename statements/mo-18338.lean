import Mathlib.Logic.Basic

namespace OMA.S_mo_18338

/-!
# MO 18338: Generalized Haar Measures and Semiring-Valued Integrals on Groups

Formalization from first principles of the algebraic structure, positive-characteristic
obstructions, and idempotent resolutions of semiring-valued Haar measures and convolution:

1. **Pillar 1 (Discrete Group Semiring Convolution `S[G]`):**
   For any (possibly non-commutative) semiring `S` and any finite group `G`, the
   convolution `(f ⋆ h)(x) = ⨁_{y ∈ G} f(y) ⊙ h(y⁻¹ x)` together with pointwise addition
   and the Dirac delta `δ_1` equips `G → S` with a full `Semiring` structure.
2. **Pillar 2 (Positive-Characteristic / `ℤ/nℤ` Obstruction for Haar Measures):**
   - For any group `G`, any semiring `S` of additive torsion `n` (`n · s = 0` for all `s`),
     and any left-invariant finitely additive `S`-valued measure `μ : (G → Prop) → S`,
     every subset `A ⊆ G` that admits a partition into `n` pairwise disjoint left translates
     of a single subset `B` necessarily has `μ(A) = 0`.
   - Concretely, on `(ℤ, +)` with values in `ℤ/nℤ` (`n ≥ 1`), every left-invariant finitely
     additive measure forces `μ(univ) = 0`.
3. **Pillar 3 (Idempotent Characterization & Boolean Minkowski Convolution):**
   - On any group `G` with at least two distinct elements, the existence of a finitely
     additive `S`-valued measure sending `∅ ↦ 0` and every nonempty subset to `1` forces
     `S` to be idempotent (`1 + 1 = 1`, hence `s + s = s` for all `s : S`). Conversely,
     for every idempotent semiring `S`, the nonempty-indicator measure on finite subsets
     (`List G.Carrier`) is left-invariant and finitely additive.
   - On any (not necessarily finite or discrete) group `G`, Boolean convolution
     `(X ⋆_B Y)(z) ↔ ∃ y, X y ∧ Y (y⁻¹ z)` coincides pointwise with the generalized
     Minkowski product `X · Y = { a · b | a ∈ X, b ∈ Y }`, is associative with unit `{1_G}`,
     distributes over arbitrary unions, and annihilates `∅`.
4. **Pillar 4 (Tropical `(max, +)` Semiring & Monotone Tropical Convolution):**
   The tropical `(max, +)` structure on `Option Int` (`none = -∞`) forms an idempotent
   `Semiring`, so its group convolution is associative/distributive and preserves the
   pointwise tropical order.
-/

/-! ### Part 1: Semirings, Groups, and Finite Groups -/

/-- A (possibly non-commutative) semiring structure on a fixed carrier `Carrier`. -/
structure SemiringOn (Carrier : Type) where
  zero : Carrier
  add : Carrier → Carrier → Carrier
  one : Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  zero_mul : ∀ a : Carrier, mul zero a = zero
  mul_zero : ∀ a : Carrier, mul a zero = zero
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : Carrier, mul (add a b) c = add (mul a c) (mul b c)

/-- A bundled (possibly non-commutative) semiring `(S, 0, +, 1, ·)`. -/
structure Semiring where
  Carrier : Type
  str : SemiringOn Carrier

/-- Repeated addition `n · s` in a semiring `S`. -/
def nsmul (S : Semiring) : Nat → S.Carrier → S.Carrier
  | 0, _ => S.str.zero
  | n + 1, s => S.str.add (nsmul S n s) s

/-- Sum of a list of elements in a semiring `S`. -/
def listSum (S : Semiring) : List S.Carrier → S.Carrier
  | [] => S.str.zero
  | a :: l => S.str.add a (listSum S l)

/-- A group `(G, 1, *, ⁻¹)`. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A finite group equipped with decidable equality and a duplicate-free enumeration. -/
structure FinGrp extends Grp where
  decEq : DecidableEq Carrier
  elems : List Carrier
  mem_elems : ∀ x : Carrier, x ∈ elems
  nodup_elems : elems.Nodup

/-- Discrete group semiring convolution `(f ⋆ h)(x) = ⨁_{y ∈ G} f(y) ⊙ h(y⁻¹ x)`. -/
def finConv (G : FinGrp) (S : Semiring) (f h : G.Carrier → S.Carrier) : G.Carrier → S.Carrier :=
  fun x => listSum S (G.elems.map (fun y => S.str.mul (f y) (h (G.mul (G.inv y) x))))

/-- Dirac delta function `δ_1 : G → S`. -/
def finDelta (G : FinGrp) (S : Semiring) : G.Carrier → S.Carrier :=
  fun x =>
    match G.decEq x G.one with
    | isTrue _ => S.str.one
    | isFalse _ => S.str.zero

/-! ### Part 2: Semiring-Valued Left-Invariant Measures & `ℤ/nℤ` -/

/-- A left-invariant finitely additive `S`-valued measure on subsets of a group `G`. -/
structure LeftInvMeasure (G : Grp) (S : Semiring) where
  meas : (G.Carrier → Prop) → S.Carrier
  meas_empty : meas (fun _ => False) = S.str.zero
  meas_union_disj : ∀ (A B : G.Carrier → Prop),
    (∀ x, ¬ (A x ∧ B x)) →
    meas (fun x => A x ∨ B x) = S.str.add (meas A) (meas B)
  meas_left_inv : ∀ (g : G.Carrier) (A : G.Carrier → Prop),
    meas (fun x => A (G.mul (G.inv g) x)) = meas A

/-- The additive group `(ℤ, +)`. -/
def intAddGrp : Grp where
  Carrier := Int
  one := 0
  mul := Int.add
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- The modular semiring `ℤ/(n+1)ℤ` on `Fin (n + 1)`. -/
def zmodSemiringOn (n : Nat) : SemiringOn (Fin (n + 1)) where
  zero := ⟨0, Nat.zero_lt_succ n⟩
  add := fun a b => ⟨(a.val + b.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  one := ⟨1 % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  mul := fun a b => ⟨(a.val * b.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  add_assoc := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Fin.ext
    dsimp only
    rw [Nat.add_comm]
  zero_add := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_assoc := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  zero_mul := fun _ => by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_mul, Nat.zero_mod]
  mul_zero := fun _ => by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_zero, Nat.zero_mod]
  left_distrib := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  right_distrib := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

/-- The bundled modular semiring `ℤ/(n+1)ℤ`. -/
def zmodSemiring (n : Nat) : Semiring := ⟨Fin (n + 1), zmodSemiringOn n⟩

/-! ### Part 3: Boolean Minkowski Convolution & Tropical `(max, +)` Semiring -/

/-- Boolean convolution `(X ⋆_B Y)(z) := ∃ y, X y ∧ Y (y⁻¹ z)` on an arbitrary group `G`. -/
def boolConv (G : Grp) (X Y : G.Carrier → Prop) : G.Carrier → Prop :=
  fun z => ∃ y : G.Carrier, X y ∧ Y (G.mul (G.inv y) z)

/-- Generalized Minkowski product `X · Y = { a · b | a ∈ X, b ∈ Y }` on an arbitrary group `G`. -/
def minkowskiProd (G : Grp) (X Y : G.Carrier → Prop) : G.Carrier → Prop :=
  fun z => ∃ a b : G.Carrier, X a ∧ Y b ∧ G.mul a b = z

/-- Tropical addition `max` on `Option Int` with `none = -∞`. -/
def tropAdd : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

/-- Tropical multiplication `+` on `Option Int` with `none = -∞`. -/
def tropMul : Option Int → Option Int → Option Int
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Order on `Option Int` with `none = -∞` as bottom element. -/
def tropLe : Option Int → Option Int → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Discrete group semiring convolution forms a full SemiringOn (G → S)
    (∀ (G : FinGrp) (S : Semiring),
      ∃ (SG : SemiringOn (G.Carrier → S.Carrier)),
        SG.zero = (fun _ => S.str.zero) ∧
        SG.add = (fun f h x => S.str.add (f x) (h x)) ∧
        SG.one = finDelta G S ∧
        SG.mul = finConv G S) ∧
    -- Pillar 2: Positive-characteristic / ℤ/nℤ obstruction for left-invariant Haar measures
    ((∀ (G : Grp) (S : Semiring) (μ : LeftInvMeasure G S) (n : Nat)
        (htors : ∀ s : S.Carrier, nsmul S n s = S.str.zero)
        (A B : G.Carrier → Prop) (g : Fin n → G.Carrier),
        (∀ i j : Fin n, i ≠ j → ∀ x, ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x))) →
        (∀ x, A x ↔ ∃ i : Fin n, B (G.mul (G.inv (g i)) x)) →
        μ.meas A = S.str.zero) ∧
     (∀ (n : Nat) (μ : LeftInvMeasure intAddGrp (zmodSemiring n)),
        μ.meas (fun _ => True) = (zmodSemiring n).str.zero)) ∧
    -- Pillar 3: Idempotent characterization & Boolean generalized Minkowski product
    ((∀ (G : Grp) (S : Semiring) (g1 g2 : G.Carrier), g1 ≠ g2 →
        (∃ μ : LeftInvMeasure G S, ∀ A, (∃ x, A x) → μ.meas A = S.str.one) →
        S.str.add S.str.one S.str.one = S.str.one ∧ ∀ s : S.Carrier, S.str.add s s = s) ∧
     (∀ (G : Grp) (S : Semiring), S.str.add S.str.one S.str.one = S.str.one →
        ∃ μ : List G.Carrier → S.Carrier,
          μ [] = S.str.zero ∧
          (∀ (x : G.Carrier) (l : List G.Carrier), μ (x :: l) = S.str.one) ∧
          (∀ (A B : List G.Carrier), μ (A ++ B) = S.str.add (μ A) (μ B)) ∧
          (∀ (g : G.Carrier) (A : List G.Carrier), μ (A.map (G.mul g)) = μ A)) ∧
     (∀ (G : Grp) (X Y Z : G.Carrier → Prop),
        (∀ z, boolConv G X Y z ↔ minkowskiProd G X Y z) ∧
        (∀ z, boolConv G (boolConv G X Y) Z z ↔ boolConv G X (boolConv G Y Z) z) ∧
        (∀ z, boolConv G (fun x => x = G.one) X z ↔ X z) ∧
        (∀ z, boolConv G X (fun x => x = G.one) z ↔ X z) ∧
        (∀ z, boolConv G (fun _ => False) X z ↔ False) ∧
        (∀ (I : Type) (F : I → G.Carrier → Prop) (z : G.Carrier),
          boolConv G X (fun y => ∃ i : I, F i y) z ↔ ∃ i : I, boolConv G X (F i) z))) ∧
    -- Pillar 4: Tropical (max, +) idempotent semiring and monotonicity of tropical convolution
    (∃ (T : SemiringOn (Option Int)),
      T.zero = none ∧
      T.one = some 0 ∧
      T.add = tropAdd ∧
      T.mul = tropMul ∧
      T.add T.one T.one = T.one ∧
      (∀ (G : FinGrp) (f1 f2 h1 h2 : G.Carrier → Option Int),
        (∀ x, tropLe (f1 x) (f2 x)) →
        (∀ x, tropLe (h1 x) (h2 x)) →
        ∀ x, tropLe (finConv G ⟨Option Int, T⟩ f1 h1 x) (finConv G ⟨Option Int, T⟩ f2 h2 x))) := by
  sorry

end OMA.S_mo_18338
