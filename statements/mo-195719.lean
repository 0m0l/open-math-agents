import Mathlib.Init

/-!
# Cohomology Spectral Sequence over `k[t]` (`mo-195719`)

First-principles homological algebra formalization of the generalized
Mayer-Vietoris cohomology spectral sequence and its `k[t]`-module extension
problem over an arbitrary field `k`.

A `k[t]`-module is represented as a `k`-vector space equipped with a `k`-linear
endomorphism `tAct` (multiplication by `t`). For any 2-column cochain double
complex `E` of `k[t]`-modules (modeling a 2-element cover `X = U_0 ∪ U_1` of a
filtered simplicial complex), we define from first principles:
- the total cochain complex `Tot(E)` and its degree-1 cohomology `H^1(Tot(E))`,
- the vertical cohomology `E_1`-page, the horizontal differential `d_1`, and
  the `E_∞ = E_2` page pieces `E_∞^{1,0}(E)` and `E_∞^{0,1}(E)`.

The main theorem establishes over an arbitrary field `k`:
1. **Spectral Sequence Convergence**: For every 2-column double complex `E`
   over `k[t]`, there is a short exact sequence of `k[t]`-modules
   `0 → E_∞^{1,0}(E) → H^1(Tot(E)) → E_∞^{0,1}(E) → 0`.
2. **Splitting and Torsion Bounds**: In any short exact sequence of `k[t]`-modules
   `0 → A → B → C → 0`, a `k[t]`-linear section yields `B ≅ A ⊕ C`, and if
   `t^m · A = 0` and `t^n · C = 0` then `t^(m + n) · B = 0`.
3. **Non-Uniqueness of `H^1(Tot)` from `E_∞`**: There exist two 2-column
   double complexes `E_ext` and `E_split` over `k[t]` with isomorphic `E_∞`-pages
   (`E_∞^{1,0} ≅ k[t]/(t)` and `E_∞^{0,1} ≅ k[t]/(t)` for both), yet
   `H^1(Tot(E_ext)) ≅ k[t]/(t^2)` and `H^1(Tot(E_split)) ≅ k[t]/(t) ⊕ k[t]/(t)`
   are not isomorphic as `k[t]`-modules.
-/

namespace OMA.S_mo_195719

/-- A field `k` from first principles. -/
structure FieldK where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A module over the polynomial ring `k[t]`, represented as a `k`-vector space
    equipped with a `k`-linear endomorphism `tAct` (multiplication by `t`). -/
structure KtMod (k : FieldK) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  tAct : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (k.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (k.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul k.one x = x
  tAct_add : ∀ x y, tAct (add x y) = add (tAct x) (tAct y)
  tAct_smul : ∀ c x, tAct (smul c x) = smul c (tAct x)

/-- Iterated action `t^m · x` on a `k[t]`-module. -/
def tPow {k : FieldK} (M : KtMod k) : Nat → M.Carrier → M.Carrier
  | 0, x => x
  | m + 1, x => M.tAct (tPow M m x)

/-- A `k[t]`-module homomorphism. -/
structure KtHom {k : FieldK} (A B : KtMod k) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (A.smul c x) = B.smul c (toFun x)
  map_tAct : ∀ x, toFun (A.tAct x) = B.tAct (toFun x)

/-- A `k[t]`-module isomorphism. -/
structure KtIso {k : FieldK} (A B : KtMod k) where
  toHom : KtHom A B
  invHom : KtHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Direct sum `A ⊕ B` of two `k[t]`-modules. -/
def DirectSum {k : FieldK} (A B : KtMod k) : KtMod k where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  smul c p := (A.smul c p.1, B.smul c p.2)
  tAct p := (A.tAct p.1, B.tAct p.2)
  add_assoc p q r := Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  add_comm p q := Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)
  zero_add p := Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_left_neg p := Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  smul_add c p q := Prod.ext (A.smul_add c p.1 q.1) (B.smul_add c p.2 q.2)
  add_smul c d p := Prod.ext (A.add_smul c d p.1) (B.add_smul c d p.2)
  mul_smul c d p := Prod.ext (A.mul_smul c d p.1) (B.mul_smul c d p.2)
  one_smul p := Prod.ext (A.one_smul p.1) (B.one_smul p.2)
  tAct_add p q := Prod.ext (A.tAct_add p.1 q.1) (B.tAct_add p.2 q.2)
  tAct_smul c p := Prod.ext (A.tAct_smul c p.1) (B.tAct_smul c p.2)

/-- A `k[t]`-submodule of `M`. -/
structure KtSubmod {k : FieldK} (M : KtMod k) where
  mem : M.Carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ c {x}, mem x → mem (M.smul c x)
  tAct_mem : ∀ {x}, mem x → mem (M.tAct x)

/-- The quotient setoid `M / N` defined by `x ~ y ↔ x + (-y) ∈ N`. -/
def quotSetoid {k : FieldK} (M : KtMod k) (N : KtSubmod M) : Setoid M.Carrier where
  r x y := N.mem (M.add x (M.neg y))
  iseqv :=
    { refl := fun x => by
        have h : M.add x (M.neg x) = M.zero := by rw [M.add_comm, M.add_left_neg]
        rw [h]; exact N.zero_mem
      symm := fun {x y} h => by
        have hneg : M.neg (M.add x (M.neg y)) = M.add y (M.neg x) := by
          have hadd : M.add (M.add y (M.neg x)) (M.add x (M.neg y)) = M.zero := by
            rw [M.add_assoc, ← M.add_assoc (M.neg x) x (M.neg y), M.add_left_neg,
                M.zero_add, M.add_comm y (M.neg y), M.add_left_neg]
          have h1 : M.add (M.neg (M.add x (M.neg y))) (M.add (M.add x (M.neg y)) (M.add y (M.neg x))) =
              M.add (M.neg (M.add x (M.neg y))) M.zero := by
            rw [M.add_comm (M.add x (M.neg y)) (M.add y (M.neg x)), hadd]
          rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
          exact h1.symm
        rw [← hneg]; exact N.neg_mem h
      trans := fun {x y z} hxy hyz => by
        have hsum : M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg y) y (M.neg z), M.add_left_neg, M.zero_add]
        rw [← hsum]; exact N.add_mem hxy hyz }

/-- Quotient `k[t]`-module `M / N`. -/
def QuotMod {k : FieldK} (M : KtMod k) (N : KtSubmod M) : KtMod k where
  Carrier := Quotient (quotSetoid M N)
  zero := Quotient.mk (quotSetoid M N) M.zero
  add := Quotient.lift₂ (fun x y => Quotient.mk (quotSetoid M N) (M.add x y)) (by
    intro x1 y1 x2 y2 hx hy
    apply Quotient.sound
    show N.mem (M.add (M.add x1 y1) (M.neg (M.add x2 y2)))
    have hneg : M.neg (M.add x2 y2) = M.add (M.neg x2) (M.neg y2) := by
      have hadd : M.add (M.add (M.neg x2) (M.neg y2)) (M.add x2 y2) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc (M.neg y2) x2 y2, M.add_comm (M.neg y2) x2,
            M.add_assoc x2 (M.neg y2) y2, M.add_left_neg, M.add_comm x2 M.zero,
            M.zero_add, M.add_left_neg]
      have h1 : M.add (M.neg (M.add x2 y2)) (M.add (M.add x2 y2) (M.add (M.neg x2) (M.neg y2))) =
          M.add (M.neg (M.add x2 y2)) M.zero := by
        rw [M.add_comm (M.add x2 y2), hadd]
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
      exact h1.symm
    have hrearr : M.add (M.add x1 y1) (M.add (M.neg x2) (M.neg y2)) =
        M.add (M.add x1 (M.neg x2)) (M.add y1 (M.neg y2)) := by
      rw [M.add_assoc x1 y1, ← M.add_assoc y1 (M.neg x2) (M.neg y2),
          M.add_comm y1 (M.neg x2), M.add_assoc (M.neg x2) y1 (M.neg y2), ← M.add_assoc x1]
    rw [hneg, hrearr]
    exact N.add_mem hx hy)
  neg := Quotient.lift (fun x => Quotient.mk (quotSetoid M N) (M.neg x)) (by
    intro x1 x2 hx
    apply Quotient.sound
    show N.mem (M.add (M.neg x1) (M.neg (M.neg x2)))
    have hnn : M.neg (M.neg x2) = x2 := by
      have h1 : M.add (M.neg (M.neg x2)) (M.add (M.neg x2) x2) =
          M.add (M.neg (M.neg x2)) M.zero := by rw [M.add_left_neg]
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
      exact h1.symm
    have hneg : M.neg (M.add x1 (M.neg x2)) = M.add (M.neg x1) x2 := by
      have hadd : M.add (M.add (M.neg x1) x2) (M.add x1 (M.neg x2)) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc x2 x1 (M.neg x2), M.add_comm x2 x1,
            M.add_assoc x1 x2 (M.neg x2), M.add_comm x2 (M.neg x2), M.add_left_neg,
            M.add_comm x1 M.zero, M.zero_add, M.add_left_neg]
      have h1 : M.add (M.neg (M.add x1 (M.neg x2))) (M.add (M.add x1 (M.neg x2)) (M.add (M.neg x1) x2)) =
          M.add (M.neg (M.add x1 (M.neg x2))) M.zero := by
        rw [M.add_comm (M.add x1 (M.neg x2)), hadd]
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
      exact h1.symm
    rw [hnn, ← hneg]; exact N.neg_mem hx)
  smul c := Quotient.lift (fun x => Quotient.mk (quotSetoid M N) (M.smul c x)) (by
    intro x1 x2 hx
    apply Quotient.sound
    show N.mem (M.add (M.smul c x1) (M.neg (M.smul c x2)))
    have hsneg : M.neg (M.smul c x2) = M.smul c (M.neg x2) := by
      have h0 : M.smul c M.zero = M.zero := by
        have h := M.smul_add c M.zero M.zero
        rw [M.zero_add] at h
        have h1 : M.add (M.neg (M.smul c M.zero)) (M.smul c M.zero) =
            M.add (M.neg (M.smul c M.zero)) (M.add (M.smul c M.zero) (M.smul c M.zero)) := by
          rw [← h]
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
        exact h1.symm
      have hadd : M.add (M.smul c (M.neg x2)) (M.smul c x2) = M.zero := by
        rw [← M.smul_add, M.add_left_neg, h0]
      have h1 : M.add (M.neg (M.smul c x2)) (M.add (M.smul c x2) (M.smul c (M.neg x2))) =
          M.add (M.neg (M.smul c x2)) M.zero := by
        rw [M.add_comm (M.smul c x2), hadd]
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
      exact h1.symm
    rw [hsneg, ← M.smul_add]; exact N.smul_mem c hx)
  tAct := Quotient.lift (fun x => Quotient.mk (quotSetoid M N) (M.tAct x)) (by
    intro x1 x2 hx
    apply Quotient.sound
    show N.mem (M.add (M.tAct x1) (M.neg (M.tAct x2)))
    have htneg : M.neg (M.tAct x2) = M.tAct (M.neg x2) := by
      have h0 : M.tAct M.zero = M.zero := by
        have h := M.tAct_add M.zero M.zero
        rw [M.zero_add] at h
        have h1 : M.add (M.neg (M.tAct M.zero)) (M.tAct M.zero) =
            M.add (M.neg (M.tAct M.zero)) (M.add (M.tAct M.zero) (M.tAct M.zero)) := by
          rw [← h]
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
        exact h1.symm
      have hadd : M.add (M.tAct (M.neg x2)) (M.tAct x2) = M.zero := by
        rw [← M.tAct_add, M.add_left_neg, h0]
      have h1 : M.add (M.neg (M.tAct x2)) (M.add (M.tAct x2) (M.tAct (M.neg x2))) =
          M.add (M.neg (M.tAct x2)) M.zero := by
        rw [M.add_comm (M.tAct x2), hadd]
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h1
      exact h1.symm
    rw [htneg, ← M.tAct_add]; exact N.tAct_mem hx)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => congrArg _ (M.add_assoc x y z))
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => congrArg _ (M.add_comm x y))
  zero_add := fun a => Quotient.inductionOn a (fun x => congrArg _ (M.zero_add x))
  add_left_neg := fun a => Quotient.inductionOn a (fun x => congrArg _ (M.add_left_neg x))
  smul_add := fun c a b => Quotient.inductionOn₂ a b (fun x y => congrArg _ (M.smul_add c x y))
  add_smul := fun c d a => Quotient.inductionOn a (fun x => congrArg _ (M.add_smul c d x))
  mul_smul := fun c d a => Quotient.inductionOn a (fun x => congrArg _ (M.mul_smul c d x))
  one_smul := fun a => Quotient.inductionOn a (fun x => congrArg _ (M.one_smul x))
  tAct_add := fun a b => Quotient.inductionOn₂ a b (fun x y => congrArg _ (M.tAct_add x y))
  tAct_smul := fun c a => Quotient.inductionOn a (fun x => congrArg _ (M.tAct_smul c x))

/-- Submodule viewed as a standalone `k[t]`-module. -/
def SubmodAsMod {k : FieldK} (M : KtMod k) (N : KtSubmod M) : KtMod k where
  Carrier := { x : M.Carrier // N.mem x }
  zero := ⟨M.zero, N.zero_mem⟩
  add x y := ⟨M.add x.1 y.1, N.add_mem x.2 y.2⟩
  neg x := ⟨M.neg x.1, N.neg_mem x.2⟩
  smul c x := ⟨M.smul c x.1, N.smul_mem c x.2⟩
  tAct x := ⟨M.tAct x.1, N.tAct_mem x.2⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (M.add_comm x.1 y.1)
  zero_add x := Subtype.ext (M.zero_add x.1)
  add_left_neg x := Subtype.ext (M.add_left_neg x.1)
  smul_add c x y := Subtype.ext (M.smul_add c x.1 y.1)
  add_smul c d x := Subtype.ext (M.add_smul c d x.1)
  mul_smul c d x := Subtype.ext (M.mul_smul c d x.1)
  one_smul x := Subtype.ext (M.one_smul x.1)
  tAct_add x y := Subtype.ext (M.tAct_add x.1 y.1)
  tAct_smul c x := Subtype.ext (M.tAct_smul c x.1)

/-- Exactness of a short sequence `0 → A → B → C → 0` of `k[t]`-modules. -/
def IsShortExact {k : FieldK} {A B C : KtMod k}
    (i : KtHom A B) (p : KtHom B C) : Prop :=
  (∀ x y, i.toFun x = i.toFun y → x = y) ∧
  (∀ z, ∃ y, p.toFun y = z) ∧
  (∀ y, p.toFun y = C.zero ↔ ∃ x, i.toFun x = y)

/-- The cyclic torsion `k[t]`-module `k[t]/(t)` (1-dimensional over `k`, `t = 0`). -/
def ModKt1 (k : FieldK) : KtMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  tAct _ := k.zero
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul c d x := by rw [k.mul_comm, k.left_distrib, k.mul_comm x c, k.mul_comm x d]
  mul_smul := k.mul_assoc
  one_smul := k.one_mul
  tAct_add _ _ := (k.zero_add k.zero).symm
  tAct_smul c _ := by
    have h := k.left_distrib c k.zero k.zero
    rw [k.zero_add] at h
    have h1 : k.add (k.neg (k.mul c k.zero)) (k.mul c k.zero) =
        k.add (k.neg (k.mul c k.zero)) (k.add (k.mul c k.zero) (k.mul c k.zero)) := by
      rw [← h]
    rw [k.add_left_neg, ← k.add_assoc, k.add_left_neg, k.zero_add] at h1
    exact h1

/-- The cyclic torsion `k[t]`-module `k[t]/(t^2)` (elements `a + b·t`, `t·(a, b) = (0, a)`). -/
def ModKt2 (k : FieldK) : KtMod k where
  Carrier := k.Carrier × k.Carrier
  zero := (k.zero, k.zero)
  add p q := (k.add p.1 q.1, k.add p.2 q.2)
  neg p := (k.neg p.1, k.neg p.2)
  smul c p := (k.mul c p.1, k.mul c p.2)
  tAct p := (k.zero, p.1)
  add_assoc p q r := Prod.ext (k.add_assoc p.1 q.1 r.1) (k.add_assoc p.2 q.2 r.2)
  add_comm p q := Prod.ext (k.add_comm p.1 q.1) (k.add_comm p.2 q.2)
  zero_add p := Prod.ext (k.zero_add p.1) (k.zero_add p.2)
  add_left_neg p := Prod.ext (k.add_left_neg p.1) (k.add_left_neg p.2)
  smul_add c p q := Prod.ext (k.left_distrib c p.1 q.1) (k.left_distrib c p.2 q.2)
  add_smul c d p := Prod.ext
    (by dsimp only; rw [k.mul_comm, k.left_distrib, k.mul_comm p.1 c, k.mul_comm p.1 d])
    (by dsimp only; rw [k.mul_comm, k.left_distrib, k.mul_comm p.2 c, k.mul_comm p.2 d])
  mul_smul c d p := Prod.ext (k.mul_assoc c d p.1) (k.mul_assoc c d p.2)
  one_smul p := Prod.ext (k.one_mul p.1) (k.one_mul p.2)
  tAct_add _ _ := Prod.ext (k.zero_add k.zero).symm rfl
  tAct_smul c _ := Prod.ext (by
    have h := k.left_distrib c k.zero k.zero
    rw [k.zero_add] at h
    have h1 : k.add (k.neg (k.mul c k.zero)) (k.mul c k.zero) =
        k.add (k.neg (k.mul c k.zero)) (k.add (k.mul c k.zero) (k.mul c k.zero)) := by
      rw [← h]
    rw [k.add_left_neg, ← k.add_assoc, k.add_left_neg, k.zero_add] at h1
    exact h1) rfl

/-- A 2-column cochain double complex `E_0^{p, q}` (`p ∈ {0, 1}`, `q ∈ {0, 1, 2}`)
    of `k[t]`-modules, modeling the generalized Mayer-Vietoris double complex
    for a 2-element cover `X = U_0 ∪ U_1` of a filtered simplicial complex. -/
structure TwoColDoubleComplex (k : FieldK) where
  E00 : KtMod k
  E01 : KtMod k
  E02 : KtMod k
  E10 : KtMod k
  E11 : KtMod k
  E12 : KtMod k
  dv00 : KtHom E00 E01
  dv01 : KtHom E01 E02
  dv10 : KtHom E10 E11
  dv11 : KtHom E11 E12
  dh0 : KtHom E00 E10
  dh1 : KtHom E01 E11
  dh2 : KtHom E02 E12
  dv0_sq : ∀ x, dv01.toFun (dv00.toFun x) = E02.zero
  dv1_sq : ∀ z, dv11.toFun (dv10.toFun z) = E12.zero
  comm0 : ∀ x, dh1.toFun (dv00.toFun x) = dv10.toFun (dh0.toFun x)
  comm1 : ∀ y, dh2.toFun (dv01.toFun y) = dv11.toFun (dh1.toFun y)

/-- Kernel submodule of a `k[t]`-module homomorphism. -/
def KerSubmod {k : FieldK} {A B : KtMod k} (f : KtHom A B) : KtSubmod A where
  mem x := f.toFun x = B.zero
  zero_mem := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    have h1 : B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) =
        B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) := by
      rw [← h]
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm
  add_mem hx hy := by rw [f.map_add, hx, hy, B.zero_add]
  neg_mem {x} hx := by
    have h0 : f.toFun A.zero = B.zero := by
      have h := f.map_add A.zero A.zero
      rw [A.zero_add] at h
      have h1 : B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) =
          B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) := by
        rw [← h]
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
      exact h1.symm
    have h := f.map_add (A.neg x) x
    rw [A.add_left_neg, h0, hx, B.add_comm _ B.zero, B.zero_add] at h
    exact h.symm
  smul_mem c {x} hx := by
    rw [f.map_smul, hx]
    have h := B.smul_add c B.zero B.zero
    rw [B.zero_add] at h
    have h1 : B.add (B.neg (B.smul c B.zero)) (B.smul c B.zero) =
        B.add (B.neg (B.smul c B.zero)) (B.add (B.smul c B.zero) (B.smul c B.zero)) := by
      rw [← h]
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm
  tAct_mem {x} hx := by
    rw [f.map_tAct, hx]
    have h := B.tAct_add B.zero B.zero
    rw [B.zero_add] at h
    have h1 : B.add (B.neg (B.tAct B.zero)) (B.tAct B.zero) =
        B.add (B.neg (B.tAct B.zero)) (B.add (B.tAct B.zero) (B.tAct B.zero)) := by
      rw [← h]
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm

/-- `E_∞^{1,0}(E) = coker(d_1^0 : E_1^{0,0} → E_1^{1,0})`, where `E_1^{p,0} = ker(dv^{p,0})`. -/
def EInf10 {k : FieldK} (E : TwoColDoubleComplex k) : KtMod k :=
  QuotMod (SubmodAsMod E.E10 (KerSubmod E.dv10))
    { mem := fun z => ∃ x : E.E00.Carrier, E.dv00.toFun x = E.E01.zero ∧ E.dh0.toFun x = z.1
      zero_mem := ⟨E.E00.zero, (KerSubmod E.dv00).zero_mem, (KerSubmod E.dh0).zero_mem⟩
      add_mem := fun ⟨x1, h1, e1⟩ ⟨x2, h2, e2⟩ =>
        ⟨E.E00.add x1 x2,
         by rw [E.dv00.map_add, h1, h2, E.E01.zero_add],
         by rw [E.dh0.map_add, e1, e2]; rfl⟩
      neg_mem := fun ⟨x, hx, ex⟩ =>
        ⟨E.E00.neg x, (KerSubmod E.dv00).neg_mem hx, by
          have h0 : E.dh0.toFun E.E00.zero = E.E10.zero := (KerSubmod E.dh0).zero_mem
          have h := E.dh0.map_add (E.E00.neg x) x
          rw [E.E00.add_left_neg, h0] at h
          have h2 : E.E10.add (E.dh0.toFun (E.E00.neg x)) (E.E10.add (E.dh0.toFun x) (E.E10.neg (E.dh0.toFun x))) =
              E.E10.add E.E10.zero (E.E10.neg (E.dh0.toFun x)) := by
            rw [← E.E10.add_assoc, ← h]
          rw [E.E10.add_comm (E.dh0.toFun x), E.E10.add_left_neg,
              E.E10.add_comm _ E.E10.zero, E.E10.zero_add, E.E10.zero_add, ex] at h2
          exact h2⟩
      smul_mem := fun c {_} ⟨x, hx, ex⟩ =>
        ⟨E.E00.smul c x, (KerSubmod E.dv00).smul_mem c hx, by rw [E.dh0.map_smul, ex]; rfl⟩
      tAct_mem := fun ⟨x, hx, ex⟩ =>
        ⟨E.E00.tAct x, (KerSubmod E.dv00).tAct_mem hx, by rw [E.dh0.map_tAct, ex]; rfl⟩ }

/-- `E_∞^{0,1}(E) = ker(d_1^1 : E_1^{0,1} → E_1^{1,1})`, represented as
    `{ y ∈ ker(dv01) | dh1(y) ∈ im(dv10) } / im(dv00)`. -/
def EInf01 {k : FieldK} (E : TwoColDoubleComplex k) : KtMod k :=
  let Z01 : KtSubmod E.E01 :=
    { mem := fun y => E.dv01.toFun y = E.E02.zero ∧ ∃ z : E.E10.Carrier, E.dv10.toFun z = E.dh1.toFun y
      zero_mem := ⟨(KerSubmod E.dv01).zero_mem, ⟨E.E10.zero, by
        rw [(KerSubmod E.dv10).zero_mem, (KerSubmod E.dh1).zero_mem]⟩⟩
      add_mem := fun ⟨hv1, z1, hz1⟩ ⟨hv2, z2, hz2⟩ =>
        ⟨by rw [E.dv01.map_add, hv1, hv2, E.E02.zero_add],
         ⟨E.E10.add z1 z2, by rw [E.dv10.map_add, hz1, hz2, E.dh1.map_add]⟩⟩
      neg_mem := fun {y} ⟨hv, z, hz⟩ =>
        ⟨(KerSubmod E.dv01).neg_mem hv, ⟨E.E10.neg z, by
          have map_neg : ∀ {A B : KtMod k} (f : KtHom A B) (a : A.Carrier),
              f.toFun (A.neg a) = B.neg (f.toFun a) := by
            intro A B f a
            have h0 : f.toFun A.zero = B.zero := (KerSubmod f).zero_mem
            have h := f.map_add (A.neg a) a
            rw [A.add_left_neg, h0] at h
            have h2 : B.add (f.toFun (A.neg a)) (B.add (f.toFun a) (B.neg (f.toFun a))) =
                B.add B.zero (B.neg (f.toFun a)) := by
              rw [← B.add_assoc, ← h]
            rw [B.add_comm (f.toFun a), B.add_left_neg, B.add_comm _ B.zero,
                B.zero_add, B.zero_add] at h2
            exact h2
          rw [map_neg E.dv10 z, map_neg E.dh1 y, hz]⟩⟩
      smul_mem := fun c {_} ⟨hv, z, hz⟩ =>
        ⟨(KerSubmod E.dv01).smul_mem c hv, ⟨E.E10.smul c z, by rw [E.dv10.map_smul, hz, E.dh1.map_smul]⟩⟩
      tAct_mem := fun ⟨hv, z, hz⟩ =>
        ⟨(KerSubmod E.dv01).tAct_mem hv, ⟨E.E10.tAct z, by rw [E.dv10.map_tAct, hz, E.dh1.map_tAct]⟩⟩ }
  QuotMod (SubmodAsMod E.E01 Z01)
    { mem := fun y => ∃ x : E.E00.Carrier, E.dv00.toFun x = y.1
      zero_mem := ⟨E.E00.zero, (KerSubmod E.dv00).zero_mem⟩
      add_mem := fun ⟨x1, e1⟩ ⟨x2, e2⟩ => ⟨E.E00.add x1 x2, by rw [E.dv00.map_add, e1, e2]; rfl⟩
      neg_mem := fun ⟨x, ex⟩ => ⟨E.E00.neg x, by
        have h0 : E.dv00.toFun E.E00.zero = E.E01.zero := (KerSubmod E.dv00).zero_mem
        have h := E.dv00.map_add (E.E00.neg x) x
        rw [E.E00.add_left_neg, h0] at h
        have h2 : E.E01.add (E.dv00.toFun (E.E00.neg x)) (E.E01.add (E.dv00.toFun x) (E.E01.neg (E.dv00.toFun x))) =
            E.E01.add E.E01.zero (E.E01.neg (E.dv00.toFun x)) := by
          rw [← E.E01.add_assoc, ← h]
        rw [E.E01.add_comm (E.dv00.toFun x), E.E01.add_left_neg,
            E.E01.add_comm _ E.E01.zero, E.E01.zero_add, E.E01.zero_add, ex] at h2
        exact h2⟩
      smul_mem := fun c {_} ⟨x, ex⟩ => ⟨E.E00.smul c x, by rw [E.dv00.map_smul, ex]; rfl⟩
      tAct_mem := fun ⟨x, ex⟩ => ⟨E.E00.tAct x, by rw [E.dv00.map_tAct, ex]; rfl⟩ }

/-- Total degree-1 cohomology `H^1(Tot(E)) = ker(d_Tot^1) / im(d_Tot^0)`, where
    `d_Tot^0(x) = (dv00(x), dh0(x))` and `d_Tot^1(y, z) = (dv01(y), -dh1(y) + dv10(z))`. -/
def H1Tot {k : FieldK} (E : TwoColDoubleComplex k) : KtMod k :=
  let ZTot1 : KtSubmod (DirectSum E.E01 E.E10) :=
    { mem := fun p => E.dv01.toFun p.1 = E.E02.zero ∧ E.dv10.toFun p.2 = E.dh1.toFun p.1
      zero_mem := ⟨(KerSubmod E.dv01).zero_mem, by
        dsimp only [DirectSum]; rw [(KerSubmod E.dv10).zero_mem, (KerSubmod E.dh1).zero_mem]⟩
      add_mem := fun ⟨h1, e1⟩ ⟨h2, e2⟩ =>
        ⟨by dsimp only [DirectSum]; rw [E.dv01.map_add, h1, h2, E.E02.zero_add],
         by dsimp only [DirectSum]; rw [E.dv10.map_add, e1, e2, E.dh1.map_add]⟩
      neg_mem := fun {p} ⟨hp, ep⟩ =>
        ⟨(KerSubmod E.dv01).neg_mem hp, by
          have map_neg : ∀ {A B : KtMod k} (f : KtHom A B) (a : A.Carrier),
              f.toFun (A.neg a) = B.neg (f.toFun a) := by
            intro A B f a
            have h0 : f.toFun A.zero = B.zero := (KerSubmod f).zero_mem
            have h := f.map_add (A.neg a) a
            rw [A.add_left_neg, h0] at h
            have h2 : B.add (f.toFun (A.neg a)) (B.add (f.toFun a) (B.neg (f.toFun a))) =
                B.add B.zero (B.neg (f.toFun a)) := by
              rw [← B.add_assoc, ← h]
            rw [B.add_comm (f.toFun a), B.add_left_neg, B.add_comm _ B.zero,
                B.zero_add, B.zero_add] at h2
            exact h2
          dsimp only [DirectSum]; rw [map_neg E.dv10 p.2, map_neg E.dh1 p.1, ep]⟩
      smul_mem := fun c {_} ⟨hp, ep⟩ =>
        ⟨(KerSubmod E.dv01).smul_mem c hp, by dsimp only [DirectSum]; rw [E.dv10.map_smul, ep, E.dh1.map_smul]⟩
      tAct_mem := fun ⟨hp, ep⟩ =>
        ⟨(KerSubmod E.dv01).tAct_mem hp, by dsimp only [DirectSum]; rw [E.dv10.map_tAct, ep, E.dh1.map_tAct]⟩ }
  QuotMod (SubmodAsMod (DirectSum E.E01 E.E10) ZTot1)
    { mem := fun p => ∃ x : E.E00.Carrier, E.dv00.toFun x = p.1.1 ∧ E.dh0.toFun x = p.1.2
      zero_mem := ⟨E.E00.zero, (KerSubmod E.dv00).zero_mem, (KerSubmod E.dh0).zero_mem⟩
      add_mem := fun ⟨x1, a1, b1⟩ ⟨x2, a2, b2⟩ =>
        ⟨E.E00.add x1 x2,
         by rw [E.dv00.map_add, a1, a2]; rfl,
         by rw [E.dh0.map_add, b1, b2]; rfl⟩
      neg_mem := fun ⟨x, ax, bx⟩ =>
        ⟨E.E00.neg x,
         by
          have h0 : E.dv00.toFun E.E00.zero = E.E01.zero := (KerSubmod E.dv00).zero_mem
          have h := E.dv00.map_add (E.E00.neg x) x
          rw [E.E00.add_left_neg, h0] at h
          have h2 : E.E01.add (E.dv00.toFun (E.E00.neg x)) (E.E01.add (E.dv00.toFun x) (E.E01.neg (E.dv00.toFun x))) =
              E.E01.add E.E01.zero (E.E01.neg (E.dv00.toFun x)) := by
            rw [← E.E01.add_assoc, ← h]
          rw [E.E01.add_comm (E.dv00.toFun x), E.E01.add_left_neg,
              E.E01.add_comm _ E.E01.zero, E.E01.zero_add, E.E01.zero_add, ax] at h2
          exact h2,
         by
          have h0 : E.dh0.toFun E.E00.zero = E.E10.zero := (KerSubmod E.dh0).zero_mem
          have h := E.dh0.map_add (E.E00.neg x) x
          rw [E.E00.add_left_neg, h0] at h
          have h2 : E.E10.add (E.dh0.toFun (E.E00.neg x)) (E.E10.add (E.dh0.toFun x) (E.E10.neg (E.dh0.toFun x))) =
              E.E10.add E.E10.zero (E.E10.neg (E.dh0.toFun x)) := by
            rw [← E.E10.add_assoc, ← h]
          rw [E.E10.add_comm (E.dh0.toFun x), E.E10.add_left_neg,
              E.E10.add_comm _ E.E10.zero, E.E10.zero_add, E.E10.zero_add, bx] at h2
          exact h2⟩
      smul_mem := fun c {_} ⟨x, ax, bx⟩ =>
        ⟨E.E00.smul c x, by rw [E.dv00.map_smul, ax]; rfl, by rw [E.dh0.map_smul, bx]; rfl⟩
      tAct_mem := fun ⟨x, ax, bx⟩ =>
        ⟨E.E00.tAct x, by rw [E.dv00.map_tAct, ax]; rfl, by rw [E.dh0.map_tAct, bx]; rfl⟩ }

theorem main :
    ∀ k : FieldK,
    (∀ E : TwoColDoubleComplex k,
      ∃ (i : KtHom (EInf10 E) (H1Tot E)) (p : KtHom (H1Tot E) (EInf01 E)),
        IsShortExact i p) ∧
    (∀ (A B C : KtMod k) (i : KtHom A B) (p : KtHom B C),
      IsShortExact i p →
      (∀ s : KtHom C B, (∀ c, p.toFun (s.toFun c) = c) →
        Nonempty (KtIso B (DirectSum A C))) ∧
      (∀ m n : Nat,
        (∀ a, tPow A m a = A.zero) → (∀ c, tPow C n c = C.zero) →
        ∀ b, tPow B (m + n) b = B.zero)) ∧
    (∃ E_ext E_split : TwoColDoubleComplex k,
      Nonempty (KtIso (EInf10 E_ext) (ModKt1 k)) ∧
      Nonempty (KtIso (EInf01 E_ext) (ModKt1 k)) ∧
      Nonempty (KtIso (EInf10 E_split) (ModKt1 k)) ∧
      Nonempty (KtIso (EInf01 E_split) (ModKt1 k)) ∧
      Nonempty (KtIso (H1Tot E_ext) (ModKt2 k)) ∧
      Nonempty (KtIso (H1Tot E_split) (DirectSum (ModKt1 k) (ModKt1 k))) ∧
      ¬ Nonempty (KtIso (H1Tot E_ext) (H1Tot E_split))) := by
  sorry

end OMA.S_mo_195719
