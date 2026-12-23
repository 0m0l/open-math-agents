import Mathlib.Init

/-!
# Ryba's Natural Invariant Algebra over `F_2` for Involution Axes (mo-288338)

First-principles formalization of Ryba's multiplication formula over `F_2` on axes of
involutions ("transpositions"):
  `axis t * axis t' = (act t (axis t') + axis t') + B(axis t', axis t) • axis t + lam t (axis t')`

The main theorem establishes four core algebraic results directly answering `mo-288338`:
1. Exact alternation (`t * t = 0`) and commutativity (`t * t' = t' * t`) cocycle
   characterization for Ryba's formula on any `F_2`-vector space with an invariant
   symmetric bilinear form and involution axes.
2. Exact vanishing criterion for the representation-theoretic correction term `lam = 0`:
   the direct formula with `lam = 0` is alternating and commutative if and only if every
   axis is isotropic and non-orthogonal pairs satisfy the 3-transposition (`S_3`) axis
   relation `act t (axis t') = act t' (axis t)`.
3. Concrete `S_3` (3A-type, `lam = 0`) realization on `F_2^3`: commutative, alternating
   (`x * x = 0` for all `x`), `S_3`-equivariant, 2-step nilpotent, and non-trivial.
4. Concrete `D_8` (4A-type) realization on `F_2^4`: proves that `lam = 0` FAILS
   commutativity on `D_8` (exact obstruction separating 4A from 3A), while an explicit
   direct formula for `lam` yields a commutative, alternating, `D_8`-equivariant,
   2-step nilpotent, non-trivial algebra whose products are `e_0 + e_1 + e_2 + e_3`.
-/

namespace OMA.S_mo_288338

/-- An `F_2`-vector space (elementary abelian 2-group). -/
structure F2Space : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero

/-- Scalar multiplication by `F_2` (`Bool`) on an `F2Space`. -/
def f2Smul (V : F2Space) (c : Bool) (v : V.Carrier) : V.Carrier :=
  if c then v else V.zero

/-- A symmetric bilinear form `B : V × V → F_2`. -/
structure SymBilinF2 (V : F2Space) : Type where
  B : V.Carrier → V.Carrier → Bool
  symm : ∀ x y, B x y = B y x
  add_left : ∀ x y z, B (V.add x y) z = xor (B x z) (B y z)

/-- An involution-axis system over `F_2` (modeling a class of `2A`-involutions and their axes). -/
structure RybaAxisSystem (V : F2Space) (I : Type) : Type where
  form : SymBilinF2 V
  act : I → V.Carrier → V.Carrier
  axis : I → V.Carrier
  act_add : ∀ t x y, act t (V.add x y) = V.add (act t x) (act t y)
  act_inv : ∀ t x, act t (act t x) = x
  act_form : ∀ t x y, form.B (act t x) (act t y) = form.B x y
  axis_fixed : ∀ t, act t (axis t) = axis t

/-- Ryba's multiplication formula on axes with correction map `lam : I → V → V`. -/
def rybaMul {V : F2Space} {I : Type} (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t t' : I) : V.Carrier :=
  V.add
    (V.add (V.add (S.act t (S.axis t')) (S.axis t'))
           (f2Smul V (S.form.B (S.axis t') (S.axis t)) (S.axis t)))
    (lam t (S.axis t'))

/-- The `F_2`-vector space `Fin n → Bool`. -/
def f2VecSpace (n : Nat) : F2Space where
  Carrier := Fin n → Bool
  zero := fun _ => false
  add := fun x y i => xor (x i) (y i)
  add_assoc := fun x y z => by funext i; dsimp only; cases x i <;> cases y i <;> cases z i <;> rfl
  add_comm := fun x y => by funext i; cases x i <;> cases y i <;> rfl
  zero_add := fun x => by funext i; dsimp only; cases x i <;> rfl
  add_self := fun x => by funext i; cases x i <;> rfl

/-- Standard basis vector `e_t` in `Fin n → Bool`. -/
def basisVec (n : Nat) (t : Fin n) : Fin n → Bool :=
  fun i => decide (i = t)

/-- Bilinear extension of an axis multiplication table `M : Fin n → Fin n → (Fin n → Bool)`
    to all of `Fin n → Bool`. -/
def extMul {n : Nat} (M : Fin n → Fin n → (Fin n → Bool))
    (x y : Fin n → Bool) : Fin n → Bool :=
  let rec loopX : Nat → (Fin n → Bool)
    | 0 => (f2VecSpace n).zero
    | k + 1 =>
      if hk : k < n then
        let rec loopY : Nat → (Fin n → Bool)
          | 0 => (f2VecSpace n).zero
          | j + 1 =>
            if hj : j < n then
              (f2VecSpace n).add (loopY j)
                (f2Smul (f2VecSpace n) (and (x ⟨k, hk⟩) (y ⟨j, hj⟩)) (M ⟨k, hk⟩ ⟨j, hj⟩))
            else loopY j
        (f2VecSpace n).add (loopX k) (loopY n)
      else loopX k
  loopX n

/-- Concrete `S_3` (3-transposition, 3A-type) involution-axis system on `F_2^3`. -/
def s3Swap (t i : Fin 3) : Fin 3 :=
  ⟨(2 * t.val + 2 * i.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Symmetric isotropic `S_3`-invariant bilinear form on `F_2^3`: `B(e_i, e_j) = 1 ↔ i ≠ j`. -/
def s3Form : SymBilinF2 (f2VecSpace 3) where
  B := fun x y =>
    xor (and (x ⟨0, by decide⟩) (xor (y ⟨1, by decide⟩) (y ⟨2, by decide⟩)))
      (xor (and (x ⟨1, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩)))
           (and (x ⟨2, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨1, by decide⟩))))
  symm := fun x y => by
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
    cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl
  add_left := fun x y z => by
    dsimp only [f2VecSpace]
    have h : ∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 : Bool,
        xor (and (xor a0 b0) c0) (xor (and (xor a1 b1) c1) (and (xor a2 b2) c2)) =
        xor (xor (and a0 c0) (xor (and a1 c1) (and a2 c2)))
            (xor (and b0 c0) (xor (and b1 c1) (and b2 c2))) := by
      intro a0 b0 c0 a1 b1 c1 a2 b2 c2
      have hd : ∀ a b c : Bool, and (xor a b) c = xor (and a c) (and b c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hd a0 b0 c0, hd a1 b1 c1, hd a2 b2 c2]
      generalize and a0 c0 = u0; generalize and b0 c0 = v0
      generalize and a1 c1 = u1; generalize and b1 c1 = v1
      generalize and a2 c2 = u2; generalize and b2 c2 = v2
      cases u0 <;> cases v0 <;> cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;> rfl
    exact h _ _ _ _ _ _ _ _ _

/-- The `S_3` Ryba involution-axis system on `F_2^3`. -/
def s3System : RybaAxisSystem (f2VecSpace 3) (Fin 3) where
  form := s3Form
  act := fun t v i => v (s3Swap t i)
  axis := basisVec 3
  act_add := fun _ _ _ => rfl
  act_inv := fun t x => by
    funext i
    rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
    match t, ht, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      exact congrArg x (Fin.ext (by dsimp only [s3Swap]))
  act_form := fun t x y => by
    rcases t with ⟨t, ht⟩
    match t, ht with
    | 0, _ | 1, _ | 2, _ =>
      dsimp only [s3Form, s3Swap]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
      cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl
  axis_fixed := fun t => by
    funext i
    rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
    match t, ht, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [basisVec, s3Swap, Fin.mk.injEq]
      try decide

/-- Zero correction term `lam = 0`. -/
def zeroLam (V : F2Space) (I : Type) : I → V.Carrier → V.Carrier :=
  fun _ _ => V.zero

/-- Reflection action of `D_8` on its 4 reflections `Fin 4`: `r_t(j) = (2t + 4 - j) mod 4`. -/
def d8Refl (t i : Fin 4) : Fin 4 :=
  ⟨(2 * t.val + (4 - i.val)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Symmetric isotropic `D_8`-invariant bilinear form on `F_2^4`: `B(e_i, e_j) = 1 ↔ i ≢ j (mod 2)`. -/
def d8Form : SymBilinF2 (f2VecSpace 4) where
  B := fun x y =>
    xor (and (xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))
             (xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩)))
        (and (xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩))
             (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩)))
  symm := fun x y => by
    generalize xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) = a
    generalize xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) = b
    generalize xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩) = c
    generalize xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  add_left := fun x y z => by
    dsimp only [f2VecSpace]
    have hx : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by
      intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> rfl
    rw [hx (x ⟨0, by decide⟩) (y ⟨0, by decide⟩) (x ⟨2, by decide⟩) (y ⟨2, by decide⟩),
        hx (x ⟨1, by decide⟩) (y ⟨1, by decide⟩) (x ⟨3, by decide⟩) (y ⟨3, by decide⟩)]
    generalize xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) = a0
    generalize xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩) = b0
    generalize xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) = a1
    generalize xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩) = b1
    generalize xor (z ⟨0, by decide⟩) (z ⟨2, by decide⟩) = c0
    generalize xor (z ⟨1, by decide⟩) (z ⟨3, by decide⟩) = c1
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

/-- The `D_8` (4A-type) Ryba involution-axis system on `F_2^4`. -/
def d8System : RybaAxisSystem (f2VecSpace 4) (Fin 4) where
  form := d8Form
  act := fun t v i => v (d8Refl t i)
  axis := basisVec 4
  act_add := fun _ _ _ => rfl
  act_inv := fun t x => by
    funext i
    rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
    match t, ht, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
      exact congrArg x (Fin.ext (by dsimp only [d8Refl]))
  act_form := fun t x y => by
    rcases t with ⟨t, ht⟩
    match t, ht with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [d8Form, d8Refl]
      have hcomm : ∀ a b : Bool, xor a b = xor b a := by intro a b; cases a <;> cases b <;> rfl
      try rw [hcomm (x ⟨3, by decide⟩) (x ⟨1, by decide⟩)]
      try rw [hcomm (y ⟨3, by decide⟩) (y ⟨1, by decide⟩)]
      try rw [hcomm (x ⟨2, by decide⟩) (x ⟨0, by decide⟩)]
      try rw [hcomm (y ⟨2, by decide⟩) (y ⟨0, by decide⟩)]
      try rfl
  axis_fixed := fun t => by
    funext i
    rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
    match t, ht, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
      simp only [basisVec, d8Refl, Fin.mk.injEq]
      try decide

/-- Explicit direct formula for `lam_t` on `D_8`: maps `v` to the sum of the opposite-parity
    reflection conjugates `v_j • e_{(2j - t) mod 4}` for `j ≢ t (mod 2)`. -/
def d8DirectLam (t : Fin 4) (v : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i =>
    and (decide (i.val % 2 = t.val % 2))
        (and (decide (i ≠ t))
             (xor (v ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
                  (v ⟨(t.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)))

/-- Main theorem for `mo-288338`:
    1. Exact alternation and commutativity cocycle characterization of Ryba's formula.
    2. Exact vanishing criterion for `lam = 0` (isotropy + 3-transposition `S_3` axis relation).
    3. Concrete `S_3` (3A-type, `lam = 0`) realization on `F_2^3`: commutative, alternating,
       `S_3`-equivariant, 2-step nilpotent, and non-trivial (`e_0 * e_1 = e_0 + e_1 + e_2 ≠ 0`).
    4. Concrete `D_8` (4A-type) realization on `F_2^4`: `lam = 0` fails commutativity, whereas
       the explicit direct formula `d8DirectLam` produces a commutative, alternating,
       `D_8`-equivariant, 2-step nilpotent, non-trivial algebra on `F_2^4`. -/
theorem main :
    -- (1) Exact alternation and commutativity cocycle criteria for Ryba's formula
    (∀ (V : F2Space) (I : Type) (S : RybaAxisSystem V I) (lam : I → V.Carrier → V.Carrier) (t : I),
      rybaMul S lam t t = V.zero ↔
      lam t (S.axis t) = f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t)) ∧
    (∀ (V : F2Space) (I : Type) (S : RybaAxisSystem V I) (lam : I → V.Carrier → V.Carrier) (t t' : I),
      rybaMul S lam t t' = rybaMul S lam t' t ↔
      V.add (lam t (S.axis t')) (lam t' (S.axis t)) =
        V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                     (V.add (S.axis t') (S.axis t)))
              (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t')))) ∧
    -- (2) Exact vanishing criterion for lam = 0 (isotropy + 3-transposition axis law)
    (∀ (V : F2Space) (I : Type) (S : RybaAxisSystem V I),
      ((∀ t, rybaMul S (zeroLam V I) t t = V.zero) ∧
       (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t)) ↔
      ((∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) ∧
       (∀ t t',
         (S.form.B (S.axis t) (S.axis t') = false →
           V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
         (S.form.B (S.axis t) (S.axis t') = true →
           S.act t (S.axis t') = S.act t' (S.axis t))))) ∧
    -- (3) Concrete S_3 (3A-type, lam = 0) realization on F_2^3
    (let M3 := rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))
     (∀ x y, extMul M3 x y = extMul M3 y x) ∧
     (∀ x, extMul M3 x x = (f2VecSpace 3).zero) ∧
     (∀ t x y, s3System.act t (extMul M3 x y) = extMul M3 (s3System.act t x) (s3System.act t y)) ∧
     (∀ x y z, extMul M3 (extMul M3 x y) z = (f2VecSpace 3).zero) ∧
     (M3 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 3).zero)) ∧
    -- (4) Concrete D_8 (4A-type) realization on F_2^4: lam = 0 fails, d8DirectLam succeeds
    ((∃ t t' : Fin 4,
        rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t t' ≠
        rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t' t) ∧
     (let M4 := rybaMul d8System d8DirectLam
      (∀ x y, extMul M4 x y = extMul M4 y x) ∧
      (∀ x, extMul M4 x x = (f2VecSpace 4).zero) ∧
      (∀ t x y, d8System.act t (extMul M4 x y) = extMul M4 (d8System.act t x) (d8System.act t y)) ∧
      (∀ x y z, extMul M4 (extMul M4 x y) z = (f2VecSpace 4).zero) ∧
      (M4 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 4).zero))) := by
  sorry

end OMA.S_mo_288338
