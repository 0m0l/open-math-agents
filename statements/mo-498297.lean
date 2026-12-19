import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_498297

/-!
# Outer Automorphisms of Simple Real Lie Algebras and Satake Diagrams

For a simple complex Lie algebra, the outer automorphism group is isomorphic to
the automorphism group of its Dynkin diagram. For a simple real Lie algebra
(classified by its Satake diagram, a Dynkin diagram equipped with black/white
coloring and a Satake involution `τ`), the situation differs in two essential
ways formalized here from first principles:

1. **Satake automorphism group embeds into Dynkin automorphisms**: for every
   Satake diagram `S`, the automorphisms `SatakeAut S` (Dynkin automorphisms
   preserving black vertices and commuting with `τ`) form a group that embeds
   injectively as a subgroup of `DynkinAut S.dynkin`.
2. **Symmetry breaking by Satake coloring (`D₄` triality)**: the complex `D₄`
   Dynkin diagram has automorphism group of order `6` (`S₃`), whereas a real
   form of `D₄` with one black outer vertex has Satake automorphism group of
   order `2` (`S₂`), and the `A₃` Satake diagram with nontrivial involution
   retains automorphism group of order `2`.
3. **Nontrivial outer automorphisms with trivial Satake diagram (`sl₂(ℝ)`)**:
   the `A₁` Satake diagram has trivial automorphism group (order `1`), yet over
   any real-like commutative ring `R` (in which `1 + 1 ≠ 0` and `-1` is not a
   square, e.g. `ℤ`, `ℚ`, `ℝ`), the Lie algebra `sl₂(R)` admits an involutive
   Lie algebra automorphism `θ(h, e, f) = (h, -e, -f)` (`θ ≠ id`) that does not
   belong to the inner automorphism group `Ad(SL₂(R))`.
-/

/-- A Dynkin diagram encoded by its vertex type `V` and Cartan matrix `cartan`. -/
structure DynkinDiagram where
  V : Type
  cartan : V → V → Int

/-- An automorphism of a Dynkin diagram: a bijection preserving the Cartan matrix. -/
structure DynkinAut (D : DynkinDiagram) where
  toFun : D.V → D.V
  invFun : D.V → D.V
  left_inv : ∀ v : D.V, invFun (toFun v) = v
  right_inv : ∀ v : D.V, toFun (invFun v) = v
  map_cartan : ∀ u v : D.V, D.cartan (toFun u) (toFun v) = D.cartan u v

/-- Identity Dynkin automorphism. -/
def dynkinAutId (D : DynkinDiagram) : DynkinAut D where
  toFun := fun v => v
  invFun := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_cartan := fun _ _ => rfl

/-- Composition of Dynkin automorphisms. -/
def dynkinAutComp {D : DynkinDiagram} (g f : DynkinAut D) : DynkinAut D where
  toFun := fun v => g.toFun (f.toFun v)
  invFun := fun v => f.invFun (g.invFun v)
  left_inv := fun v => by rw [g.left_inv, f.left_inv]
  right_inv := fun v => by rw [f.right_inv, g.right_inv]
  map_cartan := fun u v => by rw [g.map_cartan, f.map_cartan]

/-- Inverse of a Dynkin automorphism. -/
def dynkinAutInv {D : DynkinDiagram} (f : DynkinAut D) : DynkinAut D where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_cartan := fun u v => by
    have h := f.map_cartan (f.invFun u) (f.invFun v)
    rw [f.right_inv, f.right_inv] at h
    exact h.symm

/-- A Satake diagram of a real semisimple Lie algebra: a Dynkin diagram with
a set of black (compact/imaginary) roots and an involutive diagram automorphism
`tau` fixing all black roots. -/
structure SatakeDiagram where
  dynkin : DynkinDiagram
  isBlack : dynkin.V → Bool
  tau : dynkin.V → dynkin.V
  tau_invol : ∀ v : dynkin.V, tau (tau v) = v
  tau_cartan : ∀ u v : dynkin.V, dynkin.cartan (tau u) (tau v) = dynkin.cartan u v
  tau_black : ∀ v : dynkin.V, isBlack v = true → tau v = v

/-- An automorphism of a Satake diagram: a Dynkin automorphism preserving the
black/white coloring and commuting with the Satake involution `tau`. -/
structure SatakeAut (S : SatakeDiagram) where
  toDynkin : DynkinAut S.dynkin
  map_black : ∀ v : S.dynkin.V, S.isBlack (toDynkin.toFun v) = S.isBlack v
  comm_tau : ∀ v : S.dynkin.V, toDynkin.toFun (S.tau v) = S.tau (toDynkin.toFun v)

/-- Identity Satake automorphism. -/
def satakeAutId (S : SatakeDiagram) : SatakeAut S where
  toDynkin := dynkinAutId S.dynkin
  map_black := fun _ => rfl
  comm_tau := fun _ => rfl

/-- Composition of Satake automorphisms. -/
def satakeAutComp {S : SatakeDiagram} (g f : SatakeAut S) : SatakeAut S where
  toDynkin := dynkinAutComp g.toDynkin f.toDynkin
  map_black := fun v => by
    change S.isBlack (g.toDynkin.toFun (f.toDynkin.toFun v)) = S.isBlack v
    rw [g.map_black, f.map_black]
  comm_tau := fun v => by
    change g.toDynkin.toFun (f.toDynkin.toFun (S.tau v)) =
      S.tau (g.toDynkin.toFun (f.toDynkin.toFun v))
    rw [f.comm_tau, g.comm_tau]

/-- Inverse of a Satake automorphism. -/
def satakeAutInv {S : SatakeDiagram} (f : SatakeAut S) : SatakeAut S where
  toDynkin := dynkinAutInv f.toDynkin
  map_black := fun v => by
    change S.isBlack (f.toDynkin.invFun v) = S.isBlack v
    have h := f.map_black (f.toDynkin.invFun v)
    rw [f.toDynkin.right_inv] at h
    exact h.symm
  comm_tau := fun v => by
    change f.toDynkin.invFun (S.tau v) = S.tau (f.toDynkin.invFun v)
    have h := congrArg f.toDynkin.invFun (f.comm_tau (f.toDynkin.invFun v))
    rw [f.toDynkin.left_inv, f.toDynkin.right_inv] at h
    exact h.symm

/-- A commutative ring in which `1 + 1 ≠ 0` and `-1` is not a square (such as
`ℤ`, `ℚ`, or `ℝ`), capturing the algebraic obstruction to innerness in `sl₂(ℝ)`. -/
structure RealLikeRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_comm : ∀ x y : carrier, add x y = add y x
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : carrier, add zero x = x
  add_neg_cancel : ∀ x : carrier, add x (neg x) = zero
  mul_comm : ∀ x y : carrier, mul x y = mul y x
  mul_assoc : ∀ x y z : carrier, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : carrier, mul one x = x
  left_distrib : ∀ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)
  two_ne_zero : add one one ≠ zero
  sq_ne_neg_one : ∀ a : carrier, mul a a ≠ neg one

/-- Elements of `sl₂(R)` represented as `(h, e, f)` for the traceless matrix
`[[h, e], [f, -h]]`. -/
abbrev Sl2 (R : RealLikeRing) : Type := R.carrier × R.carrier × R.carrier

def sl2Add (R : RealLikeRing) (x y : Sl2 R) : Sl2 R :=
  (R.add x.1 y.1, R.add x.2.1 y.2.1, R.add x.2.2 y.2.2)

/-- Lie bracket on `sl₂(R)` given by matrix commutator. -/
def sl2Bracket (R : RealLikeRing) (x y : Sl2 R) : Sl2 R :=
  let two := R.add R.one R.one
  (R.add (R.mul x.2.1 y.2.2) (R.neg (R.mul x.2.2 y.2.1)),
   R.mul two (R.add (R.mul x.1 y.2.1) (R.neg (R.mul x.2.1 y.1))),
   R.mul two (R.add (R.mul x.2.2 y.1) (R.neg (R.mul x.1 y.2.2))))

/-- The outer involution `θ(h, e, f) = (h, -e, -f)` on `sl₂(R)`, induced by
conjugation by `diag(1, -1)` (determinant `-1`). -/
def sl2Outer (R : RealLikeRing) (x : Sl2 R) : Sl2 R :=
  (x.1, R.neg x.2.1, R.neg x.2.2)

/-- Adjoint action of a matrix `[[a, b], [c, d]] ∈ SL₂(R)` on `sl₂(R)` via
`g X g⁻¹`. -/
def sl2Ad (R : RealLikeRing) (a b c d : R.carrier) (x : Sl2 R) : Sl2 R :=
  let two := R.add R.one R.one
  (R.add (R.add (R.mul (R.add (R.mul a d) (R.mul b c)) x.1)
      (R.neg (R.mul (R.mul a c) x.2.1)))
    (R.mul (R.mul b d) x.2.2),
   R.add (R.add (R.neg (R.mul two (R.mul (R.mul a b) x.1)))
      (R.mul (R.mul a a) x.2.1))
    (R.neg (R.mul (R.mul b b) x.2.2)),
   R.add (R.add (R.mul two (R.mul (R.mul c d) x.1))
      (R.neg (R.mul (R.mul c c) x.2.1)))
    (R.mul (R.mul d d) x.2.2))

theorem main :
    -- 1. SatakeAut S forms a group embedding injectively into DynkinAut S.dynkin:
    (∀ (S : SatakeDiagram),
      (∀ f g h : SatakeAut S,
        satakeAutComp (satakeAutComp f g) h = satakeAutComp f (satakeAutComp g h)) ∧
      (∀ f : SatakeAut S,
        satakeAutComp (satakeAutId S) f = f ∧
        satakeAutComp f (satakeAutId S) = f ∧
        satakeAutComp f (satakeAutInv f) = satakeAutId S ∧
        satakeAutComp (satakeAutInv f) f = satakeAutId S) ∧
      (∀ f g : SatakeAut S,
        (satakeAutComp f g).toDynkin = dynkinAutComp f.toDynkin g.toDynkin) ∧
      (∀ f g : SatakeAut S, f.toDynkin = g.toDynkin → f = g)) ∧
    -- 2. Symmetry breaking on D₄: |Aut(Dynkin(D₄))| = 6 vs |Aut(Satake(D₄))| = 2,
    --    and nontrivial involution on A₃ with |Aut(Satake(A₃))| = 2:
    (∃ (SD4 : SatakeDiagram)
        (d₁ d₂ d₃ d₄ d₅ d₆ : DynkinAut SD4.dynkin)
        (s₁ s₂ : SatakeAut SD4),
      d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₁ ≠ d₄ ∧ d₁ ≠ d₅ ∧ d₁ ≠ d₆ ∧
      d₂ ≠ d₃ ∧ d₂ ≠ d₄ ∧ d₂ ≠ d₅ ∧ d₂ ≠ d₆ ∧
      d₃ ≠ d₄ ∧ d₃ ≠ d₅ ∧ d₃ ≠ d₆ ∧
      d₄ ≠ d₅ ∧ d₄ ≠ d₆ ∧ d₅ ≠ d₆ ∧
      (∀ d : DynkinAut SD4.dynkin,
        d = d₁ ∨ d = d₂ ∨ d = d₃ ∨ d = d₄ ∨ d = d₅ ∨ d = d₆) ∧
      s₁ ≠ s₂ ∧
      (∀ s : SatakeAut SD4, s = s₁ ∨ s = s₂)) ∧
    (∃ (SA3 : SatakeDiagram) (s₁ s₂ : SatakeAut SA3),
      (∃ v : SA3.dynkin.V, SA3.tau v ≠ v) ∧
      s₁ ≠ s₂ ∧
      (∀ s : SatakeAut SA3, s = s₁ ∨ s = s₂)) ∧
    -- 3. A₁ has trivial Satake automorphism group (order 1), yet sl₂(R) over any
    --    real-like ring R (witnessed by ℤ) has a nontrivial involutive outer
    --    automorphism θ ∉ Ad(SL₂(R)):
    (∃ (SA1 : SatakeDiagram),
      (∀ s : SatakeAut SA1, s = satakeAutId SA1)) ∧
    (∃ R : RealLikeRing, R.one ≠ R.zero) ∧
    (∀ (R : RealLikeRing),
      (∀ x y : Sl2 R, sl2Outer R (sl2Add R x y) = sl2Add R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x y : Sl2 R,
        sl2Outer R (sl2Bracket R x y) = sl2Bracket R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x : Sl2 R, sl2Outer R (sl2Outer R x) = x) ∧
      (∃ x : Sl2 R, sl2Outer R x ≠ x) ∧
      (∀ (a b c d : R.carrier),
        R.add (R.mul a d) (R.neg (R.mul b c)) = R.one →
        ∃ x : Sl2 R, sl2Ad R a b c d x ≠ sl2Outer R x)) := by
  sorry

end OMA.S_mo_498297
