import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #243922: Non-vanishing of the Restriction Map on Schur Multipliers

Reference:
  David Stephen, "When is the restriction map res : H²(G, U(1)) → H²(Z_p × Z_p, U(1))
  not the zero map?", MathOverflow #243922 (2016),
  https://mathoverflow.net/questions/243922

We formalize the cohomological commutator-pairing criterion for the restriction map
`res_ι : H²(G, A) → H²(Z_n × Z_n, A)` with trivial action:
1. For any abelian group `G` and coefficient abelian group `A`, every 2-cocycle
   `ω : Cocycle2 G A` induces an alternating bilinear commutator pairing
   `β_ω(x, y) = ω(x, y) - ω(y, x)` depending only on the cohomology class `[ω]`,
   which vanishes on coboundaries; on `Z₂ × Z₂` with any 2-divisible `A`, `ω` is a
   coboundary iff `β_ω((1,0), (0,1)) = 0`.
2. Obstruction criterion: if `G` is abelian and `ι : Z_n × Z_n → G` sends `(1, 0)` or
   `(0, 1)` into `nG`, then `β_{res_ι ω}((1,0), (0,1)) = 0` for all `ω`; in particular
   for `n = 2` and any 2-divisible `A`, `res_ι : H²(G, A) → H²(Z₂ × Z₂, A)` is the zero map.
3. Retraction / direct-factor criterion: for any group `G` (not necessarily abelian) and
   `ι : Z_n × Z_n → G` (`n ≥ 2`) admitting a group retraction `r : G → Z_n × Z_n`, if `A`
   has an element `a ≠ 0` with `n • a = 0`, then `res_ι` is nonzero.
4. Concrete non-degenerate witnesses using the Prüfer 2-group `ℤ(2^∞) ⊂ U(1)` (`dyadicCircle`):
   - `Z₄ × Z₄` has non-trivial `H²(Z₄ × Z₄, dyadicCircle)`, yet `res_ι` is identically zero
     for every homomorphism `ι : Z₂ × Z₂ → Z₄ × Z₄` (the MO #243922 counterexample);
   - `Z₂ × Z₂ × Z₂` contains a proper subgroup `Z₂ × Z₂ ⊊ Z₂ × Z₂ × Z₂` onto which `res_ι`
     is nonzero.
-/

namespace OMA.S_mo_243922

/-! ### 1. Groups, Abelian Groups, and Group Homomorphisms -/

/-- A group structure. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- An abelian group structure (written additively). -/
structure AbGrp where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_neg : ∀ a, add a (neg a) = zero

/-- View an abelian group as a group. -/
def AbGrp.toGrp (A : AbGrp) : Grp where
  Carrier := A.Carrier
  mul := A.add
  one := A.zero
  inv := A.neg
  mul_assoc := A.add_assoc
  one_mul := A.zero_add
  mul_one := A.add_zero
  inv_mul := A.neg_add
  mul_inv := A.add_neg

/-- Natural-number scalar multiplication in an abelian group. -/
def AbGrp.nsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (A.nsmul n x) x

/-- Natural-number power in a group. -/
def Grp.npow (G : Grp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.one
  | n + 1, x => G.mul (G.npow n x) x

/-- A group homomorphism `G → H`. -/
structure GrpHom (G H : Grp) where
  fn : G.Carrier → H.Carrier
  map_mul : ∀ x y, fn (G.mul x y) = H.mul (fn x) (fn y)
  map_one : fn G.one = H.one
  map_inv : ∀ x, fn (G.inv x) = H.inv (fn x)

/-- Direct product of two groups. -/
def prodGrp (G H : Grp) : Grp where
  Carrier := G.Carrier × H.Carrier
  mul p q := (G.mul p.1 q.1, H.mul p.2 q.2)
  one := (G.one, H.one)
  inv p := (G.inv p.1, H.inv p.2)
  mul_assoc a b c := Prod.ext (G.mul_assoc a.1 b.1 c.1) (H.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (G.one_mul a.1) (H.one_mul a.2)
  mul_one a := Prod.ext (G.mul_one a.1) (H.mul_one a.2)
  inv_mul a := Prod.ext (G.inv_mul a.1) (H.inv_mul a.2)
  mul_inv a := Prod.ext (G.mul_inv a.1) (H.mul_inv a.2)

/-! ### 2. Degree-2 Group Cohomology with Trivial Action -/

/-- A 2-cocycle `ω : G × G → A` with trivial `G`-action on `A`. -/
structure Cocycle2 (G : Grp) (A : AbGrp) where
  fn : G.Carrier → G.Carrier → A.Carrier
  cocycle : ∀ x y z,
    A.add (fn x y) (fn (G.mul x y) z) = A.add (fn y z) (fn x (G.mul y z))

/-- `ω` is a 2-coboundary if `ω(x, y) = f(y) - f(xy) + f(x)` for some `f : G → A`. -/
def IsCoboundary2 (G : Grp) (A : AbGrp) (ω : Cocycle2 G A) : Prop :=
  ∃ f : G.Carrier → A.Carrier, ∀ x y,
    ω.fn x y = A.add (A.add (f y) (A.neg (f (G.mul x y)))) (f x)

/-- Two 2-cocycles represent the same class in `H²(G, A)` if their difference is a coboundary. -/
def CohomEq2 (G : Grp) (A : AbGrp) (ω₁ ω₂ : Cocycle2 G A) : Prop :=
  ∃ f : G.Carrier → A.Carrier, ∀ x y,
    A.add (ω₁.fn x y) (A.neg (ω₂.fn x y)) =
      A.add (A.add (f y) (A.neg (f (G.mul x y)))) (f x)

/-- Restriction (pullback) of a 2-cocycle along a group homomorphism `ι : H → G`. -/
def resCocycle2 {H G : Grp} {A : AbGrp} (ι : GrpHom H G) (ω : Cocycle2 G A) :
    Cocycle2 H A where
  fn x y := ω.fn (ι.fn x) (ι.fn y)
  cocycle x y z := by
    rw [ι.map_mul x y, ι.map_mul y z]
    exact ω.cocycle (ι.fn x) (ι.fn y) (ι.fn z)

/-- The commutator (alternating) pairing `β_ω(x, y) = ω(x, y) - ω(y, x)` of a 2-cocycle. -/
def commPairing {G : Grp} {A : AbGrp} (ω : Cocycle2 G A) (x y : G.Carrier) : A.Carrier :=
  A.add (ω.fn x y) (A.neg (ω.fn y x))

/-- An abelian group `A` is 2-divisible if every element is a double. -/
def IsDivisible2 (A : AbGrp) : Prop :=
  ∀ a : A.Carrier, ∃ b : A.Carrier, A.add b b = a

/-! ### 3. Concrete Finite Cyclic Products `ℤ/nℤ × ℤ/nℤ` and Prüfer 2-Group `ℤ(2^∞)` -/

/-- Additive cyclic group `ℤ/nℤ` on `Fin n` for `n > 0`. -/
def zModAb (n : Nat) (hn : 0 < n) : AbGrp where
  Carrier := Fin n
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  zero := ⟨0, hn⟩
  neg a := ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩
  add_assoc a b c := by
    apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    simp only [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext
    simp only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  neg_add a := by
    apply Fin.ext
    have hlt : a.val < n := a.isLt
    have hmod : a.val % n = a.val := Nat.mod_eq_of_lt hlt
    simp only [hmod, Nat.mod_add_mod]
    rw [Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self]
  add_neg a := by
    apply Fin.ext
    have hlt : a.val < n := a.isLt
    have hmod : a.val % n = a.val := Nat.mod_eq_of_lt hlt
    simp only [hmod, Nat.add_mod_mod]
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt), Nat.mod_self]

/-- The group `ℤ/nℤ × ℤ/nℤ`. -/
def znSqGrp (n : Nat) (hn : 0 < n) : Grp :=
  prodGrp (zModAb n hn).toGrp (zModAb n hn).toGrp

/-- Standard generators `(1, 0)` and `(0, 1)` of `ℤ/nℤ × ℤ/nℤ` for `n ≥ 2`. -/
def znGen1 (n : Nat) (hn : 1 < n) : (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).Carrier :=
  (⟨1, hn⟩, ⟨0, Nat.lt_trans Nat.zero_lt_one hn⟩)

def znGen2 (n : Nat) (hn : 1 < n) : (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).Carrier :=
  (⟨0, Nat.lt_trans Nat.zero_lt_one hn⟩, ⟨1, hn⟩)

/-- Concrete groups `Z₂ × Z₂`, `Z₄ × Z₄`, and `Z₂ × Z₂ × Z₂`. -/
def Z2xZ2 : Grp := znSqGrp 2 (by decide)
def Z4xZ4 : Grp := znSqGrp 4 (by decide)
def Z2xZ2xZ2 : Grp := prodGrp Z2xZ2 (zModAb 2 (by decide)).toGrp

/-- Equivalence relation on `Int × Nat` defining the Prüfer 2-group `ℤ(2^∞) = ℤ[1/2]/ℤ ⊂ U(1)`:
    `(m₁, k₁) ≈ (m₂, k₂)` iff `m₁ / 2^k₁ - m₂ / 2^k₂ ∈ ℤ`. -/
def dyadicRel (p q : Int × Nat) : Prop :=
  ∃ c : Int, p.1 * (2 : Int) ^ q.2 - q.1 * (2 : Int) ^ p.2 = c * (2 : Int) ^ (p.2 + q.2)

/-- Carrier of the Prüfer 2-group `ℤ(2^∞) = ℤ[1/2]/ℤ`. -/
def DyadicCircle : Type := Quot dyadicRel

private def dyadicAddRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * (2 : Int) ^ q.2 + q.1 * (2 : Int) ^ p.2, p.2 + q.2)

private def dyadicAdd : DyadicCircle → DyadicCircle → DyadicCircle :=
  Quot.lift₂ (fun p q => Quot.mk dyadicRel (dyadicAddRaw p q))
    (fun p q₁ q₂ ⟨c, hc⟩ => Quot.sound ⟨c, by
      have hsub : ∀ x y z : Int, (x + y) - (x + z) = y - z := by intros; omega
      have hX : p.1 * (2 : Int) ^ q₁.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ q₂.2) =
                p.1 * (2 : Int) ^ q₂.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ q₁.2) := by ac_rfl
      have hY : q₁.1 * (2 : Int) ^ p.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ q₂.2) =
                q₁.1 * (2 : Int) ^ q₂.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ p.2) := by ac_rfl
      have hZ : q₂.1 * (2 : Int) ^ p.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ q₁.2) =
                q₂.1 * (2 : Int) ^ q₁.2 * ((2 : Int) ^ p.2 * (2 : Int) ^ p.2) := by ac_rfl
      dsimp only [dyadicAddRaw]
      rw [Int.pow_add (2 : Int) (p.2 + q₁.2) (p.2 + q₂.2),
          Int.pow_add (2 : Int) p.2 q₂.2, Int.pow_add (2 : Int) p.2 q₁.2]
      rw [Int.add_mul, Int.add_mul, hX, hsub, hY, hZ, ← Int.sub_mul, hc,
          Int.pow_add (2 : Int) q₁.2 q₂.2]
      ac_rfl⟩)
    (fun p₁ p₂ q ⟨c, hc⟩ => Quot.sound ⟨c, by
      have hsub : ∀ x y z : Int, (y + x) - (z + x) = y - z := by intros; omega
      have hX : q.1 * (2 : Int) ^ p₁.2 * ((2 : Int) ^ p₂.2 * (2 : Int) ^ q.2) =
                q.1 * (2 : Int) ^ p₂.2 * ((2 : Int) ^ p₁.2 * (2 : Int) ^ q.2) := by ac_rfl
      have hY : p₁.1 * (2 : Int) ^ q.2 * ((2 : Int) ^ p₂.2 * (2 : Int) ^ q.2) =
                p₁.1 * (2 : Int) ^ p₂.2 * ((2 : Int) ^ q.2 * (2 : Int) ^ q.2) := by ac_rfl
      have hZ : p₂.1 * (2 : Int) ^ q.2 * ((2 : Int) ^ p₁.2 * (2 : Int) ^ q.2) =
                p₂.1 * (2 : Int) ^ p₁.2 * ((2 : Int) ^ q.2 * (2 : Int) ^ q.2) := by ac_rfl
      dsimp only [dyadicAddRaw]
      rw [Int.pow_add (2 : Int) (p₁.2 + q.2) (p₂.2 + q.2),
          Int.pow_add (2 : Int) p₂.2 q.2, Int.pow_add (2 : Int) p₁.2 q.2]
      rw [Int.add_mul, Int.add_mul, hX, hsub, hY, hZ, ← Int.sub_mul, hc,
          Int.pow_add (2 : Int) p₁.2 p₂.2]
      ac_rfl⟩)

private def dyadicNeg : DyadicCircle → DyadicCircle :=
  Quot.lift (fun p => Quot.mk dyadicRel (-p.1, p.2)) (by
    intro p q ⟨c, hc⟩
    apply Quot.sound
    refine ⟨-c, ?_⟩
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg,
        Int.add_comm, ← Int.sub_eq_add_neg, ← Int.neg_sub, hc])

/-- The Prüfer 2-group `ℤ(2^∞) = ℤ[1/2]/ℤ ⊂ U(1)` as an abelian group. -/
def dyadicCircle : AbGrp where
  Carrier := DyadicCircle
  add := dyadicAdd
  zero := Quot.mk dyadicRel (0, 0)
  neg := dyadicNeg
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        induction c using Quot.ind with
        | _ r =>
          apply Quot.sound
          refine ⟨0, ?_⟩
          rw [Int.zero_mul]
          dsimp only [dyadicAddRaw]
          rw [Int.pow_add (2 : Int) p.2 q.2, Int.pow_add (2 : Int) q.2 r.2,
              Int.pow_add (2 : Int) p.2 (q.2 + r.2), Int.pow_add (2 : Int) (p.2 + q.2) r.2,
              Int.pow_add (2 : Int) p.2 q.2, Int.pow_add (2 : Int) q.2 r.2]
          have h1 : (p.1 * (2 : Int) ^ q.2 + q.1 * (2 : Int) ^ p.2) * (2 : Int) ^ r.2 +
                    r.1 * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) =
                    p.1 * ((2 : Int) ^ q.2 * (2 : Int) ^ r.2) +
                    (q.1 * (2 : Int) ^ r.2 + r.1 * (2 : Int) ^ q.2) * (2 : Int) ^ p.2 := by
            rw [Int.add_mul, Int.add_mul]
            have t1 : p.1 * (2 : Int) ^ q.2 * (2 : Int) ^ r.2 =
                      p.1 * ((2 : Int) ^ q.2 * (2 : Int) ^ r.2) := by ac_rfl
            have t2 : q.1 * (2 : Int) ^ p.2 * (2 : Int) ^ r.2 =
                      q.1 * (2 : Int) ^ r.2 * (2 : Int) ^ p.2 := by ac_rfl
            have t3 : r.1 * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) =
                      r.1 * (2 : Int) ^ q.2 * (2 : Int) ^ p.2 := by ac_rfl
            rw [t1, t2, t3, Int.add_assoc]
          have h2 : (2 : Int) ^ p.2 * ((2 : Int) ^ q.2 * (2 : Int) ^ r.2) =
                    (2 : Int) ^ p.2 * (2 : Int) ^ q.2 * (2 : Int) ^ r.2 := by ac_rfl
          rw [h1, h2, Int.sub_self]
  add_comm a b := by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        apply Quot.sound
        refine ⟨0, ?_⟩
        rw [Int.zero_mul]
        dsimp only [dyadicAddRaw]
        rw [Int.add_comm (p.1 * _), Nat.add_comm p.2 q.2, Int.sub_self]
  zero_add a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨0, ?_⟩
      simp [dyadicAddRaw]
  add_zero a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨0, ?_⟩
      simp [dyadicAddRaw]
  neg_add a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨0, ?_⟩
      simp [dyadicAddRaw, Int.neg_mul, Int.add_left_neg]
  add_neg a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨0, ?_⟩
      simp [dyadicAddRaw, Int.neg_mul, Int.add_right_neg]

/-! ### 4. Main Theorem -/

/--
**Main Theorem (MO #243922)**:
1. **Commutator Pairing Invariant on `H²(G, A)`**:
   For any abelian group `G` and abelian group `A`, `commPairing ω` is alternating,
   bilinear, and invariant under cohomology equivalence `CohomEq2`; on `Z₂ × Z₂` with any
   2-divisible `A`, `ω` is a coboundary iff `commPairing ω (1,0) (0,1) = 0`.
2. **Obstruction / Vanishing Criterion for Abelian Groups**:
   For any abelian group `G`, `n ≥ 2`, homomorphism `ι : Z_n × Z_n → G`, and abelian group
   `A`, if `ι(1, 0) ∈ nG` or `ι(0, 1) ∈ nG`, then `commPairing (resCocycle2 ι ω) (1,0) (0,1) = 0`
   for every `ω : Cocycle2 G A`; in particular for `n = 2` and 2-divisible `A`,
   `res_ι : H²(G, A) → H²(Z₂ × Z₂, A)` is the zero map.
3. **Retraction / Direct-Factor Non-Vanishing Criterion**:
   For any group `G`, `n ≥ 2`, `ι : Z_n × Z_n → G` admitting a group retraction `r : G → Z_n × Z_n`,
   and any abelian group `A` with an element `a ≠ 0` satisfying `n • a = 0`, there exists
   `ω : Cocycle2 G A` whose restriction `resCocycle2 ι ω` is not a coboundary.
4. **Concrete Non-Degenerate Witnesses (`dyadicCircle = ℤ(2^∞) ⊂ U(1)`)**:
   - `dyadicCircle` is 2-divisible and has an element of order 2;
   - `Z₄ × Z₄` has a non-trivial 2-cocycle in `H²(Z₄ × Z₄, dyadicCircle)`, yet for every
     homomorphism `ι : Z₂ × Z₂ → Z₄ × Z₄` and every `ω : Cocycle2 Z₄×Z₄ dyadicCircle`,
     `resCocycle2 ι ω` is a coboundary (the MO #243922 counterexample);
   - `Z₂ × Z₂ × Z₂` has a proper injective subgroup `ι : Z₂ × Z₂ ⊊ Z₂ × Z₂ × Z₂` and a
     2-cocycle `ω : Cocycle2 Z₂×Z₂×Z₂ dyadicCircle` whose restriction `resCocycle2 ι ω`
     is not a coboundary.
-/
theorem main :
    -- Part 1: Commutator pairing invariant & Z₂ × Z₂ characterization
    (∀ (G A : AbGrp) (ω ω₁ ω₂ : Cocycle2 G.toGrp A),
      (∀ x, commPairing ω x x = A.zero) ∧
      (∀ x y z, commPairing ω (G.add x y) z =
        A.add (commPairing ω x z) (commPairing ω y z)) ∧
      (∀ x y z, commPairing ω x (G.add y z) =
        A.add (commPairing ω x y) (commPairing ω x z)) ∧
      (CohomEq2 G.toGrp A ω₁ ω₂ → ∀ x y, commPairing ω₁ x y = commPairing ω₂ x y)) ∧
    (∀ (A : AbGrp), IsDivisible2 A →
      ∀ (ω : Cocycle2 Z2xZ2 A),
        IsCoboundary2 Z2xZ2 A ω ↔
          commPairing ω (znGen1 2 (by decide)) (znGen2 2 (by decide)) = A.zero) ∧
    -- Part 2: Obstruction / vanishing criterion for abelian groups
    (∀ (G A : AbGrp) (n : Nat) (hn : 1 < n)
      (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G.toGrp),
      ((∃ g, G.nsmul n g = ι.fn (znGen1 n hn)) ∨
       (∃ g, G.nsmul n g = ι.fn (znGen2 n hn))) →
      ∀ ω : Cocycle2 G.toGrp A,
        commPairing (resCocycle2 ι ω) (znGen1 n hn) (znGen2 n hn) = A.zero) ∧
    (∀ (G A : AbGrp) (ι : GrpHom Z2xZ2 G.toGrp),
      IsDivisible2 A →
      ((∃ g, G.add g g = ι.fn (znGen1 2 (by decide))) ∨
       (∃ g, G.add g g = ι.fn (znGen2 2 (by decide)))) →
      ∀ ω : Cocycle2 G.toGrp A, IsCoboundary2 Z2xZ2 A (resCocycle2 ι ω)) ∧
    -- Part 3: Retraction / direct-factor non-vanishing criterion
    (∀ (G : Grp) (A : AbGrp) (n : Nat) (hn : 1 < n)
      (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G)
      (r : GrpHom G (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn))),
      (∀ x, r.fn (ι.fn x) = x) →
      (∃ a : A.Carrier, a ≠ A.zero ∧ A.nsmul n a = A.zero) →
      ∃ ω : Cocycle2 G A,
        ¬ IsCoboundary2 (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) A (resCocycle2 ι ω)) ∧
    -- Part 4: Concrete MO #243922 counterexample (Z₄ × Z₄) & positive witness (Z₂ × Z₂ × Z₂)
    (IsDivisible2 dyadicCircle ∧
     (∃ a : dyadicCircle.Carrier, a ≠ dyadicCircle.zero ∧ dyadicCircle.add a a = dyadicCircle.zero) ∧
     (∃ ω : Cocycle2 Z4xZ4 dyadicCircle, ¬ IsCoboundary2 Z4xZ4 dyadicCircle ω) ∧
     (∀ (ι : GrpHom Z2xZ2 Z4xZ4) (ω : Cocycle2 Z4xZ4 dyadicCircle),
       IsCoboundary2 Z2xZ2 dyadicCircle (resCocycle2 ι ω)) ∧
     (∃ (ι : GrpHom Z2xZ2 Z2xZ2xZ2) (ω : Cocycle2 Z2xZ2xZ2 dyadicCircle),
       (∀ x y, ι.fn x = ι.fn y → x = y) ∧
       (∃ g : Z2xZ2xZ2.Carrier, ∀ x, ι.fn x ≠ g) ∧
       ¬ IsCoboundary2 Z2xZ2 dyadicCircle (resCocycle2 ι ω))) := by
  sorry

end OMA.S_mo_243922
