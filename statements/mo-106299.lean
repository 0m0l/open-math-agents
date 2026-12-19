import Mathlib.Init

/-!
# Beilinson–Bernstein Corollary 5.2.3: Vanishing of Unmixed Hom, Unmixed Ext¹, and Mixed Ext¹

Formalization of MathOverflow 106299:
In the proof of Corollary 5.2.3 of Beilinson–Bernstein (*A proof of Jantzen conjectures*),
for pure intermediate-extension perverse sheaves `M₁, M₂` with supports `Y₁, Y₂`, why does
`Ext¹_mixed(M₁, M₂) ≠ 0` force `Y₁ ⊆ Y₂` or `Y₂ ⊆ Y₁`, and do BOTH the unmixed `Hom` and
unmixed `Ext¹` groups vanish when `Y₁ ⊈ Y₂` and `Y₂ ⊈ Y₁`?

Answer (formalized from first principles):
1. **Intersection Reduction**: By adjunction (`i_* ⊣ i^!`, `k₁^* ⊣ k₁_*`) and proper base
   change (`i₁^! ∘ i₂_* ≅ k₁_* ∘ k₂^!`) for the Cartesian square `Z = Y₁ ∩ Y₂`,
   `Ext^k_X(i₁_* F₁, i₂_* F₂) ≅ Ext^k_Z(k₁^* F₁, k₂^! F₂)` for all `k : Int`.
2. **Unmixed Vanishing (BOTH `Hom` AND `Ext¹`)**: When `Y₁ ⊈ Y₂` and `Y₂ ⊈ Y₁`, `Z = Y₁ ∩ Y₂`
   is a proper closed subset of both `Y₁` and `Y₂`. By the intermediate-extension condition
   (BBD 1.4.23), `k₁^* F₁ ∈ ᵖD^{≤ -1}(Z)` and `k₂^! F₂ ∈ ᵖD^{≥ 1}(Z)`. By perverse t-structure
   orthogonality (`a + k < b ⇒ Ext^k(D^{≤ a}, D^{≥ b}) = 0`), `Ext^k_X(i₁_* F₁, i₂_* F₂) = 0`
   for all `k ≤ 1` — in particular BOTH `Hom = 0` (`k = 0`) AND `Ext¹ = 0` (`k = 1`).
3. **Mixed Vanishing**: In the Hochschild–Serre / Frobenius exact sequence
   `0 → Hom_{X̄}(M₁, M₂)_Fr → Ext¹_mixed(M₁, M₂) → Ext¹_{X̄}(M₁, M₂)^Fr → 0`,
   vanishing of BOTH unmixed `Hom` and unmixed `Ext¹` forces `Ext¹_mixed(M₁, M₂) = 0`.
4. **Non-Vacuity and Sharpness**: Realized concretely on the crossing of two curves
   `Y₁ ∪ Y₂` meeting at a point `p`, where `Ext²(M₁, M₂) ≠ 0`, `Ext¹(M₀, M₂) ≠ 0` when
   `{p} ⊂ Y₂`, and nonzero unmixed `Hom` with zero unmixed `Ext¹` yields `Ext¹_mixed ≠ 0`.
-/

namespace OMA.S_mo_106299

/-- An abelian group defined from first principles. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- An abelian group is zero iff every element equals zero. -/
def IsZeroAb (A : AbGroup) : Prop :=
  ∀ x : A.carrier, x = A.zero

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ y : B.carrier, g.toFun y = C.zero ↔ ∃ x : A.carrier, f.toFun x = y

/-- An abelian group equipped with a Frobenius endomorphism `Fr`. -/
structure FrobModule where
  base : AbGroup
  frob : AbHom base base

/-- The subgroup of Frobenius invariants `V^Fr = { v ∈ V | Fr(v) = v }`. -/
def FrobInvariants (V : FrobModule) : AbGroup where
  carrier := { v : V.base.carrier // V.frob.toFun v = v }
  zero := ⟨V.base.zero, by
    have h0 : V.frob.toFun V.base.zero = V.base.add (V.frob.toFun V.base.zero) (V.frob.toFun V.base.zero) := by
      have hz := V.frob.map_add V.base.zero V.base.zero
      rw [V.base.zero_add] at hz
      exact hz
    have h1 := congrArg (V.base.add (V.base.neg (V.frob.toFun V.base.zero))) h0
    rw [V.base.add_left_neg, ← V.base.add_assoc, V.base.add_left_neg, V.base.zero_add] at h1
    exact h1.symm⟩
  add a b := ⟨V.base.add a.1 b.1, by
    rw [V.frob.map_add, a.2, b.2]⟩
  neg a := ⟨V.base.neg a.1, by
    have h0 : V.frob.toFun V.base.zero = V.base.zero := by
      have hz := V.frob.map_add V.base.zero V.base.zero
      rw [V.base.zero_add] at hz
      have h1 := congrArg (V.base.add (V.base.neg (V.frob.toFun V.base.zero))) hz
      rw [V.base.add_left_neg, ← V.base.add_assoc, V.base.add_left_neg, V.base.zero_add] at h1
      exact h1.symm
    have hadd : V.base.add (V.frob.toFun (V.base.neg a.1)) a.1 = V.base.zero := by
      calc V.base.add (V.frob.toFun (V.base.neg a.1)) a.1
          = V.base.add (V.frob.toFun (V.base.neg a.1)) (V.frob.toFun a.1) := by rw [a.2]
        _ = V.frob.toFun (V.base.add (V.base.neg a.1) a.1) := (V.frob.map_add _ _).symm
        _ = V.frob.toFun V.base.zero := by rw [V.base.add_left_neg]
        _ = V.base.zero := h0
    have h2 := congrArg (fun t => V.base.add t (V.base.neg a.1)) hadd
    rw [V.base.zero_add, V.base.add_assoc, V.base.add_comm a.1 (V.base.neg a.1),
        V.base.add_left_neg, V.base.add_comm, V.base.zero_add] at h2
    exact h2⟩
  add_assoc a b c := Subtype.ext (V.base.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (V.base.add_comm a.1 b.1)
  zero_add a := Subtype.ext (V.base.zero_add a.1)
  add_left_neg a := Subtype.ext (V.base.add_left_neg a.1)

/-- Equivalence relation `u ~ v ↔ ∃ w, u - v = Fr(w) - w` for Frobenius coinvariants. -/
def FrobCoinvRel (V : FrobModule) (u v : V.base.carrier) : Prop :=
  ∃ w : V.base.carrier,
    V.base.add u (V.base.neg v) = V.base.add (V.frob.toFun w) (V.base.neg w)

/-- Setoid defining Frobenius coinvariants `V_Fr = V / (Fr - 1)V`. -/
def FrobCoinvSetoid (V : FrobModule) : Setoid V.base.carrier where
  r := FrobCoinvRel V
  iseqv := by
    have add_zero : ∀ x, V.base.add x V.base.zero = x := fun x => by
      rw [V.base.add_comm, V.base.zero_add]
    have add_right_neg : ∀ x, V.base.add x (V.base.neg x) = V.base.zero := fun x => by
      rw [V.base.add_comm, V.base.add_left_neg]
    have frob_zero : V.frob.toFun V.base.zero = V.base.zero := by
      have hz := V.frob.map_add V.base.zero V.base.zero
      rw [V.base.zero_add] at hz
      have h1 := congrArg (V.base.add (V.base.neg (V.frob.toFun V.base.zero))) hz
      rw [V.base.add_left_neg, ← V.base.add_assoc, V.base.add_left_neg, V.base.zero_add] at h1
      exact h1.symm
    have neg_zero : V.base.neg V.base.zero = V.base.zero := by
      have h := V.base.add_left_neg V.base.zero
      rw [add_zero] at h
      exact h
    have neg_add : ∀ x y, V.base.neg (V.base.add x y) = V.base.add (V.base.neg x) (V.base.neg y) := by
      intro x y
      have h : V.base.add (V.base.add (V.base.neg x) (V.base.neg y)) (V.base.add x y) = V.base.zero := by
        rw [V.base.add_assoc, ← V.base.add_assoc (V.base.neg y) x y,
            V.base.add_comm (V.base.neg y) x, V.base.add_assoc x (V.base.neg y) y,
            V.base.add_left_neg, add_zero, V.base.add_left_neg]
      have h2 := congrArg (fun t => V.base.add t (V.base.neg (V.base.add x y))) h
      rw [V.base.zero_add, V.base.add_assoc, add_right_neg, add_zero] at h2
      exact h2.symm
    have neg_neg : ∀ x, V.base.neg (V.base.neg x) = x := by
      intro x
      have h := congrArg (fun t => V.base.add t x) (V.base.add_left_neg (V.base.neg x))
      rw [V.base.zero_add, V.base.add_assoc, V.base.add_left_neg, add_zero] at h
      exact h
    have frob_neg : ∀ x, V.frob.toFun (V.base.neg x) = V.base.neg (V.frob.toFun x) := by
      intro x
      have h : V.base.add (V.frob.toFun (V.base.neg x)) (V.frob.toFun x) = V.base.zero := by
        rw [← V.frob.map_add, V.base.add_left_neg, frob_zero]
      have h2 := congrArg (fun t => V.base.add t (V.base.neg (V.frob.toFun x))) h
      rw [V.base.zero_add, V.base.add_assoc, add_right_neg, add_zero] at h2
      exact h2
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨V.base.zero, by rw [add_right_neg, frob_zero, neg_zero, V.base.zero_add]⟩
    · intro x y ⟨w, hw⟩
      refine ⟨V.base.neg w, ?_⟩
      have h := congrArg V.base.neg hw
      rw [neg_add, neg_neg, V.base.add_comm (V.base.neg x) y,
          neg_add, neg_neg, V.base.add_comm (V.base.neg (V.frob.toFun w)) w] at h
      rw [frob_neg, neg_neg, V.base.add_comm (V.base.neg (V.frob.toFun w)) w]
      exact h
    · intro x y z ⟨w1, hw1⟩ ⟨w2, hw2⟩
      refine ⟨V.base.add w1 w2, ?_⟩
      have h1 : V.base.add x (V.base.neg z) =
          V.base.add (V.base.add x (V.base.neg y)) (V.base.add y (V.base.neg z)) := by
        rw [V.base.add_assoc, ← V.base.add_assoc (V.base.neg y) y (V.base.neg z),
            V.base.add_left_neg, V.base.zero_add]
      rw [h1, hw1, hw2, V.frob.map_add, neg_add]
      rw [V.base.add_assoc, ← V.base.add_assoc (V.base.neg w1) (V.frob.toFun w2) (V.base.neg w2),
          V.base.add_comm (V.base.neg w1) (V.frob.toFun w2),
          V.base.add_assoc (V.frob.toFun w2) (V.base.neg w1) (V.base.neg w2),
          ← V.base.add_assoc]

/-- The quotient abelian group of Frobenius coinvariants `V_Fr = V / (Fr - 1)V`. -/
def FrobCoinvariants (V : FrobModule) : AbGroup where
  carrier := Quotient (FrobCoinvSetoid V)
  zero := Quotient.mk (FrobCoinvSetoid V) V.base.zero
  add := Quotient.lift₂
    (fun a b => Quotient.mk (FrobCoinvSetoid V) (V.base.add a b))
    (by
      intro a1 b1 a2 b2 ⟨w1, hw1⟩ ⟨w2, hw2⟩
      apply Quotient.sound
      have add_zero : ∀ x, V.base.add x V.base.zero = x := fun x => by
        rw [V.base.add_comm, V.base.zero_add]
      have add_right_neg : ∀ x, V.base.add x (V.base.neg x) = V.base.zero := fun x => by
        rw [V.base.add_comm, V.base.add_left_neg]
      have neg_add : ∀ x y, V.base.neg (V.base.add x y) = V.base.add (V.base.neg x) (V.base.neg y) := by
        intro x y
        have h : V.base.add (V.base.add (V.base.neg x) (V.base.neg y)) (V.base.add x y) = V.base.zero := by
          rw [V.base.add_assoc, ← V.base.add_assoc (V.base.neg y) x y,
              V.base.add_comm (V.base.neg y) x, V.base.add_assoc x (V.base.neg y) y,
              V.base.add_left_neg, add_zero, V.base.add_left_neg]
        have h2 := congrArg (fun t => V.base.add t (V.base.neg (V.base.add x y))) h
        rw [V.base.zero_add, V.base.add_assoc, add_right_neg, add_zero] at h2
        exact h2.symm
      refine ⟨V.base.add w1 w2, ?_⟩
      rw [neg_add, V.frob.map_add, neg_add]
      have hl : V.base.add (V.base.add a1 b1) (V.base.add (V.base.neg a2) (V.base.neg b2)) =
          V.base.add (V.base.add a1 (V.base.neg a2)) (V.base.add b1 (V.base.neg b2)) := by
        rw [V.base.add_assoc, ← V.base.add_assoc b1 (V.base.neg a2) (V.base.neg b2),
            V.base.add_comm b1 (V.base.neg a2), V.base.add_assoc (V.base.neg a2) b1 (V.base.neg b2),
            ← V.base.add_assoc]
      have hr : V.base.add (V.base.add (V.frob.toFun w1) (V.frob.toFun w2))
            (V.base.add (V.base.neg w1) (V.base.neg w2)) =
          V.base.add (V.base.add (V.frob.toFun w1) (V.base.neg w1))
            (V.base.add (V.frob.toFun w2) (V.base.neg w2)) := by
        rw [V.base.add_assoc, ← V.base.add_assoc (V.frob.toFun w2) (V.base.neg w1) (V.base.neg w2),
            V.base.add_comm (V.frob.toFun w2) (V.base.neg w1),
            V.base.add_assoc (V.base.neg w1) (V.frob.toFun w2) (V.base.neg w2),
            ← V.base.add_assoc]
      rw [hl, hr, hw1, hw2])
  neg := Quotient.lift
    (fun a => Quotient.mk (FrobCoinvSetoid V) (V.base.neg a))
    (by
      intro a b ⟨w, hw⟩
      apply Quotient.sound
      have add_zero : ∀ x, V.base.add x V.base.zero = x := fun x => by
        rw [V.base.add_comm, V.base.zero_add]
      have add_right_neg : ∀ x, V.base.add x (V.base.neg x) = V.base.zero := fun x => by
        rw [V.base.add_comm, V.base.add_left_neg]
      have frob_zero : V.frob.toFun V.base.zero = V.base.zero := by
        have hz := V.frob.map_add V.base.zero V.base.zero
        rw [V.base.zero_add] at hz
        have h1 := congrArg (V.base.add (V.base.neg (V.frob.toFun V.base.zero))) hz
        rw [V.base.add_left_neg, ← V.base.add_assoc, V.base.add_left_neg, V.base.zero_add] at h1
        exact h1.symm
      have neg_add : ∀ x y, V.base.neg (V.base.add x y) = V.base.add (V.base.neg x) (V.base.neg y) := by
        intro x y
        have h : V.base.add (V.base.add (V.base.neg x) (V.base.neg y)) (V.base.add x y) = V.base.zero := by
          rw [V.base.add_assoc, ← V.base.add_assoc (V.base.neg y) x y,
              V.base.add_comm (V.base.neg y) x, V.base.add_assoc x (V.base.neg y) y,
              V.base.add_left_neg, add_zero, V.base.add_left_neg]
        have h2 := congrArg (fun t => V.base.add t (V.base.neg (V.base.add x y))) h
        rw [V.base.zero_add, V.base.add_assoc, add_right_neg, add_zero] at h2
        exact h2.symm
      have frob_neg : ∀ x, V.frob.toFun (V.base.neg x) = V.base.neg (V.frob.toFun x) := by
        intro x
        have h : V.base.add (V.frob.toFun (V.base.neg x)) (V.frob.toFun x) = V.base.zero := by
          rw [← V.frob.map_add, V.base.add_left_neg, frob_zero]
        have h2 := congrArg (fun t => V.base.add t (V.base.neg (V.frob.toFun x))) h
        rw [V.base.zero_add, V.base.add_assoc, add_right_neg, add_zero] at h2
        exact h2
      refine ⟨V.base.neg w, ?_⟩
      have h := congrArg V.base.neg hw
      rw [neg_add, neg_add] at h
      rw [frob_neg]
      exact h)
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    exact congrArg (Quotient.mk (FrobCoinvSetoid V)) (V.base.add_assoc x y z)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    exact congrArg (Quotient.mk (FrobCoinvSetoid V)) (V.base.add_comm x y)
  zero_add a := by
    refine Quotient.inductionOn a (fun x => ?_)
    exact congrArg (Quotient.mk (FrobCoinvSetoid V)) (V.base.zero_add x)
  add_left_neg a := by
    refine Quotient.inductionOn a (fun x => ?_)
    exact congrArg (Quotient.mk (FrobCoinvSetoid V)) (V.base.add_left_neg x)

/-- The Hochschild–Serre / Frobenius short exact sequence relating mixed `Ext¹` to
    unmixed `Hom` coinvariants and unmixed `Ext¹` invariants:
    `0 → Hom_{X̄}(M₁, M₂)_Fr --ι--> Ext¹_mixed(M₁, M₂) --π--> Ext¹_{X̄}(M₁, M₂)^Fr → 0`. -/
structure MixedExtSequence (H E1 : FrobModule) (E1_mixed : AbGroup) where
  iota : AbHom (FrobCoinvariants H) E1_mixed
  pi : AbHom E1_mixed (FrobInvariants E1)
  exact_mid : ExactAt iota pi
  iota_inj : ∀ x, iota.toFun x = E1_mixed.zero → x = (FrobCoinvariants H).zero
  pi_surj : ∀ z, ∃ y, pi.toFun y = z

/-- A shift-graded additive category equipped with a t-structure (BBD Definition 1.3.1). -/
structure TStructureCat where
  Obj : Type
  Hom : Obj → Obj → AbGroup
  shift : Int → Obj → Obj
  shiftHomIso : ∀ (k : Int) (A B : Obj), AbIso (Hom A B) (Hom (shift k A) (shift k B))
  shiftAddIso : ∀ (a b : Int) (A B : Obj),
    AbIso (Hom A (shift b (shift a B))) (Hom A (shift (a + b) B))
  shiftZeroRight : ∀ (A B : Obj), AbIso (Hom A (shift 0 B)) (Hom A B)
  le0 : Obj → Prop
  ge0 : Obj → Prop
  le0_shift_add : ∀ (a b : Int) (A : Obj), le0 (shift b (shift a A)) ↔ le0 (shift (a + b) A)
  ge0_shift_add : ∀ (a b : Int) (A : Obj), ge0 (shift b (shift a A)) ↔ ge0 (shift (a + b) A)
  ortho : ∀ A B, le0 A → ge0 (shift 1 B) → IsZeroAb (Hom A B)
  le0_mono : ∀ A, le0 A → le0 (shift 1 A)
  ge0_mono : ∀ A, ge0 (shift 1 A) → ge0 A

/-- `A ∈ D^{≤ n}` defined as `A[n] ∈ D^{≤ 0}`. -/
def InLe (C : TStructureCat) (n : Int) (A : C.Obj) : Prop :=
  C.le0 (C.shift n A)

/-- `A ∈ D^{≥ n}` defined as `A[n] ∈ D^{≥ 0}`. -/
def InGe (C : TStructureCat) (n : Int) (A : C.Obj) : Prop :=
  C.ge0 (C.shift n A)

/-- `Ext^k(A, B) := Hom(A, B[k])`. -/
def Ext (C : TStructureCat) (k : Int) (A B : C.Obj) : AbGroup :=
  C.Hom A (C.shift k B)

/-- A space with a family of closed subsets closed under intersection and containing the whole space. -/
structure ClosedSpace where
  Pt : Type
  Closed : Type
  mem : Closed → Pt → Prop
  inter : Closed → Closed → Closed
  mem_inter : ∀ Y₁ Y₂ x, mem (inter Y₁ Y₂) x ↔ mem Y₁ x ∧ mem Y₂ x
  top : Closed
  mem_top : ∀ x, mem top x

/-- Inclusion of closed subsets `Z ⊆ Y`. -/
def SubClosed (S : ClosedSpace) (Z Y : S.Closed) : Prop :=
  ∀ x, S.mem Z x → S.mem Y x

/-- Strict inclusion of closed subsets `Z ⊂neq Y`. -/
def ProperSubClosed (S : ClosedSpace) (Z Y : S.Closed) : Prop :=
  SubClosed S Z Y ∧ ¬ SubClosed S Y Z

/-- A system of perverse t-structure categories over closed subsets of `S`,
    with pushforward `i_*`, pullback `i^*`, exceptional pullback `i^!`,
    standard adjunctions (`i^* ⊣ i_* ⊣ i^!`), shift compatibility, and
    proper base change `i₁^! ∘ i₂_* ≅ k₁_* ∘ k₂^!` on `Z = Y₁ ∩ Y₂`. -/
structure PerverseSupportSystem (S : ClosedSpace) where
  cat : S.Closed → TStructureCat
  push : ∀ {Z Y : S.Closed}, SubClosed S Z Y → (cat Z).Obj → (cat Y).Obj
  pullStar : ∀ {Z Y : S.Closed}, SubClosed S Z Y → (cat Y).Obj → (cat Z).Obj
  pullShriek : ∀ {Z Y : S.Closed}, SubClosed S Z Y → (cat Y).Obj → (cat Z).Obj
  adjStarPush : ∀ {Z Y : S.Closed} (h : SubClosed S Z Y) (A : (cat Y).Obj) (B : (cat Z).Obj),
    AbIso ((cat Y).Hom A (push h B)) ((cat Z).Hom (pullStar h A) B)
  adjPushShriek : ∀ {Z Y : S.Closed} (h : SubClosed S Z Y) (A : (cat Z).Obj) (B : (cat Y).Obj),
    AbIso ((cat Y).Hom (push h A) B) ((cat Z).Hom A (pullShriek h B))
  pushShiftIso : ∀ {Z Y : S.Closed} (h : SubClosed S Z Y) (k : Int)
    (A : (cat Y).Obj) (B : (cat Z).Obj),
    AbIso ((cat Y).Hom A ((cat Y).shift k (push h B)))
          ((cat Y).Hom A (push h ((cat Z).shift k B)))
  pullShriekShiftIso : ∀ {Z Y : S.Closed} (h : SubClosed S Z Y) (k : Int)
    (A : (cat Z).Obj) (B : (cat Y).Obj),
    AbIso ((cat Z).Hom A ((cat Z).shift k (pullShriek h B)))
          ((cat Z).Hom A (pullShriek h ((cat Y).shift k B)))
  baseChangeIso : ∀ (Y₁ Y₂ : S.Closed)
    (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
    (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
    (A : (cat Y₁).Obj) (F₂ : (cat Y₂).Obj),
    AbIso ((cat Y₁).Hom A (pullShriek h₁ (push h₂ F₂)))
          ((cat Y₁).Hom A (push k₁ (pullShriek k₂ F₂)))

/-- BBD Proposition 1.4.23 characterization of an intermediate extension `j_{!*} L` on `Y`:
    `F` is perverse (`∈ ᵖD^{≤ 0}(Y) ∩ ᵖD^{≥ 0}(Y)`) and for every proper closed subset `Z ⊂neq Y`,
    `k^* F ∈ ᵖD^{≤ -1}(Z)` and `k^! F ∈ ᵖD^{≥ 1}(Z)`. -/
def IsIntermediateExtension {S : ClosedSpace} (P : PerverseSupportSystem S)
    (Y : S.Closed) (F : (P.cat Y).Obj) : Prop :=
  InLe (P.cat Y) 0 F ∧ InGe (P.cat Y) 0 F ∧
    ∀ (Z : S.Closed) (h : SubClosed S Z Y), ProperSubClosed S Z Y →
      InLe (P.cat Z) (-1) (P.pullStar h F) ∧ InGe (P.cat Z) 1 (P.pullShriek h F)

/-- Points (strata) of the crossing of two curves `Y₁ ∪ Y₂` meeting at a point `p`. -/
inductive CrossPt where
  | p : CrossPt
  | u1 : CrossPt
  | u2 : CrossPt
  deriving DecidableEq

/-- Closed subsets of `Y₁ ∪ Y₂`: `∅`, `{p}`, `Y₁ = {p, u₁}`, `Y₂ = {p, u₂}`, `X = {p, u₁, u₂}`. -/
inductive CrossClosed where
  | empty : CrossClosed
  | pt : CrossClosed
  | curve1 : CrossClosed
  | curve2 : CrossClosed
  | all : CrossClosed
  deriving DecidableEq

/-- Membership of a stratum in a closed subset of the crossing-curves space. -/
def crossMem : CrossClosed → CrossPt → Prop
  | .empty, _ => False
  | .pt, .p => True
  | .pt, _ => False
  | .curve1, .p => True
  | .curve1, .u1 => True
  | .curve1, .u2 => False
  | .curve2, .p => True
  | .curve2, .u1 => False
  | .curve2, .u2 => True
  | .all, _ => True

/-- Intersection of closed subsets in the crossing-curves space. -/
def crossInter : CrossClosed → CrossClosed → CrossClosed
  | .empty, _ => .empty
  | _, .empty => .empty
  | .pt, _ => .pt
  | _, .pt => .pt
  | .curve1, .curve1 => .curve1
  | .curve1, .curve2 => .pt
  | .curve1, .all => .curve1
  | .curve2, .curve1 => .pt
  | .curve2, .curve2 => .curve2
  | .curve2, .all => .curve2
  | .all, Y => Y

/-- The concrete 3-stratum crossing-curves space `X = Y₁ ∪ Y₂` (`Y₁ ∩ Y₂ = {p}`). -/
def CrossSpace : ClosedSpace where
  Pt := CrossPt
  Closed := CrossClosed
  mem := crossMem
  inter := crossInter
  mem_inter Y₁ Y₂ x := by
    cases Y₁ <;> cases Y₂ <;> cases x <;> simp [crossMem, crossInter]
  top := .all
  mem_top x := by cases x <;> trivial

/-- Main theorem answering MathOverflow 106299 (Beilinson–Bernstein Corollary 5.2.3):
    (A) For any perverse support system `P` and intermediate extensions `F₁` on `Y₁`, `F₂` on `Y₂`:
        1. Intersection reduction: `Ext^k_X(i₁_* F₁, i₂_* F₂) ≅ Ext^k_Z(k₁^* F₁, k₂^! F₂)` for all `k`.
        2. Unmixed vanishing: if `Y₁ ⊈ Y₂` and `Y₂ ⊈ Y₁`, then `Ext^k_X(i₁_* F₁, i₂_* F₂) = 0` for
           all `k ≤ 1` — in particular BOTH unmixed `Hom = 0` (`k = 0`) AND unmixed `Ext¹ = 0` (`k = 1`).
        3. Mixed vanishing: via any Frobenius Hochschild–Serre sequence `MixedExtSequence`,
           `Ext¹_mixed(M₁, M₂) = 0`.
        4. Contrapositive (Corollary 5.2.3): if `Ext¹_mixed(M₁, M₂) ≠ 0` (with decidable inclusion),
           then `Y₁ ⊆ Y₂ ∨ Y₂ ⊆ Y₁`.
    (B) Concrete non-vacuity and sharpness on `CrossSpace` (`Y₁ ∪ Y₂`, `Y₁ ∩ Y₂ = {p}`):
        There exists a concrete `PerverseSupportSystem CrossSpace` with intermediate extensions
        `M₁` on `Y₁`, `M₂` on `Y₂`, `M₀` on `{p}` and Frobenius sequences such that:
        - `Y₁ ⊈ Y₂`, `Y₂ ⊈ Y₁`, `Hom(M₁, M₂) = 0`, `Ext¹(M₁, M₂) = 0`, `Ext¹_mixed(M₁, M₂) = 0`,
        - Sharpness in degree 2: `Ext²(M₁, M₂) ≠ 0`,
        - Sharpness when `{p} ⊂ Y₂`: `Ext¹(M₀, M₂) ≠ 0` and `Ext¹_mixed(M₀, M₂) ≠ 0`,
        - Necessity of unmixed `Hom = 0`: an explicit `MixedExtSequence` has unmixed `Ext¹ = 0`,
          unmixed `Hom ≠ 0`, and `Ext¹_mixed ≠ 0`. -/
theorem main :
    (∀ (S : ClosedSpace) (P : PerverseSupportSystem S)
      (Y₁ Y₂ : S.Closed)
      (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
      (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
      (F₁ : (P.cat Y₁).Obj) (F₂ : (P.cat Y₂).Obj),
      (∀ k : Int, Nonempty (AbIso
        (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))
        (Ext (P.cat (S.inter Y₁ Y₂)) k (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂)))) ∧
      (IsIntermediateExtension P Y₁ F₁ →
       IsIntermediateExtension P Y₂ F₂ →
       ¬ SubClosed S Y₁ Y₂ → ¬ SubClosed S Y₂ Y₁ →
        (∀ k : Int, k ≤ 1 → IsZeroAb (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))) ∧
        IsZeroAb ((P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂)) ∧
        IsZeroAb (Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂)) ∧
        (∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
          H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
          E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
          MixedExtSequence H E1 E1_mixed →
          IsZeroAb E1_mixed)) ∧
      (IsIntermediateExtension P Y₁ F₁ →
       IsIntermediateExtension P Y₂ F₂ →
       (SubClosed S Y₁ Y₂ ∨ ¬ SubClosed S Y₁ Y₂) →
       (SubClosed S Y₂ Y₁ ∨ ¬ SubClosed S Y₂ Y₁) →
       ∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
         H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
         E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
         MixedExtSequence H E1 E1_mixed →
         ¬ IsZeroAb E1_mixed →
         SubClosed S Y₁ Y₂ ∨ SubClosed S Y₂ Y₁)) ∧
    (∃ (P : PerverseSupportSystem CrossSpace)
      (h1 : SubClosed CrossSpace .curve1 .all)
      (h2 : SubClosed CrossSpace .curve2 .all)
      (h0 : SubClosed CrossSpace .pt .all)
      (F1 : (P.cat .curve1).Obj)
      (F2 : (P.cat .curve2).Obj)
      (F0 : (P.cat .pt).Obj)
      (H12 E12 : FrobModule) (Emix12 : AbGroup)
      (H02 E02 : FrobModule) (Emix02 : AbGroup),
      IsIntermediateExtension P .curve1 F1 ∧
      IsIntermediateExtension P .curve2 F2 ∧
      IsIntermediateExtension P .pt F0 ∧
      ¬ SubClosed CrossSpace .curve1 .curve2 ∧
      ¬ SubClosed CrossSpace .curve2 .curve1 ∧
      H12.base = (P.cat .all).Hom (P.push h1 F1) (P.push h2 F2) ∧
      E12.base = Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H12 E12 Emix12) ∧
      IsZeroAb ((P.cat .all).Hom (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb (Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb Emix12 ∧
      ¬ IsZeroAb (Ext (P.cat .all) 2 (P.push h1 F1) (P.push h2 F2)) ∧
      H02.base = (P.cat .all).Hom (P.push h0 F0) (P.push h2 F2) ∧
      E02.base = Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H02 E02 Emix02) ∧
      ¬ IsZeroAb (Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2)) ∧
      ¬ IsZeroAb Emix02) ∧
    (∃ (H E1 : FrobModule) (E1_mixed : AbGroup),
      Nonempty (MixedExtSequence H E1 E1_mixed) ∧
      IsZeroAb E1.base ∧ ¬ IsZeroAb H.base ∧ ¬ IsZeroAb E1_mixed) := by
  sorry

end OMA.S_mo_106299

