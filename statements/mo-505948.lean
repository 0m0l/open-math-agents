import Mathlib.Init

/-!
# MathOverflow 505948: Behavior of Normal Invariants under Spherical Fibrations and Sphere Bundles

We formalize the surgery-theoretic normal-invariant isomorphism
`N_C(M) ≃ [M, G/C]` (for `C = O` or `C = TOP`) and its behavior under pullback
along a map `f : E → M` (such as a sphere bundle or spherical fibration) via
2-term classifying chain complexes modeling the homotopy fiber sequence
`G/C → BC → BG`:
1. **Browder–Novikov bijection**: For any classifying map `j : BC → BG`, Spivak
   normal fibration `ν`, and manifold normal-bundle basepoint `β`, the canonical
   difference map `normalPhi` gives a bijection `HoLift j ν ≃ HoFib j`.
2. **Exact affine defect law & commutativity criterion**: For any pullback `f`
   equipped with a vertical `C`-bundle reduction `v`,
   `normalPhi_E (pullbackLift f v η) = pullbackFib f (normalPhi_M η) + defect`,
   so the square commutes if and only if `defect = 0` (equivalently `f* β_M = β_E`).
3. **Sphere bundle commutativity**: For any `C`-bundle (including sphere bundles
   over `S^k`) where `β_E` is the canonical bundle-splitting normal structure
   `f* ν_M ⊕ ν_f`, the diagram commutes unconditionally.
4. **Non-degeneracy & counterexamples**: Explicit realizations of (a) a
   nontrivial commuting bundle with distinct normal invariants, (b) a twisted
   fibration where the square fails to commute at every normal invariant, and
   (c) an obstructed spherical fibration whose normal-invariant set is empty
   while `[E, G/C]` is nontrivial.
-/

namespace OMA.S_mo_505948

/-- An abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.carrier → H.carrier
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

/-- A 2-term chain complex of abelian groups `deg1 --d--> deg0`, modeling a
1-truncated classifying spectrum evaluated on a space (e.g. `[X, BC]` or `[X, BG]`). -/
structure Chain2 where
  deg0 : AbGroup
  deg1 : AbGroup
  d : AbHom deg1 deg0

/-- A chain map between 2-term chain complexes. -/
structure ChainMap2 (A B : Chain2) where
  f0 : AbHom A.deg0 B.deg0
  f1 : AbHom A.deg1 B.deg1
  comm : ∀ u, f0.toFun (A.d.toFun u) = B.d.toFun (f1.toFun u)

/-- A cocycle in the homotopy fiber `hofib(j : A → B)`, modeling an element of `[X, G/C]`. -/
structure FibCocycle {A B : Chain2} (j : ChainMap2 A B) where
  alpha : A.deg0.carrier
  h : B.deg1.carrier
  cond : B.d.toFun h = j.f0.toFun alpha

/-- Homotopy equivalence relation on homotopy-fiber cocycles. -/
def FibRel {A B : Chain2} (j : ChainMap2 A B) (c1 c2 : FibCocycle j) : Prop :=
  ∃ u : A.deg1.carrier,
    A.d.toFun u = A.deg0.add c1.alpha (A.deg0.neg c2.alpha) ∧
    B.deg1.add c1.h (B.deg1.neg c2.h) = j.f1.toFun u

/-- The homotopy-fiber group `π_0(hofib(j))`, modeling `[X, G/C]`. -/
def HoFib {A B : Chain2} (j : ChainMap2 A B) : Type :=
  Quot (FibRel j)

/-- A cocycle lifting a Spivak normal fibration `ν` along `j : BC → BG`, modeling a
normal invariant in `N_C(X, ν)`. -/
structure LiftCocycle {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier) where
  xi : A.deg0.carrier
  h : B.deg1.carrier
  cond : B.d.toFun h = B.deg0.add (j.f0.toFun xi) (B.deg0.neg ν)

/-- Homotopy equivalence relation on normal-invariant lifts of `ν`. -/
def LiftRel {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (x1 x2 : LiftCocycle j ν) : Prop :=
  ∃ u : A.deg1.carrier,
    A.d.toFun u = A.deg0.add x1.xi (A.deg0.neg x2.xi) ∧
    B.deg1.add x1.h (B.deg1.neg x2.h) = j.f1.toFun u

/-- The set of normal invariants `N_C(X, ν) = π_0(hofib_ν(j))`. -/
def HoLift {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier) : Type :=
  Quot (LiftRel j ν)

/-- The zero cocycle in `FibCocycle j`. -/
def fibZeroCocycle {A B : Chain2} (j : ChainMap2 A B) : FibCocycle j where
  alpha := A.deg0.zero
  h := B.deg1.zero
  cond := by
    have h0 : ∀ (G H : AbGroup) (f : AbHom G H), f.toFun G.zero = H.zero := by
      intro G H f
      have h1 : H.add (H.neg (f.toFun G.zero)) (f.toFun G.zero) =
          H.add (H.neg (f.toFun G.zero)) (H.add (f.toFun G.zero) (f.toFun G.zero)) := by
        have h2 : f.toFun G.zero = H.add (f.toFun G.zero) (f.toFun G.zero) := by
          rw [← f.map_add, G.zero_add]
        exact congrArg (H.add (H.neg (f.toFun G.zero))) h2
      rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
      exact h1.symm
    rw [h0 B.deg1 B.deg0 B.d, h0 A.deg0 B.deg0 j.f0]

/-- The zero element of `HoFib j`. -/
def fibZero {A B : Chain2} (j : ChainMap2 A B) : HoFib j :=
  Quot.mk (FibRel j) (fibZeroCocycle j)

/-- Addition of homotopy-fiber cocycles. -/
def fibAddCocycle {A B : Chain2} {j : ChainMap2 A B}
    (c1 c2 : FibCocycle j) : FibCocycle j where
  alpha := A.deg0.add c1.alpha c2.alpha
  h := B.deg1.add c1.h c2.h
  cond := by
    rw [B.d.map_add, j.f0.map_add, c1.cond, c2.cond]

/-- Addition on `HoFib j`. -/
def fibAdd {A B : Chain2} (j : ChainMap2 A B) (x y : HoFib j) : HoFib j :=
  Quot.liftOn x
    (fun c1 => Quot.liftOn y
      (fun c2 => Quot.mk (FibRel j) (fibAddCocycle c1 c2))
      (fun c2 c2' h2 => by
        apply Quot.sound
        rcases h2 with ⟨u, hu1, hu2⟩
        refine ⟨u, ?_, ?_⟩
        · dsimp only [fibAddCocycle]; rw [hu1]
          have hneg : ∀ (G : AbGroup) (a b : G.carrier),
              G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
            intro G a b
            have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
              rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
                  G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
                  G.zero_add, G.add_left_neg]
            have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
            rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
                G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
            exact h2.symm
          rw [hneg A.deg0 c1.alpha c2'.alpha, A.deg0.add_assoc,
              ← A.deg0.add_assoc c2.alpha (A.deg0.neg c1.alpha),
              A.deg0.add_comm c2.alpha (A.deg0.neg c1.alpha),
              A.deg0.add_assoc (A.deg0.neg c1.alpha) c2.alpha (A.deg0.neg c2'.alpha),
              ← A.deg0.add_assoc c1.alpha (A.deg0.neg c1.alpha),
              A.deg0.add_comm c1.alpha (A.deg0.neg c1.alpha),
              A.deg0.add_left_neg, A.deg0.zero_add]
        · dsimp only [fibAddCocycle]; rw [← hu2]
          have hneg : ∀ (G : AbGroup) (a b : G.carrier),
              G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
            intro G a b
            have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
              rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
                  G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
                  G.zero_add, G.add_left_neg]
            have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
            rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
                G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
            exact h2.symm
          rw [hneg B.deg1 c1.h c2'.h, B.deg1.add_assoc,
              ← B.deg1.add_assoc c2.h (B.deg1.neg c1.h),
              B.deg1.add_comm c2.h (B.deg1.neg c1.h),
              B.deg1.add_assoc (B.deg1.neg c1.h) c2.h (B.deg1.neg c2'.h),
              ← B.deg1.add_assoc c1.h (B.deg1.neg c1.h),
              B.deg1.add_comm c1.h (B.deg1.neg c1.h),
              B.deg1.add_left_neg, B.deg1.zero_add]))
    (fun c1 c1' h1 => by
      induction y using Quot.ind with
      | _ c2 =>
        apply Quot.sound
        rcases h1 with ⟨u, hu1, hu2⟩
        refine ⟨u, ?_, ?_⟩
        · dsimp only [fibAddCocycle]; rw [hu1]
          have hneg : ∀ (G : AbGroup) (a b : G.carrier),
              G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
            intro G a b
            have h1' : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
              rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
                  G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
                  G.zero_add, G.add_left_neg]
            have h2' := congrArg (fun z => G.add z (G.neg (G.add a b))) h1'
            rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
                G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2'
            exact h2'.symm
          rw [hneg A.deg0 c1'.alpha c2.alpha, A.deg0.add_assoc,
              ← A.deg0.add_assoc c2.alpha (A.deg0.neg c1'.alpha),
              A.deg0.add_comm c2.alpha (A.deg0.neg c1'.alpha),
              A.deg0.add_assoc (A.deg0.neg c1'.alpha) c2.alpha (A.deg0.neg c2.alpha),
              A.deg0.add_comm c2.alpha (A.deg0.neg c2.alpha),
              A.deg0.add_left_neg, A.deg0.add_comm _ A.deg0.zero, A.deg0.zero_add]
        · dsimp only [fibAddCocycle]; rw [← hu2]
          have hneg : ∀ (G : AbGroup) (a b : G.carrier),
              G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
            intro G a b
            have h1' : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
              rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
                  G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
                  G.zero_add, G.add_left_neg]
            have h2' := congrArg (fun z => G.add z (G.neg (G.add a b))) h1'
            rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
                G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2'
            exact h2'.symm
          rw [hneg B.deg1 c1'.h c2.h, B.deg1.add_assoc,
              ← B.deg1.add_assoc c2.h (B.deg1.neg c1'.h),
              B.deg1.add_comm c2.h (B.deg1.neg c1'.h),
              B.deg1.add_assoc (B.deg1.neg c1'.h) c2.h (B.deg1.neg c2.h),
              B.deg1.add_comm c2.h (B.deg1.neg c2.h),
              B.deg1.add_left_neg, B.deg1.add_comm _ B.deg1.zero, B.deg1.zero_add])

/-- Difference cocycle mapping a normal lift `x` relative to basepoint `β` into `FibCocycle j`. -/
def diffCocycle {A B : Chain2} {j : ChainMap2 A B} {ν : B.deg0.carrier}
    (β x : LiftCocycle j ν) : FibCocycle j where
  alpha := A.deg0.add x.xi (A.deg0.neg β.xi)
  h := B.deg1.add x.h (B.deg1.neg β.h)
  cond := by
    have hmap_neg : ∀ (G H : AbGroup) (f : AbHom G H) (a : G.carrier),
        f.toFun (G.neg a) = H.neg (f.toFun a) := by
      intro G H f a
      have h0 : f.toFun G.zero = H.zero := by
        have h1 : H.add (H.neg (f.toFun G.zero)) (f.toFun G.zero) =
            H.add (H.neg (f.toFun G.zero)) (H.add (f.toFun G.zero) (f.toFun G.zero)) := by
          have h2 : f.toFun G.zero = H.add (f.toFun G.zero) (f.toFun G.zero) := by
            rw [← f.map_add, G.zero_add]
          exact congrArg (H.add (H.neg (f.toFun G.zero))) h2
        rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
        exact h1.symm
      have hsum : H.add (f.toFun (G.neg a)) (f.toFun a) = H.zero := by
        rw [← f.map_add, G.add_left_neg, h0]
      have h1 := congrArg (fun z => H.add z (H.neg (f.toFun a))) hsum
      rw [H.add_assoc, H.add_comm (f.toFun a), H.add_left_neg,
          H.add_comm _ H.zero, H.zero_add, H.zero_add] at h1
      exact h1
    have hneg_add : ∀ (G : AbGroup) (a b : G.carrier),
        G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro G a b
      have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
            G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
            G.zero_add, G.add_left_neg]
      have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
      rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
          G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
      exact h2.symm
    have hneg_neg : ∀ (G : AbGroup) (a : G.carrier), G.neg (G.neg a) = a := by
      intro G a
      have h1 := congrArg (fun z => G.add z a) (G.add_left_neg (G.neg a))
      rw [G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add, G.zero_add] at h1
      exact h1
    rw [B.d.map_add, hmap_neg B.deg1 B.deg0 B.d, j.f0.map_add, hmap_neg A.deg0 B.deg0 j.f0,
        x.cond, β.cond, hneg_add B.deg0, hneg_neg B.deg0,
        B.deg0.add_assoc, ← B.deg0.add_assoc (B.deg0.neg ν),
        B.deg0.add_comm (B.deg0.neg ν) (B.deg0.neg (j.f0.toFun β.xi)),
        B.deg0.add_assoc (B.deg0.neg (j.f0.toFun β.xi)) (B.deg0.neg ν) ν,
        B.deg0.add_left_neg, B.deg0.add_comm _ B.deg0.zero, B.deg0.zero_add]

/-- The Browder–Novikov map `Φ_{M, β} : N_C(M, ν) → [M, G/C]` induced by a manifold's
normal-bundle basepoint `β`. -/
def normalPhi {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (β : LiftCocycle j ν) (η : HoLift j ν) : HoFib j :=
  Quot.liftOn η
    (fun x => Quot.mk (FibRel j) (diffCocycle β x))
    (fun x1 x2 h => by
      apply Quot.sound
      rcases h with ⟨u, hu1, hu2⟩
      have hneg_add : ∀ (G : AbGroup) (a b : G.carrier),
          G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
        intro G a b
        have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
              G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
              G.zero_add, G.add_left_neg]
        have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
        rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
            G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
        exact h2.symm
      have hneg_neg : ∀ (G : AbGroup) (a : G.carrier), G.neg (G.neg a) = a := by
        intro G a
        have h1 := congrArg (fun z => G.add z a) (G.add_left_neg (G.neg a))
        rw [G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add, G.zero_add] at h1
        exact h1
      refine ⟨u, ?_, ?_⟩
      · change A.d.toFun u = A.deg0.add (A.deg0.add x1.xi (A.deg0.neg β.xi))
            (A.deg0.neg (A.deg0.add x2.xi (A.deg0.neg β.xi)))
        rw [hneg_add A.deg0, hneg_neg A.deg0, A.deg0.add_assoc,
            ← A.deg0.add_assoc (A.deg0.neg β.xi),
            A.deg0.add_comm (A.deg0.neg β.xi) (A.deg0.neg x2.xi),
            A.deg0.add_assoc (A.deg0.neg x2.xi) (A.deg0.neg β.xi) β.xi,
            A.deg0.add_left_neg, A.deg0.add_comm _ A.deg0.zero, A.deg0.zero_add, hu1]
      · change B.deg1.add (B.deg1.add x1.h (B.deg1.neg β.h))
            (B.deg1.neg (B.deg1.add x2.h (B.deg1.neg β.h))) = j.f1.toFun u
        rw [hneg_add B.deg1, hneg_neg B.deg1, B.deg1.add_assoc,
            ← B.deg1.add_assoc (B.deg1.neg β.h),
            B.deg1.add_comm (B.deg1.neg β.h) (B.deg1.neg x2.h),
            B.deg1.add_assoc (B.deg1.neg x2.h) (B.deg1.neg β.h) β.h,
            B.deg1.add_left_neg, B.deg1.add_comm _ B.deg1.zero, B.deg1.zero_add, hu2])

/-- Inverse cocycle translating a homotopy-fiber cocycle `c` by basepoint `β`. -/
def shiftCocycle {A B : Chain2} {j : ChainMap2 A B} {ν : B.deg0.carrier}
    (β : LiftCocycle j ν) (c : FibCocycle j) : LiftCocycle j ν where
  xi := A.deg0.add c.alpha β.xi
  h := B.deg1.add c.h β.h
  cond := by
    rw [B.d.map_add, j.f0.map_add, c.cond, β.cond, B.deg0.add_assoc]

/-- The inverse Browder–Novikov map `Ψ_{M, β} : [M, G/C] → N_C(M, ν)`. -/
def normalPsi {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (β : LiftCocycle j ν) (y : HoFib j) : HoLift j ν :=
  Quot.liftOn y
    (fun c => Quot.mk (LiftRel j ν) (shiftCocycle β c))
    (fun c1 c2 h => by
      apply Quot.sound
      rcases h with ⟨u, hu1, hu2⟩
      have hneg_add : ∀ (G : AbGroup) (a b : G.carrier),
          G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
        intro G a b
        have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
              G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
              G.zero_add, G.add_left_neg]
        have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
        rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
            G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
        exact h2.symm
      refine ⟨u, ?_, ?_⟩
      · change A.d.toFun u = A.deg0.add (A.deg0.add c1.alpha β.xi)
            (A.deg0.neg (A.deg0.add c2.alpha β.xi))
        rw [hneg_add A.deg0, A.deg0.add_assoc,
            ← A.deg0.add_assoc β.xi (A.deg0.neg c2.alpha),
            A.deg0.add_comm β.xi (A.deg0.neg c2.alpha),
            A.deg0.add_assoc (A.deg0.neg c2.alpha) β.xi (A.deg0.neg β.xi),
            A.deg0.add_comm β.xi (A.deg0.neg β.xi),
            A.deg0.add_left_neg, A.deg0.add_comm _ A.deg0.zero, A.deg0.zero_add, hu1]
      · change B.deg1.add (B.deg1.add c1.h β.h)
            (B.deg1.neg (B.deg1.add c2.h β.h)) = j.f1.toFun u
        rw [hneg_add B.deg1, B.deg1.add_assoc,
            ← B.deg1.add_assoc β.h (B.deg1.neg c2.h),
            B.deg1.add_comm β.h (B.deg1.neg c2.h),
            B.deg1.add_assoc (B.deg1.neg c2.h) β.h (B.deg1.neg β.h),
            B.deg1.add_comm β.h (B.deg1.neg β.h),
            B.deg1.add_left_neg, B.deg1.add_comm _ B.deg1.zero, B.deg1.zero_add, hu2])

/-- A pullback morphism induced by a continuous map `f : E → M` between the classifying
complexes on `M` and `E`. -/
structure PullbackMap {AM BM AE BE : Chain2}
    (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE) where
  fA : ChainMap2 AM AE
  fB : ChainMap2 BM BE
  comm0 : ∀ x, jE.f0.toFun (fA.f0.toFun x) = fB.f0.toFun (jM.f0.toFun x)
  comm1 : ∀ u, jE.f1.toFun (fA.f1.toFun u) = fB.f1.toFun (jM.f1.toFun u)

/-- Pullback of a homotopy-fiber cocycle along `f : E → M`. -/
def pullbackFibCocycle {AM BM AE BE : Chain2}
    {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) (c : FibCocycle jM) : FibCocycle jE where
  alpha := f.fA.f0.toFun c.alpha
  h := f.fB.f1.toFun c.h
  cond := by
    rw [← f.fB.comm, c.cond, ← f.comm0]

/-- The composition pullback map `f* : [M, G/C] → [E, G/C]`. -/
def pullbackFib {AM BM AE BE : Chain2}
    {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) (y : HoFib jM) : HoFib jE :=
  Quot.liftOn y
    (fun c => Quot.mk (FibRel jE) (pullbackFibCocycle f c))
    (fun c1 c2 h => by
      apply Quot.sound
      rcases h with ⟨u, hu1, hu2⟩
      have hmap_neg : ∀ (G H : AbGroup) (g : AbHom G H) (a : G.carrier),
          g.toFun (G.neg a) = H.neg (g.toFun a) := by
        intro G H g a
        have h0 : g.toFun G.zero = H.zero := by
          have h1 : H.add (H.neg (g.toFun G.zero)) (g.toFun G.zero) =
              H.add (H.neg (g.toFun G.zero)) (H.add (g.toFun G.zero) (g.toFun G.zero)) := by
            have h2 : g.toFun G.zero = H.add (g.toFun G.zero) (g.toFun G.zero) := by
              rw [← g.map_add, G.zero_add]
            exact congrArg (H.add (H.neg (g.toFun G.zero))) h2
          rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
          exact h1.symm
        have hsum : H.add (g.toFun (G.neg a)) (g.toFun a) = H.zero := by
          rw [← g.map_add, G.add_left_neg, h0]
        have h1 := congrArg (fun z => H.add z (H.neg (g.toFun a))) hsum
        rw [H.add_assoc, H.add_comm (g.toFun a), H.add_left_neg,
            H.add_comm _ H.zero, H.zero_add, H.zero_add] at h1
        exact h1
      refine ⟨f.fA.f1.toFun u, ?_, ?_⟩
      · change AE.d.toFun (f.fA.f1.toFun u) =
            AE.deg0.add (f.fA.f0.toFun c1.alpha) (AE.deg0.neg (f.fA.f0.toFun c2.alpha))
        rw [← f.fA.comm, hu1, f.fA.f0.map_add, hmap_neg AM.deg0 AE.deg0 f.fA.f0]
      · change BE.deg1.add (f.fB.f1.toFun c1.h) (BE.deg1.neg (f.fB.f1.toFun c2.h)) =
            jE.f1.toFun (f.fA.f1.toFun u)
        rw [f.comm1, ← hu2, f.fB.f1.map_add, hmap_neg BM.deg1 BE.deg1 f.fB.f1])

/-- Pullback of a normal-invariant cocycle along `f` using a vertical `C`-bundle reduction `v`
of `ν_E - f* ν_M`. -/
def pullbackLiftCocycle {AM BM AE BE : Chain2}
    {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (x : LiftCocycle jM νM) : LiftCocycle jE νE where
  xi := AE.deg0.add (f.fA.f0.toFun x.xi) v.xi
  h := BE.deg1.add (f.fB.f1.toFun x.h) v.h
  cond := by
    have hmap_neg : ∀ (G H : AbGroup) (g : AbHom G H) (a : G.carrier),
        g.toFun (G.neg a) = H.neg (g.toFun a) := by
      intro G H g a
      have h0 : g.toFun G.zero = H.zero := by
        have h1 : H.add (H.neg (g.toFun G.zero)) (g.toFun G.zero) =
            H.add (H.neg (g.toFun G.zero)) (H.add (g.toFun G.zero) (g.toFun G.zero)) := by
          have h2 : g.toFun G.zero = H.add (g.toFun G.zero) (g.toFun G.zero) := by
            rw [← g.map_add, G.zero_add]
          exact congrArg (H.add (H.neg (g.toFun G.zero))) h2
        rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
        exact h1.symm
      have hsum : H.add (g.toFun (G.neg a)) (g.toFun a) = H.zero := by
        rw [← g.map_add, G.add_left_neg, h0]
      have h1 := congrArg (fun z => H.add z (H.neg (g.toFun a))) hsum
      rw [H.add_assoc, H.add_comm (g.toFun a), H.add_left_neg,
          H.add_comm _ H.zero, H.zero_add, H.zero_add] at h1
      exact h1
    have hneg_add : ∀ (G : AbGroup) (a b : G.carrier),
        G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro G a b
      have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
            G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
            G.zero_add, G.add_left_neg]
      have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
      rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
          G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
      exact h2.symm
    have hneg_neg : ∀ (G : AbGroup) (a : G.carrier), G.neg (G.neg a) = a := by
      intro G a
      have h1 := congrArg (fun z => G.add z a) (G.add_left_neg (G.neg a))
      rw [G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add, G.zero_add] at h1
      exact h1
    rw [BE.d.map_add, ← f.fB.comm, x.cond, f.fB.f0.map_add, hmap_neg BM.deg0 BE.deg0 f.fB.f0,
        ← f.comm0, v.cond, hneg_add BE.deg0, hneg_neg BE.deg0, jE.f0.map_add]
    rw [BE.deg0.add_assoc (jE.f0.toFun (f.fA.f0.toFun x.xi)),
        ← BE.deg0.add_assoc (BE.deg0.neg (f.fB.f0.toFun νM)),
        BE.deg0.add_comm (BE.deg0.neg (f.fB.f0.toFun νM)) (jE.f0.toFun v.xi),
        BE.deg0.add_assoc (jE.f0.toFun v.xi),
        ← BE.deg0.add_assoc (BE.deg0.neg (f.fB.f0.toFun νM)) (BE.deg0.neg νE),
        BE.deg0.add_comm (BE.deg0.neg (f.fB.f0.toFun νM)) (BE.deg0.neg νE),
        BE.deg0.add_assoc (BE.deg0.neg νE) (BE.deg0.neg (f.fB.f0.toFun νM)) (f.fB.f0.toFun νM),
        BE.deg0.add_left_neg, BE.deg0.add_comm _ BE.deg0.zero, BE.deg0.zero_add,
        ← BE.deg0.add_assoc]

/-- The geometric pullback map `f*_N : N_C(M, ν_M) → N_C(E, ν_E)` induced by `f` and
a vertical `C`-bundle reduction `v`. -/
def pullbackLift {AM BM AE BE : Chain2}
    {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (η : HoLift jM νM) : HoLift jE νE :=
  Quot.liftOn η
    (fun x => Quot.mk (LiftRel jE νE) (pullbackLiftCocycle f νM νE v x))
    (fun x1 x2 h => by
      apply Quot.sound
      rcases h with ⟨u, hu1, hu2⟩
      have hmap_neg : ∀ (G H : AbGroup) (g : AbHom G H) (a : G.carrier),
          g.toFun (G.neg a) = H.neg (g.toFun a) := by
        intro G H g a
        have h0 : g.toFun G.zero = H.zero := by
          have h1 : H.add (H.neg (g.toFun G.zero)) (g.toFun G.zero) =
              H.add (H.neg (g.toFun G.zero)) (H.add (g.toFun G.zero) (g.toFun G.zero)) := by
            have h2 : g.toFun G.zero = H.add (g.toFun G.zero) (g.toFun G.zero) := by
              rw [← g.map_add, G.zero_add]
            exact congrArg (H.add (H.neg (g.toFun G.zero))) h2
          rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
          exact h1.symm
        have hsum : H.add (g.toFun (G.neg a)) (g.toFun a) = H.zero := by
          rw [← g.map_add, G.add_left_neg, h0]
        have h1 := congrArg (fun z => H.add z (H.neg (g.toFun a))) hsum
        rw [H.add_assoc, H.add_comm (g.toFun a), H.add_left_neg,
            H.add_comm _ H.zero, H.zero_add, H.zero_add] at h1
        exact h1
      have hneg_add : ∀ (G : AbGroup) (a b : G.carrier),
          G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
        intro G a b
        have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
              G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
              G.zero_add, G.add_left_neg]
        have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
        rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
            G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
        exact h2.symm
      refine ⟨f.fA.f1.toFun u, ?_, ?_⟩
      · change AE.d.toFun (f.fA.f1.toFun u) =
            AE.deg0.add (AE.deg0.add (f.fA.f0.toFun x1.xi) v.xi)
              (AE.deg0.neg (AE.deg0.add (f.fA.f0.toFun x2.xi) v.xi))
        rw [hneg_add AE.deg0, AE.deg0.add_assoc,
            ← AE.deg0.add_assoc v.xi (AE.deg0.neg (f.fA.f0.toFun x2.xi)),
            AE.deg0.add_comm v.xi (AE.deg0.neg (f.fA.f0.toFun x2.xi)),
            AE.deg0.add_assoc (AE.deg0.neg (f.fA.f0.toFun x2.xi)) v.xi (AE.deg0.neg v.xi),
            AE.deg0.add_comm v.xi (AE.deg0.neg v.xi),
            AE.deg0.add_left_neg, AE.deg0.add_comm _ AE.deg0.zero, AE.deg0.zero_add,
            ← f.fA.comm, hu1, f.fA.f0.map_add, hmap_neg AM.deg0 AE.deg0 f.fA.f0]
      · change BE.deg1.add (BE.deg1.add (f.fB.f1.toFun x1.h) v.h)
            (BE.deg1.neg (BE.deg1.add (f.fB.f1.toFun x2.h) v.h)) =
            jE.f1.toFun (f.fA.f1.toFun u)
        rw [hneg_add BE.deg1, BE.deg1.add_assoc,
            ← BE.deg1.add_assoc v.h (BE.deg1.neg (f.fB.f1.toFun x2.h)),
            BE.deg1.add_comm v.h (BE.deg1.neg (f.fB.f1.toFun x2.h)),
            BE.deg1.add_assoc (BE.deg1.neg (f.fB.f1.toFun x2.h)) v.h (BE.deg1.neg v.h),
            BE.deg1.add_comm v.h (BE.deg1.neg v.h),
            BE.deg1.add_left_neg, BE.deg1.add_comm _ BE.deg1.zero, BE.deg1.zero_add,
            f.comm1, ← hu2, f.fB.f1.map_add, hmap_neg BM.deg1 BE.deg1 f.fB.f1])

/-- The normal-bundle compatibility defect `Δ ∈ [E, G/C]` measuring the discrepancy
between the pulled-back basepoint `f*_N(β_M)` and the chosen basepoint `β_E`. -/
def defect {AM BM AE BE : Chain2}
    {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE) : HoFib jE :=
  normalPhi jE νE βE (pullbackLift f νM νE v (Quot.mk (LiftRel jM νM) βM))

theorem main :
    -- 1. Browder–Novikov bijection N_C(M, ν) ≃ [M, G/C]
    (∀ {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier) (β : LiftCocycle j ν),
      (∀ η : HoLift j ν, normalPsi j ν β (normalPhi j ν β η) = η) ∧
      (∀ y : HoFib j, normalPhi j ν β (normalPsi j ν β y) = y)) ∧
    -- 2. Exact affine defect law and necessary-and-sufficient criterion for commutativity
    (∀ {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE),
      (∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE)) ∧
      ((∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          pullbackFib f (normalPhi jM νM βM η)) ↔
        defect f νM νE v βM βE = fibZero jE)) ∧
    -- 3. Sphere bundle / canonical normal-splitting commutativity
    (∀ {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (η : HoLift jM νM),
      normalPhi jE νE (pullbackLiftCocycle f νM νE v βM) (pullbackLift f νM νE v η) =
        pullbackFib f (normalPhi jM νM βM η)) ∧
    -- 4. Non-degeneracy: nontrivial commuting bundle, non-commuting twisted fibration,
    --    and obstructed spherical fibration with empty N_C(E)
    ((∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE)
        (η1 η2 : HoLift jM νM),
        η1 ≠ η2 ∧
        pullbackLift f νM νE v η1 ≠ pullbackLift f νM νE v η2 ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) =
            pullbackFib f (normalPhi jM νM βM η))) ∧
     (∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE),
        defect f νM νE v βM βE ≠ fibZero jE ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) ≠
            pullbackFib f (normalPhi jM νM βM η))) ∧
     (∃ (AE BE : Chain2) (jE : ChainMap2 AE BE) (νE : BE.deg0.carrier)
        (y1 y2 : HoFib jE),
        y1 ≠ y2 ∧ (HoLift jE νE → False))) := by
  sorry

end OMA.S_mo_505948
