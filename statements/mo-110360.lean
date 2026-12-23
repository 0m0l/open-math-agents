import Mathlib.Logic.Basic

/-!
# The Homotopy Colimit (and Dual Homotopy Limit) of a Tower of Triangles (MO 110360)

Formalization of `mo-110360` (*The homotopy colimit of a tower of triangles*):
In the chain-complex enhancement `Ch(Ab)` of the triangulated category `K(Ab)`
(which has all countable coproducts and products, modeling a stable/triangulated
category with a model structure), we define cochain complexes of abelian groups,
mapping cones `cone f`, homotopy fibers `fib f`, standard distinguished triangles,
Milnor homotopy colimits `hocolim` of direct towers (`Cone(1 - shift)` on the
countable coproduct), and Milnor homotopy limits `holim` of inverse towers
(`Fib(1 - shift)` on the countable product).

The main theorem establishes:
1. Double Mapping Cone (Fubini) isomorphisms: for every strictly commutative
   square of chain maps `g ∘ α = β ∘ f`, both `cone (coneMap α β) ≅ cone (coneMap f g)`
   and `cone (fibMap α β) ≅ fib (coneMap f g)` hold as strict chain isomorphisms.
2. Homotopy colimit of a tower of triangles: for every direct tower of standard
   triangles induced by a morphism of direct towers `U : X → Y`, the homotopy
   colimit triangle `hocolim X → hocolim Y → hocolim (cone U) → (hocolim X)[1]`
   is canonically isomorphic to the standard distinguished triangle of `hocolimMap U`,
   hence is distinguished; moreover `hocolim (constDirectTower X)` is chain homotopy
   equivalent to `X`.
3. Dual (homotopy limit of an inverse tower of triangles) & `lim¹ ≠ 0` benchmark:
   for every inverse tower of standard triangles induced by `U : X → Y`, the
   homotopy limit triangle `holim X → holim Y → holim (cone U) → (holim X)[1]`
   is canonically isomorphic to the standard distinguished triangle of `holimMap U`,
   hence is distinguished; `holim (constInverseTower X)` is chain homotopy equivalent
   to `X`; and on the `×2` inverse tower `ℤ ← ℤ ← ⋯` in degree `0`, `holim` has
   `H⁰ = 0` and `H¹ ≠ 0` (witnessing non-vanishing `lim¹`).
-/

namespace OMA.S_mo_110360

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Direct product (biproduct) of two abelian groups. -/
def prodAb2 (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun p q r => Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero := fun p => Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg := fun p => Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm := fun p q => Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

/-- Countable coproduct (finitely supported sequences) of abelian groups. -/
def coprodAb (F : Nat → AbGroup) : AbGroup where
  Carrier := { f : ∀ n : Nat, (F n).Carrier // ∃ N : Nat, ∀ n : Nat, N ≤ n → f n = (F n).zero }
  zero := ⟨fun n => (F n).zero, ⟨0, fun _ _ => rfl⟩⟩
  add := fun x y =>
    ⟨fun n => (F n).add (x.1 n) (y.1 n),
     let ⟨N1, h1⟩ := x.2
     let ⟨N2, h2⟩ := y.2
     ⟨max N1 N2, fun n hn => by
       dsimp only
       rw [h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn),
           h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn),
           (F n).zero_add]⟩⟩
  neg := fun x =>
    ⟨fun n => (F n).neg (x.1 n),
     let ⟨N, hN⟩ := x.2
     ⟨N, fun n hn => by
       dsimp only
       rw [hN n hn]
       have h0 : (F n).add ((F n).neg (F n).zero) (F n).zero = (F n).zero := (F n).add_left_neg (F n).zero
       rw [(F n).add_zero] at h0
       exact h0⟩⟩
  add_assoc := fun x y z => Subtype.ext (funext fun n => (F n).add_assoc (x.1 n) (y.1 n) (z.1 n))
  zero_add := fun x => Subtype.ext (funext fun n => (F n).zero_add (x.1 n))
  add_zero := fun x => Subtype.ext (funext fun n => (F n).add_zero (x.1 n))
  add_left_neg := fun x => Subtype.ext (funext fun n => (F n).add_left_neg (x.1 n))
  add_comm := fun x y => Subtype.ext (funext fun n => (F n).add_comm (x.1 n) (y.1 n))

/-- Countable product of abelian groups. -/
def prodAb (F : Nat → AbGroup) : AbGroup where
  Carrier := ∀ n : Nat, (F n).Carrier
  zero := fun n => (F n).zero
  add := fun x y n => (F n).add (x n) (y n)
  neg := fun x n => (F n).neg (x n)
  add_assoc := fun x y z => funext fun n => (F n).add_assoc (x n) (y n) (z n)
  zero_add := fun x => funext fun n => (F n).zero_add (x n)
  add_zero := fun x => funext fun n => (F n).add_zero (x n)
  add_left_neg := fun x => funext fun n => (F n).add_left_neg (x n)
  add_comm := fun x y => funext fun n => (F n).add_comm (x n) (y n)

/-- A `ℤ`-graded cochain complex of abelian groups. -/
structure ChainComplex where
  obj : Int → AbGroup
  d : ∀ k : Int, AbHom (obj k) (obj (k + 1))
  d_comp_d : ∀ (k : Int) (x : (obj k).Carrier),
    (d (k + 1)).toFun ((d k).toFun x) = (obj (k + 1 + 1)).zero

/-- Transport an element across an equality of degrees in a cochain complex. -/
def castDeg (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂) (x : (X.obj k₁).Carrier) :
    (X.obj k₂).Carrier :=
  h ▸ x

/-- A chain map between cochain complexes. -/
structure ChainMap (X Y : ChainComplex) where
  f : ∀ k : Int, AbHom (X.obj k) (Y.obj k)
  comm : ∀ (k : Int) (x : (X.obj k).Carrier),
    (Y.d k).toFun ((f k).toFun x) = (f (k + 1)).toFun ((X.d k).toFun x)

/-- Identity chain map. -/
def ChainMap.id (X : ChainComplex) : ChainMap X X where
  f := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def ChainMap.comp {X Y Z : ChainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun k => ⟨fun x => (g.f k).toFun ((f.f k).toFun x),
    fun x y => by rw [(f.f k).map_add, (g.f k).map_add]⟩
  comm := fun k x => by rw [g.comm k ((f.f k).toFun x), f.comm k x]

/-- Strict isomorphism of chain complexes. -/
structure ChainIso (X Y : ChainComplex) where
  toMap : ChainMap X Y
  invMap : ChainMap Y X
  left_inv : ∀ (k : Int) (x : (X.obj k).Carrier), (invMap.f k).toFun ((toMap.f k).toFun x) = x
  right_inv : ∀ (k : Int) (y : (Y.obj k).Carrier), (toMap.f k).toFun ((invMap.f k).toFun y) = y

/-- Chain homotopy `f ~ g` between parallel chain maps `X → Y`. -/
structure ChainHomotopy {X Y : ChainComplex} (f g : ChainMap X Y) where
  h : ∀ k : Int, AbHom (X.obj k) (Y.obj (k - 1))
  homotopy_eq : ∀ (k : Int) (x : (X.obj k).Carrier),
    (Y.obj k).add ((f.f k).toFun x) ((Y.obj k).neg ((g.f k).toFun x)) =
      (Y.obj k).add
        (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun ((h k).toFun x)))
        (castDeg Y (Int.add_sub_cancel k 1) ((h (k + 1)).toFun ((X.d k).toFun x)))

/-- Chain homotopy equivalence between cochain complexes. -/
structure ChainHomotopyEquiv (X Y : ChainComplex) where
  toMap : ChainMap X Y
  invMap : ChainMap Y X
  left_homotopy : ChainHomotopy (ChainMap.comp invMap toMap) (ChainMap.id X)
  right_homotopy : ChainHomotopy (ChainMap.comp toMap invMap) (ChainMap.id Y)

/-- Suspension / shift `X[1]` of a cochain complex: `(X[1])^k = X^{k+1}`, `d_{X[1]} = -d_X`. -/
def shift (X : ChainComplex) : ChainComplex where
  obj := fun k => X.obj (k + 1)
  d := fun k =>
    ⟨fun x => (X.obj (k + 1 + 1)).neg ((X.d (k + 1)).toFun x),
     fun x y => by
       rw [(X.d (k + 1)).map_add]
       let A := X.obj (k + 1 + 1)
       let a := (X.d (k + 1)).toFun x
       let b := (X.d (k + 1)).toFun y
       have hcancel : ∀ u v : A.Carrier, A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
         intro u v
         rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
             A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
             A.add_comm u (A.neg u), A.add_left_neg]
       have h1 := hcancel a b
       have h2 := congrArg (A.add (A.neg (A.add a b))) h1
       rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
       exact h2.symm⟩
  d_comp_d := fun k x => by
    let A := X.obj (k + 1 + 1)
    let B := X.obj (k + 1 + 1 + 1)
    have hmap_neg : ∀ u : A.Carrier, (X.d (k + 1 + 1)).toFun (A.neg u) = B.neg ((X.d (k + 1 + 1)).toFun u) := by
      intro u
      have h0 : B.add ((X.d (k + 1 + 1)).toFun (A.neg u)) ((X.d (k + 1 + 1)).toFun u) = B.zero := by
        rw [← (X.d (k + 1 + 1)).map_add, A.add_left_neg]
        have hz : B.add ((X.d (k + 1 + 1)).toFun A.zero) ((X.d (k + 1 + 1)).toFun A.zero) =
            (X.d (k + 1 + 1)).toFun A.zero := by
          rw [← (X.d (k + 1 + 1)).map_add, A.zero_add]
        have h3 := congrArg (B.add (B.neg ((X.d (k + 1 + 1)).toFun A.zero))) hz
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h3
        exact h3
      have h4 := congrArg (fun z => B.add z (B.neg ((X.d (k + 1 + 1)).toFun u))) h0
      rw [B.add_assoc, B.add_comm ((X.d (k + 1 + 1)).toFun u), B.add_left_neg, B.add_zero, B.zero_add] at h4
      exact h4
    dsimp only
    rw [hmap_neg, X.d_comp_d (k + 1) x]
    have h0 : B.add (B.neg B.zero) B.zero = B.zero := B.add_left_neg B.zero
    rw [B.add_zero] at h0
    rw [h0, h0]

/-- Mapping cone `Cone(f)` of a chain map `f : X → Y`. -/
def cone {X Y : ChainComplex} (f : ChainMap X Y) : ChainComplex where
  obj := fun k => prodAb2 (X.obj (k + 1)) (Y.obj k)
  d := fun k =>
    ⟨fun p => ((X.obj (k + 1 + 1)).neg ((X.d (k + 1)).toFun p.1),
               (Y.obj (k + 1)).add ((f.f (k + 1)).toFun p.1) ((Y.d k).toFun p.2)),
     fun p q => by
       apply Prod.ext
       · exact ((shift X).d k).map_add p.1 q.1
       · dsimp only [prodAb2]
         rw [(f.f (k + 1)).map_add, (Y.d k).map_add]
         let A := Y.obj (k + 1)
         rw [A.add_assoc, ← A.add_assoc ((f.f (k + 1)).toFun q.1),
             A.add_comm ((f.f (k + 1)).toFun q.1) ((Y.d k).toFun p.2),
             A.add_assoc ((Y.d k).toFun p.2), ← A.add_assoc]⟩
  d_comp_d := fun k p => by
    apply Prod.ext
    · exact (shift X).d_comp_d k p.1
    · dsimp only [prodAb2]
      let A := X.obj (k + 1 + 1)
      let B := Y.obj (k + 1 + 1)
      have hfneg : ∀ u : A.Carrier, (f.f (k + 1 + 1)).toFun (A.neg u) = B.neg ((f.f (k + 1 + 1)).toFun u) := by
        intro u
        have hz : (f.f (k + 1 + 1)).toFun A.zero = B.zero := by
          have h := congrArg (B.add (B.neg ((f.f (k + 1 + 1)).toFun A.zero)))
            (((f.f (k + 1 + 1)).map_add A.zero A.zero).symm.trans (congrArg (f.f (k + 1 + 1)).toFun (A.zero_add A.zero)))
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
          exact h
        have h0 : B.add ((f.f (k + 1 + 1)).toFun (A.neg u)) ((f.f (k + 1 + 1)).toFun u) = B.zero := by
          rw [← (f.f (k + 1 + 1)).map_add, A.add_left_neg, hz]
        have h1 := congrArg (fun z => B.add z (B.neg ((f.f (k + 1 + 1)).toFun u))) h0
        rw [B.add_assoc, B.add_comm ((f.f (k + 1 + 1)).toFun u), B.add_left_neg, B.add_zero, B.zero_add] at h1
        exact h1
      rw [hfneg, (Y.d (k + 1)).map_add, f.comm (k + 1) p.1, Y.d_comp_d k p.2, B.add_zero, B.add_left_neg]

/-- Canonical inclusion `Y → Cone(f)`. -/
def coneIncl {X Y : ChainComplex} (f : ChainMap X Y) : ChainMap Y (cone f) where
  f := fun k =>
    ⟨fun y => ((X.obj (k + 1)).zero, y),
     fun y₁ y₂ => Prod.ext ((X.obj (k + 1)).zero_add _).symm rfl⟩
  comm := fun k y => by
    apply Prod.ext
    · dsimp only [cone]
      have h0 : ((shift X).d k).toFun (X.obj (k + 1)).zero = (X.obj (k + 1 + 1)).zero := by
        let B := X.obj (k + 1 + 1)
        have hz := congrArg (B.add (B.neg (((shift X).d k).toFun (X.obj (k + 1)).zero)))
          ((((shift X).d k).map_add (X.obj (k + 1)).zero (X.obj (k + 1)).zero).symm.trans
            (congrArg ((shift X).d k).toFun ((X.obj (k + 1)).zero_add _)))
        dsimp only [shift] at hz
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
        exact hz
      exact h0
    · dsimp only [cone]
      have hf0 : (f.f (k + 1)).toFun (X.obj (k + 1)).zero = (Y.obj (k + 1)).zero := by
        let B := Y.obj (k + 1)
        have hz := congrArg (B.add (B.neg ((f.f (k + 1)).toFun (X.obj (k + 1)).zero)))
          (((f.f (k + 1)).map_add (X.obj (k + 1)).zero (X.obj (k + 1)).zero).symm.trans
            (congrArg (f.f (k + 1)).toFun ((X.obj (k + 1)).zero_add _)))
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
        exact hz
      rw [hf0, (Y.obj (k + 1)).zero_add]

/-- Canonical projection `Cone(f) → X[1]`. -/
def coneProj {X Y : ChainComplex} (f : ChainMap X Y) : ChainMap (cone f) (shift X) where
  f := fun _ => ⟨fun p => p.1, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

/-- Induced chain map `Cone(f) → Cone(g)` from a strictly commutative square `g ∘ α = β ∘ f`. -/
def coneMap {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainMap (cone f) (cone g) where
  f := fun k =>
    ⟨fun p => ((α.f (k + 1)).toFun p.1, (β.f k).toFun p.2),
     fun p q => Prod.ext ((α.f (k + 1)).map_add p.1 q.1) ((β.f k).map_add p.2 q.2)⟩
  comm := fun k p => by
    apply Prod.ext
    · dsimp only [cone]
      let U := A.obj (k + 1 + 1)
      let V := C.obj (k + 1 + 1)
      have hαneg : ∀ u : U.Carrier, (α.f (k + 1 + 1)).toFun (U.neg u) = V.neg ((α.f (k + 1 + 1)).toFun u) := by
        intro u
        have hz : (α.f (k + 1 + 1)).toFun U.zero = V.zero := by
          have h := congrArg (V.add (V.neg ((α.f (k + 1 + 1)).toFun U.zero)))
            (((α.f (k + 1 + 1)).map_add U.zero U.zero).symm.trans (congrArg (α.f (k + 1 + 1)).toFun (U.zero_add U.zero)))
          rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
          exact h
        have h0 : V.add ((α.f (k + 1 + 1)).toFun (U.neg u)) ((α.f (k + 1 + 1)).toFun u) = V.zero := by
          rw [← (α.f (k + 1 + 1)).map_add, U.add_left_neg, hz]
        have h1 := congrArg (fun z => V.add z (V.neg ((α.f (k + 1 + 1)).toFun u))) h0
        rw [V.add_assoc, V.add_comm ((α.f (k + 1 + 1)).toFun u), V.add_left_neg, V.add_zero, V.zero_add] at h1
        exact h1
      rw [hαneg, α.comm (k + 1) p.1]
    · dsimp only [cone]
      rw [(β.f (k + 1)).map_add, hsq (k + 1) p.1, β.comm k p.2]

/-- Homotopy fiber `Fib(f)` of a chain map `f : X → Y`:
`(Fib f)^k = X^k × Y^{k-1}`, `d(x, y) = (d_X x, -f(x) - d_Y y)`. -/
def fib {X Y : ChainComplex} (f : ChainMap X Y) : ChainComplex where
  obj := fun k => prodAb2 (X.obj k) (Y.obj (k - 1))
  d := fun k =>
    ⟨fun p =>
      ((X.d k).toFun p.1,
       castDeg Y (Int.add_sub_cancel k 1).symm
         ((Y.obj k).neg ((Y.obj k).add ((f.f k).toFun p.1)
           (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2))))),
     fun p q => by
       apply Prod.ext
       · exact (X.d k).map_add p.1 q.1
       · dsimp only [prodAb2]
         have hcast_add : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (u v : (Y.obj k₁).Carrier),
             castDeg Y h ((Y.obj k₁).add u v) = (Y.obj k₂).add (castDeg Y h u) (castDeg Y h v) := by
           intro k₁ k₂ h u v; cases h; rfl
         rw [(f.f k).map_add, (Y.d (k - 1)).map_add, hcast_add (Int.sub_add_cancel k 1)]
         let A := Y.obj k
         have hrearr : A.add (A.add ((f.f k).toFun p.1) ((f.f k).toFun q.1))
             (A.add (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2))
                    (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun q.2))) =
             A.add (A.add ((f.f k).toFun p.1) (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2)))
                   (A.add ((f.f k).toFun q.1) (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun q.2))) := by
           rw [A.add_assoc, ← A.add_assoc ((f.f k).toFun q.1),
               A.add_comm ((f.f k).toFun q.1) (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2)),
               A.add_assoc (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2)), ← A.add_assoc]
         rw [hrearr]
         have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
           intro u v
           have hc : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
             rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
                 A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
                 A.add_comm u (A.neg u), A.add_left_neg]
           have h2 := congrArg (A.add (A.neg (A.add u v))) hc
           rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
           exact h2.symm
         rw [hneg_add, hcast_add (Int.add_sub_cancel k 1).symm]⟩
  d_comp_d := fun k p => by
    apply Prod.ext
    · exact X.d_comp_d k p.1
    · dsimp only [prodAb2]
      have hcast_d : ∀ (u : (Y.obj k).Carrier),
          castDeg Y (Int.sub_add_cancel (k + 1) 1)
            ((Y.d (k + 1 - 1)).toFun (castDeg Y (Int.add_sub_cancel k 1).symm u)) =
          (Y.d k).toFun u := by
        intro u
        have h : ∀ {m : Int} (hm : k = m) (h2 : m + 1 = k + 1) (v : (Y.obj k).Carrier),
            castDeg Y h2 ((Y.d m).toFun (castDeg Y hm v)) = (Y.d k).toFun v := by
          intro m hm h2 v; cases hm; rfl
        exact h (Int.add_sub_cancel k 1).symm (Int.sub_add_cancel (k + 1) 1) u
      rw [hcast_d]
      let A := Y.obj k
      let B := Y.obj (k + 1)
      have hd_neg : ∀ u : A.Carrier, (Y.d k).toFun (A.neg u) = B.neg ((Y.d k).toFun u) := by
        intro u
        have hz : (Y.d k).toFun A.zero = B.zero := by
          have h := congrArg (B.add (B.neg ((Y.d k).toFun A.zero)))
            (((Y.d k).map_add A.zero A.zero).symm.trans (congrArg (Y.d k).toFun (A.zero_add A.zero)))
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
          exact h
        have h0 : B.add ((Y.d k).toFun (A.neg u)) ((Y.d k).toFun u) = B.zero := by
          rw [← (Y.d k).map_add, A.add_left_neg, hz]
        have h1 := congrArg (fun z => B.add z (B.neg ((Y.d k).toFun u))) h0
        rw [B.add_assoc, B.add_comm ((Y.d k).toFun u), B.add_left_neg, B.add_zero, B.zero_add] at h1
        exact h1
      have hd_cast_d : (Y.d k).toFun (castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2)) = B.zero := by
        have h : ∀ {m : Int} (hm : m + 1 = k) (v : (Y.obj m).Carrier),
            (Y.d k).toFun (castDeg Y hm ((Y.d m).toFun v)) = (Y.obj (k + 1)).zero := by
          intro m hm v; cases hm; exact Y.d_comp_d m v
        exact h (Int.sub_add_cancel k 1) p.2
      rw [hd_neg, (Y.d k).map_add, hd_cast_d, B.add_zero, ← f.comm k p.1,
          B.add_comm ((Y.d k).toFun ((f.f k).toFun p.1)), B.add_left_neg]
      have hneg0 : B.neg B.zero = B.zero := by
        have h0 := B.add_left_neg B.zero; rw [B.add_zero] at h0; exact h0
      rw [hneg0]
      have hcast0 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂), castDeg Y h (Y.obj k₁).zero = (Y.obj k₂).zero := by
        intro k₁ k₂ h; cases h; rfl
      exact hcast0 (Int.add_sub_cancel (k + 1) 1).symm

/-- Induced chain map `Fib(f) → Fib(g)` from a strictly commutative square `g ∘ α = β ∘ f`. -/
def fibMap {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainMap (fib f) (fib g) where
  f := fun k =>
    ⟨fun p => ((α.f k).toFun p.1, (β.f (k - 1)).toFun p.2),
     fun p q => Prod.ext ((α.f k).map_add p.1 q.1) ((β.f (k - 1)).map_add p.2 q.2)⟩
  comm := fun k p => by
    apply Prod.ext
    · exact α.comm k p.1
    · dsimp only [fib]
      have hcast_map : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (u : (B.obj k₁).Carrier),
          (β.f k₂).toFun (castDeg B h u) = castDeg D h ((β.f k₁).toFun u) := by
        intro k₁ k₂ h u; cases h; rfl
      rw [hcast_map (Int.add_sub_cancel k 1).symm]
      apply congrArg (castDeg D (Int.add_sub_cancel k 1).symm)
      let U := B.obj k
      let V := D.obj k
      have hβneg : ∀ u : U.Carrier, (β.f k).toFun (U.neg u) = V.neg ((β.f k).toFun u) := by
        intro u
        have hz : (β.f k).toFun U.zero = V.zero := by
          have h := congrArg (V.add (V.neg ((β.f k).toFun U.zero)))
            (((β.f k).map_add U.zero U.zero).symm.trans (congrArg (β.f k).toFun (U.zero_add U.zero)))
          rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
          exact h
        have h0 : V.add ((β.f k).toFun (U.neg u)) ((β.f k).toFun u) = V.zero := by
          rw [← (β.f k).map_add, U.add_left_neg, hz]
        have h1 := congrArg (fun z => V.add z (V.neg ((β.f k).toFun u))) h0
        rw [V.add_assoc, V.add_comm ((β.f k).toFun u), V.add_left_neg, V.add_zero, V.zero_add] at h1
        exact h1
      rw [hβneg, (β.f k).map_add, hsq k p.1, hcast_map (Int.sub_add_cancel k 1), β.comm (k - 1) p.2]

/-- A triangle `X → Y → Z → X[1]` in `Ch(Ab)`. -/
structure Triangle where
  X : ChainComplex
  Y : ChainComplex
  Z : ChainComplex
  u : ChainMap X Y
  v : ChainMap Y Z
  w : ChainMap Z (shift X)

/-- The standard distinguished triangle `X → Y → Cone(f) → X[1]` of a chain map `f : X → Y`. -/
def standardTriangle {X Y : ChainComplex} (f : ChainMap X Y) : Triangle where
  X := X
  Y := Y
  Z := cone f
  u := f
  v := coneIncl f
  w := coneProj f

/-- A strict isomorphism of triangles in `Ch(Ab)`. -/
structure TriangleIso (T₁ T₂ : Triangle) where
  eX : ChainIso T₁.X T₂.X
  eY : ChainIso T₁.Y T₂.Y
  eZ : ChainIso T₁.Z T₂.Z
  comm_u : ∀ (k : Int) (x : (T₁.X.obj k).Carrier),
    (T₂.u.f k).toFun ((eX.toMap.f k).toFun x) = (eY.toMap.f k).toFun ((T₁.u.f k).toFun x)
  comm_v : ∀ (k : Int) (y : (T₁.Y.obj k).Carrier),
    (T₂.v.f k).toFun ((eY.toMap.f k).toFun y) = (eZ.toMap.f k).toFun ((T₁.v.f k).toFun y)
  comm_w : ∀ (k : Int) (z : (T₁.Z.obj k).Carrier),
    (T₂.w.f k).toFun ((eZ.toMap.f k).toFun z) = (eX.toMap.f (k + 1)).toFun ((T₁.w.f k).toFun z)

/-- A triangle is distinguished iff it is isomorphic to a standard mapping-cone triangle. -/
def IsDistinguished (T : Triangle) : Prop :=
  ∃ (A B : ChainComplex) (f : ChainMap A B), Nonempty (TriangleIso T (standardTriangle f))

/-- A direct tower (sequential system) of cochain complexes `X₀ → X₁ → X₂ → ⋯`. -/
structure DirectTower where
  obj : Nat → ChainComplex
  trans : ∀ n : Nat, ChainMap (obj n) (obj (n + 1))

/-- A morphism of direct towers `X → Y`. -/
structure DirectTowerMap (X Y : DirectTower) where
  u : ∀ n : Nat, ChainMap (X.obj n) (Y.obj n)
  comm : ∀ (n : Nat) (k : Int) (x : ((X.obj n).obj k).Carrier),
    ((Y.trans n).f k).toFun (((u n).f k).toFun x) =
      ((u (n + 1)).f k).toFun (((X.trans n).f k).toFun x)

/-- Countable coproduct of a family of cochain complexes. -/
def coprodComplex (F : Nat → ChainComplex) : ChainComplex where
  obj := fun k => coprodAb (fun n => (F n).obj k)
  d := fun k =>
    ⟨fun x =>
      ⟨fun n => ((F n).d k).toFun (x.1 n),
       let ⟨N, hN⟩ := x.2
       ⟨N, fun n hn => by
         dsimp only
         rw [hN n hn]
         let B := (F n).obj (k + 1)
         have hz := congrArg (B.add (B.neg (((F n).d k).toFun ((F n).obj k).zero)))
           ((((F n).d k).map_add ((F n).obj k).zero ((F n).obj k).zero).symm.trans
             (congrArg ((F n).d k).toFun (((F n).obj k).zero_add _)))
         rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
         exact hz⟩⟩,
     fun x y => Subtype.ext (funext fun n => ((F n).d k).map_add (x.1 n) (y.1 n))⟩
  d_comp_d := fun k x => Subtype.ext (funext fun n => (F n).d_comp_d k (x.1 n))

/-- The Milnor shift-difference map `1 - shift : ⨁ Xₙ → ⨁ Xₙ` for a direct tower `X`. -/
def hocolimShiftMap (X : DirectTower) : ChainMap (coprodComplex X.obj) (coprodComplex X.obj) where
  f := fun k =>
    ⟨fun x =>
      ⟨fun n => match n with
        | 0 => x.1 0
        | m + 1 => ((X.obj (m + 1)).obj k).add (x.1 (m + 1))
            (((X.obj (m + 1)).obj k).neg (((X.trans m).f k).toFun (x.1 m))),
       let ⟨N, hN⟩ := x.2
       ⟨N + 1, fun n hn => by
         cases n with
         | zero => exact False.elim (Nat.not_succ_le_zero N hn)
         | succ m =>
           have hm : N ≤ m := Nat.le_of_succ_le_succ hn
           dsimp only
           rw [hN (m + 1) (Nat.le_succ_of_le hm), hN m hm]
           let B := (X.obj (m + 1)).obj k
           have hf0 : ((X.trans m).f k).toFun ((X.obj m).obj k).zero = B.zero := by
             have hz := congrArg (B.add (B.neg (((X.trans m).f k).toFun ((X.obj m).obj k).zero)))
               ((((X.trans m).f k).map_add ((X.obj m).obj k).zero ((X.obj m).obj k).zero).symm.trans
                 (congrArg ((X.trans m).f k).toFun (((X.obj m).obj k).zero_add _)))
             rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
             exact hz
           rw [hf0]
           have hneg0 : B.neg B.zero = B.zero := by
             have h0 := B.add_left_neg B.zero; rw [B.add_zero] at h0; exact h0
           rw [hneg0, B.zero_add]⟩⟩,
     fun x y => Subtype.ext (funext fun n => by
       cases n with
       | zero => rfl
       | succ m =>
         dsimp only [coprodComplex, coprodAb]
         rw [((X.trans m).f k).map_add]
         let A := (X.obj (m + 1)).obj k
         have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
           intro u v
           have hc : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
             rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
                 A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
                 A.add_comm u (A.neg u), A.add_left_neg]
           have h2 := congrArg (A.add (A.neg (A.add u v))) hc
           rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
           exact h2.symm
         rw [hneg_add, A.add_assoc, ← A.add_assoc (y.1 (m + 1)),
             A.add_comm (y.1 (m + 1)) (A.neg (((X.trans m).f k).toFun (x.1 m))),
             A.add_assoc (A.neg (((X.trans m).f k).toFun (x.1 m))), ← A.add_assoc])⟩
  comm := fun k x => Subtype.ext (funext fun n => by
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [coprodComplex, coprodAb]
      rw [((X.obj (m + 1)).d k).map_add]
      let U := (X.obj (m + 1)).obj k
      let V := (X.obj (m + 1)).obj (k + 1)
      have hd_neg : ∀ u : U.Carrier, ((X.obj (m + 1)).d k).toFun (U.neg u) = V.neg (((X.obj (m + 1)).d k).toFun u) := by
        intro u
        have hz : ((X.obj (m + 1)).d k).toFun U.zero = V.zero := by
          have h := congrArg (V.add (V.neg (((X.obj (m + 1)).d k).toFun U.zero)))
            ((((X.obj (m + 1)).d k).map_add U.zero U.zero).symm.trans
              (congrArg ((X.obj (m + 1)).d k).toFun (U.zero_add U.zero)))
          rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
          exact h
        have h0 : V.add (((X.obj (m + 1)).d k).toFun (U.neg u)) (((X.obj (m + 1)).d k).toFun u) = V.zero := by
          rw [← ((X.obj (m + 1)).d k).map_add, U.add_left_neg, hz]
        have h1 := congrArg (fun z => V.add z (V.neg (((X.obj (m + 1)).d k).toFun u))) h0
        rw [V.add_assoc, V.add_comm (((X.obj (m + 1)).d k).toFun u), V.add_left_neg, V.add_zero, V.zero_add] at h1
        exact h1
      rw [hd_neg, (X.trans m).comm k (x.1 m)])

/-- The Milnor homotopy colimit `hocolim X := Cone(1 - shift : ⨁ Xₙ → ⨁ Xₙ)`. -/
def hocolim (X : DirectTower) : ChainComplex :=
  cone (hocolimShiftMap X)

/-- Coproduct of a family of chain maps `uₙ : Xₙ → Yₙ`. -/
def coprodChainMap {F G : Nat → ChainComplex} (u : ∀ n : Nat, ChainMap (F n) (G n)) :
    ChainMap (coprodComplex F) (coprodComplex G) where
  f := fun k =>
    ⟨fun x =>
      ⟨fun n => ((u n).f k).toFun (x.1 n),
       let ⟨N, hN⟩ := x.2
       ⟨N, fun n hn => by
         dsimp only
         rw [hN n hn]
         let B := (G n).obj k
         have hz := congrArg (B.add (B.neg (((u n).f k).toFun ((F n).obj k).zero)))
           ((((u n).f k).map_add ((F n).obj k).zero ((F n).obj k).zero).symm.trans
             (congrArg ((u n).f k).toFun (((F n).obj k).zero_add _)))
         rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
         exact hz⟩⟩,
     fun x y => Subtype.ext (funext fun n => ((u n).f k).map_add (x.1 n) (y.1 n))⟩
  comm := fun k x => Subtype.ext (funext fun n => (u n).comm k (x.1 n))

/-- Induced chain map `hocolim X → hocolim Y` from a morphism of direct towers. -/
def hocolimMap {X Y : DirectTower} (U : DirectTowerMap X Y) :
    ChainMap (hocolim X) (hocolim Y) :=
  coneMap (hocolimShiftMap X) (hocolimShiftMap Y)
    (coprodChainMap U.u) (coprodChainMap U.u)
    (fun k x => Subtype.ext (funext fun n => by
      cases n with
      | zero => rfl
      | succ m =>
        dsimp only [hocolimShiftMap, coprodChainMap, coprodComplex, coprodAb]
        rw [((U.u (m + 1)).f k).map_add]
        let A := (X.obj (m + 1)).obj k
        let B := (Y.obj (m + 1)).obj k
        have huneg : ∀ a : A.Carrier, ((U.u (m + 1)).f k).toFun (A.neg a) = B.neg (((U.u (m + 1)).f k).toFun a) := by
          intro a
          have hz : ((U.u (m + 1)).f k).toFun A.zero = B.zero := by
            have h := congrArg (B.add (B.neg (((U.u (m + 1)).f k).toFun A.zero)))
              ((((U.u (m + 1)).f k).map_add A.zero A.zero).symm.trans
                (congrArg ((U.u (m + 1)).f k).toFun (A.zero_add A.zero)))
            rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
            exact h
          have h0 : B.add (((U.u (m + 1)).f k).toFun (A.neg a)) (((U.u (m + 1)).f k).toFun a) = B.zero := by
            rw [← ((U.u (m + 1)).f k).map_add, A.add_left_neg, hz]
          have h1 := congrArg (fun z => B.add z (B.neg (((U.u (m + 1)).f k).toFun a))) h0
          rw [B.add_assoc, B.add_comm (((U.u (m + 1)).f k).toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
          exact h1
        rw [huneg, U.comm m k (x.1 m)]))

/-- The direct tower of mapping cones `Cone(uₙ)` induced by a morphism of direct towers `U : X → Y`. -/
def coneDirectTower {X Y : DirectTower} (U : DirectTowerMap X Y) : DirectTower where
  obj := fun n => cone (U.u n)
  trans := fun n => coneMap (U.u n) (U.u (n + 1)) (X.trans n) (Y.trans n)
    (fun k x => (U.comm n k x).symm)

/-- The direct tower of shifted complexes `Xₙ[1]`. -/
def shiftDirectTower (X : DirectTower) : DirectTower where
  obj := fun n => shift (X.obj n)
  trans := fun n =>
    { f := fun k => (X.trans n).f (k + 1)
      comm := fun k x => by
        dsimp only [shift]
        let A := (X.obj n).obj (k + 1 + 1)
        let B := (X.obj (n + 1)).obj (k + 1 + 1)
        have hfneg : ∀ a : A.Carrier, ((X.trans n).f (k + 1 + 1)).toFun (A.neg a) =
            B.neg (((X.trans n).f (k + 1 + 1)).toFun a) := by
          intro a
          have hz : ((X.trans n).f (k + 1 + 1)).toFun A.zero = B.zero := by
            have h := congrArg (B.add (B.neg (((X.trans n).f (k + 1 + 1)).toFun A.zero)))
              ((((X.trans n).f (k + 1 + 1)).map_add A.zero A.zero).symm.trans
                (congrArg ((X.trans n).f (k + 1 + 1)).toFun (A.zero_add A.zero)))
            rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
            exact h
          have h0 : B.add (((X.trans n).f (k + 1 + 1)).toFun (A.neg a)) (((X.trans n).f (k + 1 + 1)).toFun a) = B.zero := by
            rw [← ((X.trans n).f (k + 1 + 1)).map_add, A.add_left_neg, hz]
          have h1 := congrArg (fun z => B.add z (B.neg (((X.trans n).f (k + 1 + 1)).toFun a))) h0
          rw [B.add_assoc, B.add_comm (((X.trans n).f (k + 1 + 1)).toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
          exact h1
        rw [hfneg, (X.trans n).comm (k + 1) x] }

/-- Canonical chain map `hocolim (X[1]) → (hocolim X)[1]` sending `(a, b) ↦ (-a, b)`. -/
def hocolimShiftToShiftHocolim (X : DirectTower) :
    ChainMap (hocolim (shiftDirectTower X)) (shift (hocolim X)) where
  f := fun k =>
    ⟨fun p => (((coprodComplex X.obj).obj (k + 1 + 1)).neg p.1, p.2),
     fun ⟨p1, p2⟩ ⟨q1, q2⟩ => by
       apply Prod.ext
       · apply Subtype.ext; funext n
         let A := (X.obj n).obj (k + 1 + 1)
         let a : A.Carrier := p1.1 n
         let b : A.Carrier := q1.1 n
         change A.neg (A.add a b) = A.add (A.neg a) (A.neg b)
         have hc : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
           rw [A.add_assoc, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
               A.add_assoc (A.neg a) b, A.add_comm b (A.neg b),
               A.add_left_neg, A.add_zero, A.add_comm a (A.neg a), A.add_left_neg]
         have h2 := congrArg (A.add (A.neg (A.add a b))) hc
         rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
         exact h2.symm
       · rfl⟩
  comm := fun k ⟨p1, p2⟩ => by
    apply Prod.ext
    · apply Subtype.ext; funext n
      let A := (X.obj n).obj (k + 1 + 1)
      let B := (X.obj n).obj (k + 1 + 1 + 1)
      let a : A.Carrier := p1.1 n
      change B.neg (B.neg (((X.obj n).d (k + 1 + 1)).toFun (A.neg a))) =
        B.neg (B.neg (B.neg (((X.obj n).d (k + 1 + 1)).toFun a)))
      have hd_neg : ((X.obj n).d (k + 1 + 1)).toFun (A.neg a) =
          B.neg (((X.obj n).d (k + 1 + 1)).toFun a) := by
        have hz : ((X.obj n).d (k + 1 + 1)).toFun A.zero = B.zero := by
          have h := congrArg (B.add (B.neg (((X.obj n).d (k + 1 + 1)).toFun A.zero)))
            ((((X.obj n).d (k + 1 + 1)).map_add A.zero A.zero).symm.trans
              (congrArg ((X.obj n).d (k + 1 + 1)).toFun (A.zero_add A.zero)))
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
          exact h
        have h0 : B.add (((X.obj n).d (k + 1 + 1)).toFun (A.neg a))
            (((X.obj n).d (k + 1 + 1)).toFun a) = B.zero := by
          rw [← ((X.obj n).d (k + 1 + 1)).map_add, A.add_left_neg, hz]
        have h1 := congrArg (fun z => B.add z (B.neg (((X.obj n).d (k + 1 + 1)).toFun a))) h0
        rw [B.add_assoc, B.add_comm (((X.obj n).d (k + 1 + 1)).toFun a),
            B.add_left_neg, B.add_zero, B.zero_add] at h1
        exact h1
      rw [hd_neg]
    · apply Subtype.ext; funext n
      let A := (X.obj n).obj (k + 1 + 1)
      have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
        intro u v
        have hc : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
              A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
              A.add_comm u (A.neg u), A.add_left_neg]
        have h2 := congrArg (A.add (A.neg (A.add u v))) hc
        rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
        exact h2.symm
      have hneg_neg : ∀ u : A.Carrier, A.neg (A.neg u) = u := by
        intro u
        have h1 := congrArg (A.add (A.neg (A.neg u))) (A.add_left_neg u)
        rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
        exact h1.symm
      cases n with
      | zero =>
        let a : A.Carrier := p1.1 0
        let b : ((X.obj 0).obj (k + 1)).Carrier := p2.1 0
        change A.neg (A.add (A.neg a) (((X.obj 0).d (k + 1)).toFun b)) =
          A.add a (A.neg (((X.obj 0).d (k + 1)).toFun b))
        rw [hneg_add, hneg_neg]
      | succ m =>
        let M := (X.obj m).obj (k + 1 + 1)
        let a1 : A.Carrier := p1.1 (m + 1)
        let a0 : M.Carrier := p1.1 m
        let b1 : ((X.obj (m + 1)).obj (k + 1)).Carrier := p2.1 (m + 1)
        change A.neg (A.add (A.add (A.neg a1) (A.neg (((X.trans m).f (k + 1 + 1)).toFun (M.neg a0))))
            (((X.obj (m + 1)).d (k + 1)).toFun b1)) =
          A.add (A.add a1 (A.neg (((X.trans m).f (k + 1 + 1)).toFun a0)))
            (A.neg (((X.obj (m + 1)).d (k + 1)).toFun b1))
        have hfneg : ((X.trans m).f (k + 1 + 1)).toFun (M.neg a0) =
            A.neg (((X.trans m).f (k + 1 + 1)).toFun a0) := by
          have hz : ((X.trans m).f (k + 1 + 1)).toFun M.zero = A.zero := by
            have h := congrArg (A.add (A.neg (((X.trans m).f (k + 1 + 1)).toFun M.zero)))
              ((((X.trans m).f (k + 1 + 1)).map_add M.zero M.zero).symm.trans
                (congrArg ((X.trans m).f (k + 1 + 1)).toFun (M.zero_add M.zero)))
            rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h
            exact h
          have h0 : A.add (((X.trans m).f (k + 1 + 1)).toFun (M.neg a0))
              (((X.trans m).f (k + 1 + 1)).toFun a0) = A.zero := by
            rw [← ((X.trans m).f (k + 1 + 1)).map_add, M.add_left_neg, hz]
          have h1 := congrArg (fun z => A.add z (A.neg (((X.trans m).f (k + 1 + 1)).toFun a0))) h0
          rw [A.add_assoc, A.add_comm (((X.trans m).f (k + 1 + 1)).toFun a0),
              A.add_left_neg, A.add_zero, A.zero_add] at h1
          exact h1
        rw [hfneg, hneg_add, hneg_add, hneg_neg, hneg_neg]

/-- The homotopy colimit triangle `hocolim X → hocolim Y → hocolim (Cone U) → (hocolim X)[1]`
formed by taking `hocolim` termwise of a direct tower of standard triangles. -/
def hocolimTowerTriangle {X Y : DirectTower} (U : DirectTowerMap X Y) : Triangle where
  X := hocolim X
  Y := hocolim Y
  Z := hocolim (coneDirectTower U)
  u := hocolimMap U
  v := hocolimMap ⟨fun n => coneIncl (U.u n), fun n k _ => by
    apply Prod.ext
    · dsimp only [coneDirectTower, coneMap, coneIncl]
      let A := (X.obj n).obj (k + 1)
      let B := (X.obj (n + 1)).obj (k + 1)
      have hz := congrArg (B.add (B.neg (((X.trans n).f (k + 1)).toFun A.zero)))
        ((((X.trans n).f (k + 1)).map_add A.zero A.zero).symm.trans
          (congrArg ((X.trans n).f (k + 1)).toFun (A.zero_add A.zero)))
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
      exact hz
    · rfl⟩
  w := ChainMap.comp (hocolimShiftToShiftHocolim X)
    (hocolimMap (X := coneDirectTower U) (Y := shiftDirectTower X)
      ⟨fun n => coneProj (U.u n), fun _ _ _ => rfl⟩)

/-- An inverse tower of cochain complexes `⋯ → X₂ → X₁ → X₀`. -/
structure InverseTower where
  obj : Nat → ChainComplex
  trans : ∀ n : Nat, ChainMap (obj (n + 1)) (obj n)

/-- A morphism of inverse towers `X → Y`. -/
structure InverseTowerMap (X Y : InverseTower) where
  u : ∀ n : Nat, ChainMap (X.obj n) (Y.obj n)
  comm : ∀ (n : Nat) (k : Int) (x : ((X.obj (n + 1)).obj k).Carrier),
    ((Y.trans n).f k).toFun (((u (n + 1)).f k).toFun x) =
      ((u n).f k).toFun (((X.trans n).f k).toFun x)

/-- Countable product of a family of cochain complexes. -/
def prodComplex (F : Nat → ChainComplex) : ChainComplex where
  obj := fun k => prodAb (fun n => (F n).obj k)
  d := fun k =>
    ⟨fun x n => ((F n).d k).toFun (x n),
     fun x y => funext fun n => ((F n).d k).map_add (x n) (y n)⟩
  d_comp_d := fun k x => funext fun n => (F n).d_comp_d k (x n)

/-- The Milnor shift-difference map `1 - shift : ∏ Xₙ → ∏ Xₙ` for an inverse tower `X`. -/
def holimShiftMap (X : InverseTower) : ChainMap (prodComplex X.obj) (prodComplex X.obj) where
  f := fun k =>
    ⟨fun x n => ((X.obj n).obj k).add (x n)
        (((X.obj n).obj k).neg (((X.trans n).f k).toFun (x (n + 1)))),
     fun x y => funext fun n => by
       dsimp only [prodComplex, prodAb]
       rw [((X.trans n).f k).map_add]
       let A := (X.obj n).obj k
       have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
         intro u v
         have hc : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
           rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
               A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
               A.add_comm u (A.neg u), A.add_left_neg]
         have h2 := congrArg (A.add (A.neg (A.add u v))) hc
         rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
         exact h2.symm
       rw [hneg_add, A.add_assoc, ← A.add_assoc (y n),
           A.add_comm (y n) (A.neg (((X.trans n).f k).toFun (x (n + 1)))),
           A.add_assoc (A.neg (((X.trans n).f k).toFun (x (n + 1)))), ← A.add_assoc]⟩
  comm := fun k x => funext fun n => by
    dsimp only [prodComplex, prodAb]
    rw [((X.obj n).d k).map_add]
    let U := (X.obj n).obj k
    let V := (X.obj n).obj (k + 1)
    have hd_neg : ∀ u : U.Carrier, ((X.obj n).d k).toFun (U.neg u) = V.neg (((X.obj n).d k).toFun u) := by
      intro u
      have hz : ((X.obj n).d k).toFun U.zero = V.zero := by
        have h := congrArg (V.add (V.neg (((X.obj n).d k).toFun U.zero)))
          ((((X.obj n).d k).map_add U.zero U.zero).symm.trans
            (congrArg ((X.obj n).d k).toFun (U.zero_add U.zero)))
        rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
        exact h
      have h0 : V.add (((X.obj n).d k).toFun (U.neg u)) (((X.obj n).d k).toFun u) = V.zero := by
        rw [← ((X.obj n).d k).map_add, U.add_left_neg, hz]
      have h1 := congrArg (fun z => V.add z (V.neg (((X.obj n).d k).toFun u))) h0
      rw [V.add_assoc, V.add_comm (((X.obj n).d k).toFun u), V.add_left_neg, V.add_zero, V.zero_add] at h1
      exact h1
    rw [hd_neg, (X.trans n).comm k (x (n + 1))]

/-- The Milnor homotopy limit `holim X := Fib(1 - shift : ∏ Xₙ → ∏ Xₙ)`. -/
def holim (X : InverseTower) : ChainComplex :=
  fib (holimShiftMap X)

/-- Product of a family of chain maps `uₙ : Xₙ → Yₙ`. -/
def prodChainMap {F G : Nat → ChainComplex} (u : ∀ n : Nat, ChainMap (F n) (G n)) :
    ChainMap (prodComplex F) (prodComplex G) where
  f := fun k =>
    ⟨fun x n => ((u n).f k).toFun (x n),
     fun x y => funext fun n => ((u n).f k).map_add (x n) (y n)⟩
  comm := fun k x => funext fun n => (u n).comm k (x n)

/-- Induced chain map `holim X → holim Y` from a morphism of inverse towers. -/
def holimMap {X Y : InverseTower} (U : InverseTowerMap X Y) :
    ChainMap (holim X) (holim Y) :=
  fibMap (holimShiftMap X) (holimShiftMap Y)
    (prodChainMap U.u) (prodChainMap U.u)
    (fun k x => funext fun n => by
      dsimp only [holimShiftMap, prodChainMap, prodComplex, prodAb]
      rw [((U.u n).f k).map_add]
      let A := (X.obj n).obj k
      let B := (Y.obj n).obj k
      have huneg : ∀ a : A.Carrier, ((U.u n).f k).toFun (A.neg a) = B.neg (((U.u n).f k).toFun a) := by
        intro a
        have hz : ((U.u n).f k).toFun A.zero = B.zero := by
          have h := congrArg (B.add (B.neg (((U.u n).f k).toFun A.zero)))
            ((((U.u n).f k).map_add A.zero A.zero).symm.trans
              (congrArg ((U.u n).f k).toFun (A.zero_add A.zero)))
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
          exact h
        have h0 : B.add (((U.u n).f k).toFun (A.neg a)) (((U.u n).f k).toFun a) = B.zero := by
          rw [← ((U.u n).f k).map_add, A.add_left_neg, hz]
        have h1 := congrArg (fun z => B.add z (B.neg (((U.u n).f k).toFun a))) h0
        rw [B.add_assoc, B.add_comm (((U.u n).f k).toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
        exact h1
      rw [huneg, U.comm n k (x (n + 1))])

/-- The inverse tower of mapping cones `Cone(uₙ)` induced by a morphism of inverse towers `U : X → Y`. -/
def coneInverseTower {X Y : InverseTower} (U : InverseTowerMap X Y) : InverseTower where
  obj := fun n => cone (U.u n)
  trans := fun n => coneMap (U.u (n + 1)) (U.u n) (X.trans n) (Y.trans n)
    (fun k x => (U.comm n k x).symm)

/-- The inverse tower of shifted complexes `Xₙ[1]`. -/
def shiftInverseTower (X : InverseTower) : InverseTower where
  obj := fun n => shift (X.obj n)
  trans := fun n =>
    { f := fun k => (X.trans n).f (k + 1)
      comm := fun k x => by
        dsimp only [shift]
        let A := (X.obj (n + 1)).obj (k + 1 + 1)
        let B := (X.obj n).obj (k + 1 + 1)
        have hfneg : ∀ a : A.Carrier, ((X.trans n).f (k + 1 + 1)).toFun (A.neg a) =
            B.neg (((X.trans n).f (k + 1 + 1)).toFun a) := by
          intro a
          have hz : ((X.trans n).f (k + 1 + 1)).toFun A.zero = B.zero := by
            have h := congrArg (B.add (B.neg (((X.trans n).f (k + 1 + 1)).toFun A.zero)))
              ((((X.trans n).f (k + 1 + 1)).map_add A.zero A.zero).symm.trans
                (congrArg ((X.trans n).f (k + 1 + 1)).toFun (A.zero_add A.zero)))
            rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
            exact h
          have h0 : B.add (((X.trans n).f (k + 1 + 1)).toFun (A.neg a)) (((X.trans n).f (k + 1 + 1)).toFun a) = B.zero := by
            rw [← ((X.trans n).f (k + 1 + 1)).map_add, A.add_left_neg, hz]
          have h1 := congrArg (fun z => B.add z (B.neg (((X.trans n).f (k + 1 + 1)).toFun a))) h0
          rw [B.add_assoc, B.add_comm (((X.trans n).f (k + 1 + 1)).toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
          exact h1
        rw [hfneg, (X.trans n).comm (k + 1) x] }

/-- Canonical chain map `holim (X[1]) → (holim X)[1]` sending `(a, b) ↦ (a, -b)`. -/
def holimShiftToShiftHolim (X : InverseTower) :
    ChainMap (holim (shiftInverseTower X)) (shift (holim X)) where
  f := fun k =>
    ⟨fun p => (p.1, fun n => castDeg (X.obj n) (by omega)
        (((X.obj n).obj (k - 1 + 1)).neg (p.2 n))),
     fun ⟨_, p2⟩ ⟨_, q2⟩ => by
       apply Prod.ext
       · rfl
       · funext n
         let A := (X.obj n).obj (k - 1 + 1)
         let a : A.Carrier := p2 n
         let b : A.Carrier := q2 n
         change castDeg (X.obj n) (by omega) (A.neg (A.add a b)) =
           ((X.obj n).obj (k + 1 - 1)).add
             (castDeg (X.obj n) (by omega) (A.neg a))
             (castDeg (X.obj n) (by omega) (A.neg b))
         have hcast_add : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (u v : ((X.obj n).obj k₁).Carrier),
             castDeg (X.obj n) h (((X.obj n).obj k₁).add u v) =
             ((X.obj n).obj k₂).add (castDeg (X.obj n) h u) (castDeg (X.obj n) h v) := by
           intro k₁ k₂ h u v; cases h; rfl
         have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
           intro u v
           have hc : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
             rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
                 A.add_assoc (A.neg u) v, A.add_comm v (A.neg v), A.add_left_neg, A.add_zero,
                 A.add_comm u (A.neg u), A.add_left_neg]
           have h2 := congrArg (A.add (A.neg (A.add u v))) hc
           rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h2
           exact h2.symm
         rw [hneg_add, hcast_add]⟩
  comm := fun k ⟨p1, p2⟩ => by
    apply Prod.ext
    · rfl
    · funext n
      have hcast_prod : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
          (F : Nat → ChainComplex) (x : ((prodComplex F).obj k₁).Carrier),
          (castDeg (prodComplex F) h x) n = castDeg (F n) h (x n) := by
        intro k₁ k₂ h F x; cases h; rfl
      have hcast_shift : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
          (u : ((X.obj n).obj (k₁ + 1)).Carrier),
          castDeg (shift (X.obj n)) h u = castDeg (X.obj n) (congrArg (· + 1) h) u := by
        intro k₁ k₂ h u; cases h; rfl
      have hcast_neg : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (u : ((X.obj n).obj k₁).Carrier),
          castDeg (X.obj n) h (((X.obj n).obj k₁).neg u) = ((X.obj n).obj k₂).neg (castDeg (X.obj n) h u) := by
        intro k₁ k₂ h u; cases h; rfl
      have hcast_trans : ∀ {k₁ k₂ k₃ : Int} (h1 : k₁ = k₂) (h2 : k₂ = k₃) (u : ((X.obj n).obj k₁).Carrier),
          castDeg (X.obj n) h2 (castDeg (X.obj n) h1 u) = castDeg (X.obj n) (h1.trans h2) u := by
        intro k₁ k₂ k₃ h1 h2 u; cases h1; cases h2; rfl
      have hneg_neg : ∀ {m : Int} (u : ((X.obj n).obj m).Carrier),
          ((X.obj n).obj m).neg (((X.obj n).obj m).neg u) = u := by
        intro m u
        let A := (X.obj n).obj m
        have h1 := congrArg (A.add (A.neg (A.neg u))) (A.add_left_neg u)
        rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
        exact h1.symm
      let p1' : ((prodComplex X.obj).obj (k + 1)).Carrier := p1
      let a1 : ((X.obj n).obj (k + 1)).Carrier := p1 n
      let a2 : ((X.obj (n + 1)).obj (k + 1)).Carrier := p1 (n + 1)
      let b : ((X.obj n).obj (k - 1 + 1)).Carrier := p2 n
      have hLHS :
          (((shift (holim X)).d k).toFun (p1', fun m => castDeg (X.obj m) (show k - 1 + 1 = k + 1 - 1 by omega)
              (((X.obj m).obj (k - 1 + 1)).neg (p2 m)))).2 n =
          ((X.obj n).obj (k + 1 + 1 - 1)).neg
            (castDeg (X.obj n) (Int.add_sub_cancel (k + 1) 1).symm
              (((X.obj n).obj (k + 1)).neg
                (((X.obj n).obj (k + 1)).add
                  (((X.obj n).obj (k + 1)).add a1 (((X.obj n).obj (k + 1)).neg (((X.trans n).f (k + 1)).toFun a2)))
                  (castDeg (X.obj n) (Int.sub_add_cancel (k + 1) 1)
                    (((X.obj n).d (k + 1 - 1)).toFun (castDeg (X.obj n) (show k - 1 + 1 = k + 1 - 1 by omega) (((X.obj n).obj (k - 1 + 1)).neg b))))))) := by
        dsimp only [holim, shift, fib, prodAb2]
        change ((X.obj n).obj (k + 1 + 1 - 1)).neg (castDeg (prodComplex X.obj) _ _ n) = _
        rw [hcast_prod]
        apply congrArg ((X.obj n).obj (k + 1 + 1 - 1)).neg
        apply congrArg (castDeg (X.obj n) (Int.add_sub_cancel (k + 1) 1).symm)
        change ((X.obj n).obj (k + 1)).neg (((X.obj n).obj (k + 1)).add _ (castDeg (prodComplex X.obj) _ _ n)) = _
        rw [hcast_prod]
        rfl
      have hRHS :
          castDeg (X.obj n) (show k + 1 - 1 + 1 = k + 1 + 1 - 1 by omega)
            (((X.obj n).obj (k + 1 - 1 + 1)).neg ((((holim (shiftInverseTower X)).d k).toFun (p1, p2)).2 n)) =
          castDeg (X.obj n) (show k + 1 - 1 + 1 = k + 1 + 1 - 1 by omega)
            (((X.obj n).obj (k + 1 - 1 + 1)).neg
              (castDeg (shift (X.obj n)) (Int.add_sub_cancel k 1).symm
                (((X.obj n).obj (k + 1)).neg
                  (((X.obj n).obj (k + 1)).add
                    (((X.obj n).obj (k + 1)).add a1 (((X.obj n).obj (k + 1)).neg (((X.trans n).f (k + 1)).toFun a2)))
                    (castDeg (shift (X.obj n)) (Int.sub_add_cancel k 1)
                      (((X.obj n).obj (k - 1 + 1 + 1)).neg (((X.obj n).d (k - 1 + 1)).toFun b))))))) := by
        dsimp only [holim, fib, prodAb2]
        apply congrArg (castDeg (X.obj n) (show k + 1 - 1 + 1 = k + 1 + 1 - 1 by omega))
        apply congrArg ((X.obj n).obj (k + 1 - 1 + 1)).neg
        rw [hcast_prod]
        apply congrArg (castDeg (shift (X.obj n)) (Int.add_sub_cancel k 1).symm)
        change ((X.obj n).obj (k + 1)).neg (((X.obj n).obj (k + 1)).add _ (castDeg (prodComplex (shiftInverseTower X).obj) _ _ n)) = _
        rw [hcast_prod]
        rfl
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      simp only [hcast_shift, hcast_neg, hcast_trans, hneg_neg]
      apply congrArg (castDeg (X.obj n) (by omega))
      apply congrArg (((X.obj n).obj (k + 1)).add
        (((X.obj n).obj (k + 1)).add a1
          (((X.obj n).obj (k + 1)).neg (((X.trans n).f (k + 1)).toFun a2))))
      have hd_cast : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂) (h1 : m₁ + 1 = k + 1) (h2 : m₂ + 1 = k + 1)
          (u : ((X.obj n).obj m₁).Carrier),
          castDeg (X.obj n) h2 (((X.obj n).d m₂).toFun (((X.obj n).obj m₂).neg (castDeg (X.obj n) hm u))) =
          ((X.obj n).obj (k + 1)).neg (castDeg (X.obj n) h1 (((X.obj n).d m₁).toFun u)) := by
        intro m₁ m₂ hm h1 h2 u
        cases hm
        let U := (X.obj n).obj m₁; let V := (X.obj n).obj (m₁ + 1)
        have hd_neg : ((X.obj n).d m₁).toFun (U.neg u) = V.neg (((X.obj n).d m₁).toFun u) := by
          have hz : ((X.obj n).d m₁).toFun U.zero = V.zero := by
            have h := congrArg (V.add (V.neg (((X.obj n).d m₁).toFun U.zero)))
              ((((X.obj n).d m₁).map_add U.zero U.zero).symm.trans
                (congrArg ((X.obj n).d m₁).toFun (U.zero_add U.zero)))
            rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h
            exact h
          have h0 : V.add (((X.obj n).d m₁).toFun (U.neg u)) (((X.obj n).d m₁).toFun u) = V.zero := by
            rw [← ((X.obj n).d m₁).map_add, U.add_left_neg, hz]
          have h1' := congrArg (fun z => V.add z (V.neg (((X.obj n).d m₁).toFun u))) h0
          rw [V.add_assoc, V.add_comm (((X.obj n).d m₁).toFun u), V.add_left_neg, V.add_zero, V.zero_add] at h1'
          exact h1'
        change castDeg (X.obj n) h2 (((X.obj n).d m₁).toFun (U.neg u)) = _
        rw [hd_neg, hcast_neg]
      exact hd_cast (by omega) (by omega) (by omega) b

/-- The homotopy limit triangle `holim X → holim Y → holim (Cone U) → (holim X)[1]`
formed by taking `holim` termwise of an inverse tower of standard triangles. -/
def holimTowerTriangle {X Y : InverseTower} (U : InverseTowerMap X Y) : Triangle where
  X := holim X
  Y := holim Y
  Z := holim (coneInverseTower U)
  u := holimMap U
  v := holimMap ⟨fun n => coneIncl (U.u n), fun n k _ => by
    apply Prod.ext
    · dsimp only [coneInverseTower, coneMap, coneIncl]
      let A := (X.obj (n + 1)).obj (k + 1)
      let B := (X.obj n).obj (k + 1)
      have hz := congrArg (B.add (B.neg (((X.trans n).f (k + 1)).toFun A.zero)))
        ((((X.trans n).f (k + 1)).map_add A.zero A.zero).symm.trans
          (congrArg ((X.trans n).f (k + 1)).toFun (A.zero_add A.zero)))
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz
      exact hz
    · rfl⟩
  w := ChainMap.comp (holimShiftToShiftHolim X)
    (holimMap (X := coneInverseTower U) (Y := shiftInverseTower X)
      ⟨fun n => coneProj (U.u n), fun _ _ _ => rfl⟩)

/-- Constant direct tower `X —id→ X —id→ ⋯`. -/
def constDirectTower (X : ChainComplex) : DirectTower where
  obj := fun _ => X
  trans := fun _ => ChainMap.id X

/-- Constant inverse tower `⋯ —id→ X —id→ X`. -/
def constInverseTower (X : ChainComplex) : InverseTower where
  obj := fun _ => X
  trans := fun _ => ChainMap.id X

/-- The additive group of integers `ℤ`. -/
def intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The trivial abelian group `0`. -/
def zeroAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- The complex `ℤ[0]` concentrated in degree `0`. -/
def intDeg0 : ChainComplex where
  obj := fun k => if k = 0 then intAb else zeroAb
  d := fun k =>
    ⟨fun _ => (if k + 1 = 0 then intAb else zeroAb).zero,
     fun _ _ => ((if k + 1 = 0 then intAb else zeroAb).zero_add _).symm⟩
  d_comp_d := fun _ _ => rfl

/-- The multiplication-by-2 inverse tower `⋯ → ℤ —(×2)→ ℤ —(×2)→ ℤ` in degree `0`. -/
def timesTwoTower : InverseTower where
  obj := fun _ => intDeg0
  trans := fun _ =>
    { f := fun k =>
        ⟨fun x => (intDeg0.obj k).add x x,
         fun x y => by
           let A := intDeg0.obj k
           rw [A.add_assoc, ← A.add_assoc y x y, A.add_comm y x, A.add_assoc x y y, ← A.add_assoc]⟩
      comm := fun k _ => ((intDeg0.obj (k + 1)).zero_add _).symm }

/-- Vanishing of degree-0 cohomology `H⁰(X) = 0`. -/
def HasZeroH0 (X : ChainComplex) : Prop :=
  ∀ z : (X.obj 0).Carrier, (X.d 0).toFun z = (X.obj 1).zero →
    ∃ y : (X.obj (-1)).Carrier, castDeg X (by omega : (-1 : Int) + 1 = 0) ((X.d (-1)).toFun y) = z

/-- Non-vanishing of degree-1 cohomology `H¹(X) ≠ 0`. -/
def HasNonzeroH1 (X : ChainComplex) : Prop :=
  ∃ z : (X.obj 1).Carrier, (X.d 1).toFun z = (X.obj 2).zero ∧
    ∀ y : (X.obj 0).Carrier, (X.d 0).toFun y ≠ z

theorem main :
    -- Part 1: Double Mapping Cone (Fubini) isomorphisms for commutative squares
    ((∀ {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
        (α : ChainMap A C) (β : ChainMap B D)
        (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
          (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)),
        Nonempty (ChainIso (cone (coneMap f g α β hsq))
                           (cone (coneMap α β f g (fun k a => (hsq k a).symm)))) ∧
        Nonempty (ChainIso (cone (fibMap f g α β hsq))
                           (fib (coneMap α β f g (fun k a => (hsq k a).symm)))))) ∧
    -- Part 2: Homotopy colimit of a direct tower of triangles is distinguished + constant tower benchmark
    ((∀ {X Y : DirectTower} (U : DirectTowerMap X Y),
        Nonempty (TriangleIso (hocolimTowerTriangle U) (standardTriangle (hocolimMap U))) ∧
        IsDistinguished (hocolimTowerTriangle U)) ∧
     (∀ X : ChainComplex,
        Nonempty (ChainHomotopyEquiv (hocolim (constDirectTower X)) X))) ∧
    -- Part 3: Dual (homotopy limit of an inverse tower of triangles is distinguished) + constant & lim¹ benchmarks
    ((∀ {X Y : InverseTower} (U : InverseTowerMap X Y),
        Nonempty (TriangleIso (holimTowerTriangle U) (standardTriangle (holimMap U))) ∧
        IsDistinguished (holimTowerTriangle U)) ∧
     (∀ X : ChainComplex,
        Nonempty (ChainHomotopyEquiv (holim (constInverseTower X)) X)) ∧
     HasZeroH0 (holim timesTwoTower) ∧
     HasNonzeroH1 (holim timesTwoTower)) := by
  sorry

end OMA.S_mo_110360
