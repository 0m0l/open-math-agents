import Mathlib.Logic.Basic

/-!
# Künneth Formula and Continuity of the Isomorphism (mo-443742)

We formalize topological cochain complexes, the canonical quotient topology on
cohomology, and the continuity and Hausdorff-transfer properties of the Künneth
cross-product from first principles:

1. **General topological cochain complexes**: Cohomology `H^n(C)` is Hausdorff if and
   only if the coboundary subgroup `B^n(C)` is closed in the cocycle group `Z^n(C)`.
   Every continuous cochain map induces a continuous map on cohomology, and every
   continuous chain homotopy equivalence induces a homeomorphism on cohomology.
2. **Künneth cross-product continuity and Hausdorff transfer**: Any jointly continuous
   graded-Leibniz pairing `A^p x B^q -> T^{p+q}` induces a jointly continuous bilinear
   Künneth cross-product `H^p(A) x H^q(B) -> H^{p+q}(T)`. A continuous injection into
   a Hausdorff space (or a continuous chain homotopy equivalence to a zero-differential
   Hausdorff complex) forces Hausdorff cohomology and closed coboundaries.
3. **Concrete 2-adic obstruction**: Even when every cochain group is Hausdorff, a
   continuous bijective Künneth map from a Hausdorff cohomology space does *not* imply
   that the target cohomology is Hausdorff: for `0 -> Z_disc --(x3)--> Z_{2-adic} -> 0`,
   the coboundary subgroup `3Z` is dense in `(Z, tau_2)`, so `H^1` is algebraically
   `Z/3Z` with a continuous bijection from discrete `H^1 x H^0`, yet non-Hausdorff.
4. **Concrete 2-adic positive contrast**: For `0 -> Z_disc --(x2)--> Z_{2-adic} -> 0`,
   the coboundary subgroup `2Z` is closed in `(Z, tau_2)`, so `H^1` is Hausdorff and
   the Künneth isomorphism is a homeomorphism.
-/

namespace OMA.S_mo_443742

/-! ### Part 1: Point-Set Topology and Topological Abelian Groups -/

/-- A topological space specified by its family of open subsets. -/
structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V : X → Prop, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ F : (X → Prop) → Prop,
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- A subset is closed if its complement is open. -/
def IsClosed {X : Type} (t : TopSpace X) (A : X → Prop) : Prop :=
  t.IsOpen (fun x => ¬ A x)

/-- Continuity of a map between topological spaces. -/
def Continuous {X Y : Type} (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U : Y → Prop, tY.IsOpen U → tX.IsOpen (fun x => U (f x))

/-- Hausdorff (T2) separation axiom. -/
def IsHausdorff {X : Type} (t : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ U V : X → Prop, t.IsOpen U ∧ t.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-- Product topology on `X × Y`. -/
def ProdTop {X Y : Type} (tX : TopSpace X) (tY : TopSpace Y) : TopSpace (X × Y) where
  IsOpen W := ∀ p : X × Y, W p →
    ∃ (U : X → Prop) (V : Y → Prop),
      tX.IsOpen U ∧ tY.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ =>
    ⟨fun _ => True, fun _ => True, tX.isOpen_univ, tY.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun W1 W2 h1 h2 p hp => by
    rcases h1 p hp.1 with ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩
    rcases h2 p hp.2 with ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      tX.isOpen_inter U1 U2 hU1 hU2, tY.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩, fun q hqU hqV => ⟨hsub1 q hqU.1 hqV.1, hsub2 q hqU.2 hqV.2⟩⟩
  isOpen_sUnion := fun F hF p hp => by
    rcases hp with ⟨W, hFW, hWp⟩
    rcases hF W hFW p hWp with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hFW, hsub q hqU hqV⟩⟩

/-- Subspace topology on `{x : X // P x}`. -/
def SubspaceTop {X : Type} (tX : TopSpace X) (P : X → Prop) : TopSpace (Subtype P) where
  IsOpen U := ∃ V : X → Prop, tX.IsOpen V ∧ ∀ x : Subtype P, U x ↔ V x.val
  isOpen_univ := ⟨fun _ => True, tX.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun U1 U2 h1 h2 => by
    rcases h1 with ⟨V1, hV1, hiff1⟩
    rcases h2 with ⟨V2, hV2, hiff2⟩
    refine ⟨fun x => V1 x ∧ V2 x, tX.isOpen_inter V1 V2 hV1 hV2, fun x => ?_⟩
    exact ⟨fun h => ⟨(hiff1 x).mp h.1, (hiff2 x).mp h.2⟩,
           fun h => ⟨(hiff1 x).mpr h.1, (hiff2 x).mpr h.2⟩⟩
  isOpen_sUnion := fun F hF => by
    let Fam : (X → Prop) → Prop := fun V =>
      tX.IsOpen V ∧ ∃ U : Subtype P → Prop, F U ∧ ∀ x : Subtype P, U x ↔ V x.val
    refine ⟨fun x => ∃ V, Fam V ∧ V x, tX.isOpen_sUnion Fam (fun V hV => hV.1), fun x => ?_⟩
    constructor
    · rintro ⟨U, hFU, hUx⟩
      rcases hF U hFU with ⟨V, hV, hiff⟩
      exact ⟨V, ⟨hV, U, hFU, hiff⟩, (hiff x).mp hUx⟩
    · rintro ⟨V, ⟨_, U, hFU, hiff⟩, hVx⟩
      exact ⟨U, hFU, (hiff x).mpr hVx⟩

/-- Quotient topology on `Quotient s`. -/
def QuotientTop {X : Type} (tX : TopSpace X) (s : Setoid X) : TopSpace (Quotient s) where
  IsOpen U := tX.IsOpen (fun x => U (Quotient.mk s x))
  isOpen_univ := tX.isOpen_univ
  isOpen_inter := fun U V hU hV => tX.isOpen_inter _ _ hU hV
  isOpen_sUnion := fun F hF => by
    let Fam : (X → Prop) → Prop := fun V =>
      ∃ U : Quotient s → Prop, F U ∧ V = (fun x => U (Quotient.mk s x))
    have hFam : ∀ V, Fam V → tX.IsOpen V := by
      rintro V ⟨U, hFU, rfl⟩
      exact hF U hFU
    have hEq : (fun x => ∃ U, F U ∧ U (Quotient.mk s x)) = (fun x => ∃ V, Fam V ∧ V x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨U, hFU, hUx⟩
        exact ⟨fun y => U (Quotient.mk s y), ⟨U, hFU, rfl⟩, hUx⟩
      · rintro ⟨V, ⟨U, hFU, rfl⟩, hVx⟩
        exact ⟨U, hFU, hVx⟩
    rw [hEq]
    exact tX.isOpen_sUnion Fam hFam

/-- A topological abelian group. -/
structure TopAbGroup where
  Carrier : Type
  top : TopSpace Carrier
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  cont_add : Continuous (ProdTop top top) top (fun p => add p.1 p.2)
  cont_neg : Continuous top top neg

/-- Subtraction in a topological abelian group. -/
def TopAbGroup.sub (G : TopAbGroup) (x y : G.Carrier) : G.Carrier :=
  G.add x (G.neg y)

/-! ### Part 2: Topological Cochain Complexes and Cohomology Topology -/

/-- A non-negatively graded topological cochain complex `C^0 -> C^1 -> C^2 -> ...`
with continuous group-homomorphism differentials satisfying `d^{n+1} o d^n = 0`. -/
structure TopCochainComplex where
  obj : Nat → TopAbGroup
  d : ∀ n : Nat, (obj n).Carrier → (obj (n + 1)).Carrier
  d_add : ∀ (n : Nat) (x y : (obj n).Carrier),
    d n ((obj n).add x y) = (obj (n + 1)).add (d n x) (d n y)
  d_zero : ∀ n : Nat, d n (obj n).zero = (obj (n + 1)).zero
  d_neg : ∀ (n : Nat) (x : (obj n).Carrier),
    d n ((obj n).neg x) = (obj (n + 1)).neg (d n x)
  d_cont : ∀ n : Nat, Continuous (obj n).top (obj (n + 1)).top (d n)
  d_comp : ∀ (n : Nat) (x : (obj n).Carrier), d (n + 1) (d n x) = (obj (n + 2)).zero

/-- Transport an element across an equality of degree indices. -/
def objCast (C : TopCochainComplex) {m n : Nat} (h : m = n) (x : (C.obj m).Carrier) :
    (C.obj n).Carrier :=
  h ▸ x

/-- Degree-`n` cocycles `Z^n(C) = ker(d^n)`. -/
abbrev Cocycle (C : TopCochainComplex) (n : Nat) : Type :=
  {x : (C.obj n).Carrier // C.d n x = (C.obj (n + 1)).zero}

/-- Subspace topology on the cocycle group `Z^n(C)`. -/
def cocycleTop (C : TopCochainComplex) (n : Nat) : TopSpace (Cocycle C n) :=
  SubspaceTop (C.obj n).top (fun x => C.d n x = (C.obj (n + 1)).zero)

/-- Coboundary predicate on `C^n`: `B^0(C) = {0}` and `B^{n+1}(C) = im(d^n)`. -/
def IsCoboundary (C : TopCochainComplex) : (n : Nat) → (C.obj n).Carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | n + 1, x => ∃ y : (C.obj n).Carrier, C.d n y = x

/-- Coboundary subgroup `B^n(C)` viewed as a subset of `Z^n(C)`. -/
def coboundarySub (C : TopCochainComplex) (n : Nat) : Cocycle C n → Prop :=
  fun x => IsCoboundary C n x.val

/-- Cohomologous equivalence relation on `Z^n(C)`: `x ~ y` iff `x - y in B^n(C)`. -/
def cohomSetoid (C : TopCochainComplex) (n : Nat) : Setoid (Cocycle C n) where
  r x y := IsCoboundary C n ((C.obj n).sub x.val y.val)
  iseqv := {
    refl := fun x => by
      have h0 : (C.obj n).sub x.val x.val = (C.obj n).zero := by
        unfold TopAbGroup.sub
        rw [(C.obj n).add_comm, (C.obj n).add_left_neg]
      rw [h0]
      cases n with
      | zero => rfl
      | succ k => exact ⟨(C.obj k).zero, C.d_zero k⟩
    symm := fun {x y} hxy => by
      have hneg : (C.obj n).sub y.val x.val = (C.obj n).neg ((C.obj n).sub x.val y.val) := by
        unfold TopAbGroup.sub
        have hsum : (C.obj n).add ((C.obj n).add y.val ((C.obj n).neg x.val))
            ((C.obj n).add x.val ((C.obj n).neg y.val)) = (C.obj n).zero := by
          rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg x.val) x.val,
            (C.obj n).add_left_neg, (C.obj n).zero_add,
            (C.obj n).add_comm, (C.obj n).add_left_neg]
        have hstep := congrArg (fun z => (C.obj n).add z ((C.obj n).neg ((C.obj n).add x.val ((C.obj n).neg y.val)))) hsum
        rw [(C.obj n).add_assoc, (C.obj n).add_comm ((C.obj n).add x.val ((C.obj n).neg y.val)),
          (C.obj n).add_left_neg, (C.obj n).add_comm _ (C.obj n).zero, (C.obj n).zero_add,
          (C.obj n).zero_add] at hstep
        exact hstep
      rw [hneg]
      cases n with
      | zero =>
        change (C.obj 0).neg ((C.obj 0).sub x.val y.val) = (C.obj 0).zero
        rw [hxy]
        have h0 : (C.obj 0).add ((C.obj 0).neg (C.obj 0).zero) (C.obj 0).zero = (C.obj 0).zero :=
          (C.obj 0).add_left_neg (C.obj 0).zero
        rw [(C.obj 0).add_comm, (C.obj 0).zero_add] at h0
        exact h0
      | succ k =>
        rcases hxy with ⟨w, hw⟩
        exact ⟨(C.obj k).neg w, by rw [C.d_neg, hw]⟩
    trans := fun {x y z} hxy hyz => by
      have hadd : (C.obj n).sub x.val z.val =
          (C.obj n).add ((C.obj n).sub x.val y.val) ((C.obj n).sub y.val z.val) := by
        unfold TopAbGroup.sub
        rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg y.val) y.val,
          (C.obj n).add_left_neg, (C.obj n).zero_add]
      rw [hadd]
      cases n with
      | zero =>
        change (C.obj 0).add ((C.obj 0).sub x.val y.val) ((C.obj 0).sub y.val z.val) = (C.obj 0).zero
        rw [hxy, hyz, (C.obj 0).zero_add]
      | succ k =>
        rcases hxy with ⟨w1, hw1⟩
        rcases hyz with ⟨w2, hw2⟩
        exact ⟨(C.obj k).add w1 w2, by rw [C.d_add, hw1, hw2]⟩
  }

/-- Degree-`n` cohomology `H^n(C) = Z^n(C) / B^n(C)`. -/
def Cohom (C : TopCochainComplex) (n : Nat) : Type :=
  Quotient (cohomSetoid C n)

/-- Canonical quotient topology on `H^n(C)` induced from the subspace topology on `Z^n(C)`. -/
def cohomTop (C : TopCochainComplex) (n : Nat) : TopSpace (Cohom C n) :=
  QuotientTop (cocycleTop C n) (cohomSetoid C n)

/-- A continuous cochain map between topological cochain complexes. -/
structure TopCochainMap (C D : TopCochainComplex) where
  f : ∀ n : Nat, (C.obj n).Carrier → (D.obj n).Carrier
  map_add : ∀ (n : Nat) (x y : (C.obj n).Carrier),
    f n ((C.obj n).add x y) = (D.obj n).add (f n x) (f n y)
  map_zero : ∀ n : Nat, f n (C.obj n).zero = (D.obj n).zero
  map_neg : ∀ (n : Nat) (x : (C.obj n).Carrier),
    f n ((C.obj n).neg x) = (D.obj n).neg (f n x)
  map_cont : ∀ n : Nat, Continuous (C.obj n).top (D.obj n).top (f n)
  comm_d : ∀ (n : Nat) (x : (C.obj n).Carrier), D.d n (f n x) = f (n + 1) (C.d n x)

/-- Induced map `H^n(f) : H^n(C) -> H^n(D)` on cohomology. -/
def cohomMap {C D : TopCochainComplex} (F : TopCochainMap C D) (n : Nat) :
    Cohom C n → Cohom D n :=
  Quotient.lift
    (fun x => Quotient.mk (cohomSetoid D n)
      ⟨F.f n x.val, by rw [F.comm_d, x.property, F.map_zero]⟩)
    (fun x y hxy => by
      apply Quotient.sound
      have hsub : (D.obj n).sub (F.f n x.val) (F.f n y.val) = F.f n ((C.obj n).sub x.val y.val) := by
        unfold TopAbGroup.sub
        rw [F.map_add, F.map_neg]
      change IsCoboundary D n ((D.obj n).sub (F.f n x.val) (F.f n y.val))
      rw [hsub]
      cases n with
      | zero =>
        change F.f 0 ((C.obj 0).sub x.val y.val) = (D.obj 0).zero
        rw [hxy, F.map_zero]
      | succ k =>
        rcases hxy with ⟨w, hw⟩
        exact ⟨F.f k w, by rw [F.comm_d, hw]⟩)

/-- A continuous chain homotopy equivalence between topological cochain complexes. -/
structure ContChainHomotopyEquiv (C D : TopCochainComplex) where
  toFun : TopCochainMap C D
  invFun : TopCochainMap D C
  hLeft : ∀ n : Nat, (C.obj (n + 1)).Carrier → (C.obj n).Carrier
  hRight : ∀ n : Nat, (D.obj (n + 1)).Carrier → (D.obj n).Carrier
  left_homotopy_zero : ∀ x : (C.obj 0).Carrier,
    (C.obj 0).sub (invFun.f 0 (toFun.f 0 x)) x = hLeft 0 (C.d 0 x)
  left_homotopy_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (C.obj (n + 1)).sub (invFun.f (n + 1) (toFun.f (n + 1) x)) x =
      (C.obj (n + 1)).add (C.d n (hLeft n x)) (hLeft (n + 1) (C.d (n + 1) x))
  right_homotopy_zero : ∀ y : (D.obj 0).Carrier,
    (D.obj 0).sub (toFun.f 0 (invFun.f 0 y)) y = hRight 0 (D.d 0 y)
  right_homotopy_succ : ∀ (n : Nat) (y : (D.obj (n + 1)).Carrier),
    (D.obj (n + 1)).sub (toFun.f (n + 1) (invFun.f (n + 1) y)) y =
      (D.obj (n + 1)).add (D.d n (hRight n y)) (hRight (n + 1) (D.d (n + 1) y))
  hLeft_zero : ∀ n : Nat, hLeft n (C.obj (n + 1)).zero = (C.obj n).zero
  hRight_zero : ∀ n : Nat, hRight n (D.obj (n + 1)).zero = (D.obj n).zero

/-! ### Part 3: Künneth Bilinear Cross-Product Pairing -/

/-- A jointly continuous bilinear pairing `mu : A^p x B^q -> T^{p+q}` satisfying
the graded Leibniz rule (compatible with cocycles and coboundaries). -/
structure TopKunnethPairing (A B T : TopCochainComplex) where
  mu : ∀ p q : Nat, (A.obj p).Carrier → (B.obj q).Carrier → (T.obj (p + q)).Carrier
  mu_add_left : ∀ p q a1 a2 b,
    mu p q ((A.obj p).add a1 a2) b = (T.obj (p + q)).add (mu p q a1 b) (mu p q a2 b)
  mu_add_right : ∀ p q a b1 b2,
    mu p q a ((B.obj q).add b1 b2) = (T.obj (p + q)).add (mu p q a b1) (mu p q a b2)
  mu_zero_left : ∀ p q b, mu p q (A.obj p).zero b = (T.obj (p + q)).zero
  mu_zero_right : ∀ p q a, mu p q a (B.obj q).zero = (T.obj (p + q)).zero
  mu_neg_left : ∀ p q a b, mu p q ((A.obj p).neg a) b = (T.obj (p + q)).neg (mu p q a b)
  mu_neg_right : ∀ p q a b, mu p q a ((B.obj q).neg b) = (T.obj (p + q)).neg (mu p q a b)
  mu_cont : ∀ p q : Nat,
    Continuous (ProdTop (A.obj p).top (B.obj q).top) (T.obj (p + q)).top
      (fun x => mu p q x.1 x.2)
  leibniz : ∀ (p q : Nat) (a : (A.obj p).Carrier) (b : (B.obj q).Carrier),
    T.d (p + q) (mu p q a b) =
      (T.obj (p + q + 1)).add
        (objCast T (Nat.succ_add p q) (mu (p + 1) q (A.d p a) b))
        (if p % 2 = 0 then mu p (q + 1) a (B.d q b)
         else (T.obj (p + q + 1)).neg (mu p (q + 1) a (B.d q b)))

/-- Induced bilinear Künneth cross-product `H^p(A) x H^q(B) -> H^{p+q}(T)`. -/
def kunnethCross {A B T : TopCochainComplex} (P : TopKunnethPairing A B T) (p q : Nat) :
    Cohom A p × Cohom B q → Cohom T (p + q) :=
  fun pair =>
    Quotient.lift₂
      (fun (a : Cocycle A p) (b : Cocycle B q) =>
        Quotient.mk (cohomSetoid T (p + q))
          ⟨P.mu p q a.val b.val, by
            rw [P.leibniz, a.property, b.property, P.mu_zero_left, P.mu_zero_right]
            have hcast0 : ∀ {m1 m2 : Nat} (h : m1 = m2),
                objCast T h (T.obj m1).zero = (T.obj m2).zero := by
              intro m1 m2 h; cases h; rfl
            have hcast := hcast0 (Nat.succ_add p q)
            rw [hcast, (T.obj (p + q + 1)).zero_add]
            split
            · rfl
            · have h0 := (T.obj (p + q + 1)).add_left_neg (T.obj (p + q + 1)).zero
              rw [(T.obj (p + q + 1)).add_comm, (T.obj (p + q + 1)).zero_add] at h0
              exact h0⟩)
      (fun a1 b1 a2 b2 ha hb => by
        apply Quotient.sound
        change IsCoboundary T (p + q) ((T.obj (p + q)).sub (P.mu p q a1.val b1.val) (P.mu p q a2.val b2.val))
        have hdecomp :
            (T.obj (p + q)).sub (P.mu p q a1.val b1.val) (P.mu p q a2.val b2.val) =
              (T.obj (p + q)).add
                (P.mu p q ((A.obj p).sub a1.val a2.val) b1.val)
                (P.mu p q a2.val ((B.obj q).sub b1.val b2.val)) := by
          unfold TopAbGroup.sub
          rw [P.mu_add_left, P.mu_neg_left, P.mu_add_right, P.mu_neg_right,
            (T.obj (p + q)).add_assoc,
            ← (T.obj (p + q)).add_assoc ((T.obj (p + q)).neg (P.mu p q a2.val b1.val)) (P.mu p q a2.val b1.val),
            (T.obj (p + q)).add_left_neg, (T.obj (p + q)).zero_add]
        rw [hdecomp]
        have hZeroCob : ∀ k : Nat, IsCoboundary T k (T.obj k).zero := fun k => by
          cases k with
          | zero => rfl
          | succ k' => exact ⟨(T.obj k').zero, T.d_zero k'⟩
        have hAddCob : ∀ (k : Nat) (u v : (T.obj k).Carrier),
            IsCoboundary T k u → IsCoboundary T k v → IsCoboundary T k ((T.obj k).add u v) := by
          intro k u v hu hv
          cases k with
          | zero =>
            change (T.obj 0).add u v = (T.obj 0).zero
            rw [hu, hv, (T.obj 0).zero_add]
          | succ k' =>
            rcases hu with ⟨u1, hu1⟩
            rcases hv with ⟨u2, hu2⟩
            exact ⟨(T.obj k').add u1 u2, by rw [T.d_add, hu1, hu2]⟩
        have hLeft : IsCoboundary T (p + q) (P.mu p q ((A.obj p).sub a1.val a2.val) b1.val) := by
          cases p with
          | zero =>
            rw [ha, P.mu_zero_left]
            exact hZeroCob (0 + q)
          | succ p' =>
            rcases ha with ⟨w, hw⟩
            have hleib := P.leibniz p' q w b1.val
            rw [hw, b1.property, P.mu_zero_right] at hleib
            have hneg0 : (T.obj (p' + q + 1)).neg (T.obj (p' + q + 1)).zero = (T.obj (p' + q + 1)).zero := by
              have h0 := (T.obj (p' + q + 1)).add_left_neg (T.obj (p' + q + 1)).zero
              rw [(T.obj (p' + q + 1)).add_comm, (T.obj (p' + q + 1)).zero_add] at h0
              exact h0
            have hite : (if p' % 2 = 0 then (T.obj (p' + (q + 1))).zero
                else (T.obj (p' + q + 1)).neg (T.obj (p' + (q + 1))).zero) = (T.obj (p' + q + 1)).zero := by
              split
              · rfl
              · exact hneg0
            rw [hite, (T.obj (p' + q + 1)).add_comm, (T.obj (p' + q + 1)).zero_add] at hleib
            have hcob : IsCoboundary T (p' + q + 1)
                (objCast T (Nat.succ_add p' q) (P.mu (p' + 1) q ((A.obj (p' + 1)).sub a1.val a2.val) b1.val)) :=
              ⟨P.mu p' q w b1.val, hleib⟩
            have hCastCob : ∀ {m1 m2 : Nat} (h : m1 = m2) (x : (T.obj m1).Carrier),
                IsCoboundary T m2 (objCast T h x) → IsCoboundary T m1 x := by
              intro m1 m2 h x hx
              cases h
              exact hx
            exact hCastCob (Nat.succ_add p' q) _ hcob
        have hRight : IsCoboundary T (p + q) (P.mu p q a2.val ((B.obj q).sub b1.val b2.val)) := by
          cases q with
          | zero =>
            rw [hb, P.mu_zero_right]
            exact hZeroCob (p + 0)
          | succ q' =>
            rcases hb with ⟨w, hw⟩
            have hleib := P.leibniz p q' a2.val w
            rw [a2.property, P.mu_zero_left, hw] at hleib
            have hcast0 : ∀ {m1 m2 : Nat} (h : m1 = m2),
                objCast T h (T.obj m1).zero = (T.obj m2).zero := by
              intro m1 m2 h; cases h; rfl
            have hcast := hcast0 (Nat.succ_add p q')
            rw [hcast, (T.obj (p + q' + 1)).zero_add] at hleib
            by_cases hp2 : p % 2 = 0
            · rw [if_pos hp2] at hleib
              exact ⟨P.mu p q' a2.val w, hleib⟩
            · rw [if_neg hp2] at hleib
              refine ⟨(T.obj (p + q')).neg (P.mu p q' a2.val w), ?_⟩
              change T.d (p + q') ((T.obj (p + q')).neg (P.mu p q' a2.val w)) = _
              rw [T.d_neg, hleib]
              have hnn : ∀ z : (T.obj (p + q' + 1)).Carrier,
                  (T.obj (p + q' + 1)).neg ((T.obj (p + q' + 1)).neg z) = z := by
                intro z
                have h1 := (T.obj (p + q' + 1)).add_left_neg ((T.obj (p + q' + 1)).neg z)
                have h2 := congrArg (fun u => (T.obj (p + q' + 1)).add u z) h1
                rw [(T.obj (p + q' + 1)).add_assoc, (T.obj (p + q' + 1)).add_left_neg,
                  (T.obj (p + q' + 1)).add_comm _ (T.obj (p + q' + 1)).zero,
                  (T.obj (p + q' + 1)).zero_add, (T.obj (p + q' + 1)).zero_add] at h2
                exact h2
              exact hnn _
        exact hAddCob (p + q) _ _ hLeft hRight)
      pair.1 pair.2

/-! ### Part 4: Concrete Discrete and 2-Adic Topological Complexes -/

/-- Discrete topology on a type `X`. -/
def discreteTop (X : Type) : TopSpace X where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- The 2-adic topology on `Int`: `U` is open iff every `x in U` has a `2^k`-coset inside `U`. -/
def twoAdicTop : TopSpace Int where
  IsOpen U := ∀ x : Int, U x → ∃ k : Nat, ∀ y : Int, ((2 ^ k : Nat) : Int) ∣ (y - x) → U y
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV x hx => by
    rcases hU x hx.1 with ⟨k1, hk1⟩
    rcases hV x hx.2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2, fun y hy => ?_⟩
    rcases hy with ⟨q, hq⟩
    have hpow : ((2 ^ (k1 + k2) : Nat) : Int) = ((2 ^ k1 : Nat) : Int) * ((2 ^ k2 : Nat) : Int) := by
      have hnat : 2 ^ (k1 + k2) = 2 ^ k1 * 2 ^ k2 := Nat.pow_add 2 k1 k2
      rw [hnat]
      exact Int.natCast_mul (2 ^ k1) (2 ^ k2)
    rw [hpow] at hq
    refine ⟨hk1 y ⟨((2 ^ k2 : Nat) : Int) * q, ?_⟩, hk2 y ⟨((2 ^ k1 : Nat) : Int) * q, ?_⟩⟩
    · rw [hq, Int.mul_assoc]
    · rw [hq, ← Int.mul_assoc, Int.mul_comm ((2 ^ k1 : Nat) : Int) ((2 ^ k2 : Nat) : Int), Int.mul_assoc]
  isOpen_sUnion := fun F hF x hx => by
    rcases hx with ⟨U, hFU, hUx⟩
    rcases hF U hFU x hUx with ⟨k, hk⟩
    exact ⟨k, fun y hy => ⟨U, hFU, hk y hy⟩⟩

/-- The discrete topological abelian group `(Int, discrete)`. -/
def intDiscGroup : TopAbGroup where
  Carrier := Int
  top := discreteTop Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  cont_add := fun _ _ p hp =>
    ⟨fun x => x = p.1, fun y => y = p.2, trivial, trivial, rfl, rfl,
      fun q hq1 hq2 => by
        rcases q with ⟨a, b⟩
        dsimp only at hq1 hq2
        rw [hq1, hq2]
        exact hp⟩
  cont_neg := fun _ _ => trivial

/-- The 2-adic topological abelian group `(Int, tau_2)`. -/
def intTwoAdicGroup : TopAbGroup where
  Carrier := Int
  top := twoAdicTop
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  cont_add := fun U hU p hp => by
    rcases hU (p.1 + p.2) hp with ⟨k, hk⟩
    refine ⟨fun x => ((2 ^ k : Nat) : Int) ∣ (x - p.1),
            fun y => ((2 ^ k : Nat) : Int) ∣ (y - p.2), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨k, fun z hz => ?_⟩
      rcases hx with ⟨q1, hq1⟩
      rcases hz with ⟨q2, hq2⟩
      exact ⟨q2 + q1, by rw [Int.mul_add, ← hq2, ← hq1]; omega⟩
    · intro y hy
      refine ⟨k, fun z hz => ?_⟩
      rcases hy with ⟨q1, hq1⟩
      rcases hz with ⟨q2, hq2⟩
      exact ⟨q2 + q1, by rw [Int.mul_add, ← hq2, ← hq1]; omega⟩
    · exact ⟨0, by omega⟩
    · exact ⟨0, by omega⟩
    · intro q hq1 hq2
      rcases hq1 with ⟨a, ha⟩
      rcases hq2 with ⟨b, hb⟩
      exact hk (q.1 + q.2) ⟨a + b, by rw [Int.mul_add, ← ha, ← hb]; omega⟩
  cont_neg := fun U hU x hx => by
    rcases hU (-x) hx with ⟨k, hk⟩
    refine ⟨k, fun y hy => ?_⟩
    rcases hy with ⟨q, hq⟩
    exact hk (-y) ⟨-q, by rw [Int.mul_neg, ← hq]; omega⟩

/-- The trivial topological abelian group `{0}`. -/
def trivialGroup : TopAbGroup where
  Carrier := Unit
  top := discreteTop Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  cont_add := fun _ _ p hp =>
    ⟨fun x => x = p.1, fun y => y = p.2, trivial, trivial, rfl, rfl,
      fun q hq1 hq2 => by
        rcases q with ⟨a, b⟩
        dsimp only at hq1 hq2
        rw [hq1, hq2]
        exact hp⟩
  cont_neg := fun _ _ => trivial

/-- Unit discrete cochain complex: `Z_disc` in degree `0` and `0` in all higher degrees. -/
def unitDiscComplex : TopCochainComplex where
  obj := fun n => match n with | 0 => intDiscGroup | _ + 1 => trivialGroup
  d := fun n => match n with | 0 => fun _ => () | _ + 1 => fun _ => ()
  d_add := fun n _ _ => by cases n <;> rfl
  d_zero := fun n => by cases n <;> rfl
  d_neg := fun n _ => by cases n <;> rfl
  d_cont := fun n => by cases n <;> exact fun _ _ => trivial
  d_comp := fun n _ => by cases n <;> rfl

/-- Two-term complex `0 -> Z_disc --(x m)--> (Int, top1) -> 0` concentrated in degrees `0` and `1`. -/
def mulIntComplex (m : Int) (top1 : TopSpace Int)
    (hadd : Continuous (ProdTop top1 top1) top1 (fun p => Int.add p.1 p.2))
    (hneg : Continuous top1 top1 Int.neg) : TopCochainComplex where
  obj := fun n => match n with
    | 0 => intDiscGroup
    | 1 => { Carrier := Int, top := top1, zero := 0, add := Int.add, neg := Int.neg,
             add_assoc := Int.add_assoc, zero_add := Int.zero_add,
             add_comm := Int.add_comm, add_left_neg := Int.add_left_neg,
             cont_add := hadd, cont_neg := hneg }
    | _ + 2 => trivialGroup
  d := fun n => match n with
    | 0 => fun x => Int.mul m x
    | 1 => fun _ => ()
    | _ + 2 => fun _ => ()
  d_add := fun n x y => by
    cases n with
    | zero => exact Int.mul_add m x y
    | succ k => cases k <;> rfl
  d_zero := fun n => by
    cases n with
    | zero => exact Int.mul_zero m
    | succ k => cases k <;> rfl
  d_neg := fun n x => by
    cases n with
    | zero => exact Int.mul_neg m x
    | succ k => cases k <;> rfl
  d_cont := fun n => by
    cases n with
    | zero => exact fun _ _ => trivial
    | succ k =>
      cases k with
      | zero =>
        intro U _
        let Fam : (Int → Prop) → Prop := fun V => U () ∧ V = (fun _ => True)
        have hFam : ∀ V, Fam V → top1.IsOpen V := by
          rintro V ⟨_, rfl⟩
          exact top1.isOpen_univ
        have hEq : (fun _ : Int => U ()) = (fun x => ∃ V, Fam V ∧ V x) := by
          funext x
          apply propext
          constructor
          · intro h; exact ⟨fun _ => True, ⟨h, rfl⟩, trivial⟩
          · rintro ⟨_, ⟨h, _⟩, _⟩; exact h
        change top1.IsOpen (fun _ => U ())
        rw [hEq]
        exact top1.isOpen_sUnion Fam hFam
      | succ _ => exact fun _ _ => trivial
  d_comp := fun n _ => by
    cases n with
    | zero => rfl
    | succ k => cases k <;> rfl

/-- Discrete complex `0 -> Z_disc --(x3)--> Z_disc -> 0`. -/
def discComplex3 : TopCochainComplex :=
  mulIntComplex 3 (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg

/-- 2-adic complex `0 -> Z_disc --(x3)--> Z_{2-adic} -> 0` (every cochain group is Hausdorff,
yet `B^1 = 3Z` is dense and non-closed in `Z^1 = (Z, tau_2)`). -/
def twoAdicComplex3 : TopCochainComplex :=
  mulIntComplex 3 twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg

/-- Discrete complex `0 -> Z_disc --(x2)--> Z_disc -> 0`. -/
def discComplex2 : TopCochainComplex :=
  mulIntComplex 2 (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg

/-- 2-adic complex `0 -> Z_disc --(x2)--> Z_{2-adic} -> 0` (`B^1 = 2Z` is closed in `(Z, tau_2)`). -/
def twoAdicComplex2 : TopCochainComplex :=
  mulIntComplex 2 twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg

/-- Concrete Künneth pairing `(0 -> Z_disc --(x m)--> Z_disc) x unitDiscComplex -> (0 -> Z_disc --(x m)--> Z_{2-adic})`. -/
def mulKunnethPairing (m : Int) :
    TopKunnethPairing
      (mulIntComplex m (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg)
      unitDiscComplex
      (mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg) where
  mu := fun p q => match p, q with
    | 0, 0 => fun a b => Int.mul a b
    | 1, 0 => fun a b => Int.mul a b
    | p', q' => fun _ _ =>
      ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj (p' + q')).zero
  mu_add_left := fun p q a1 a2 b => by
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.add_mul a1 a2 b
      | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.add_mul a1 a2 b
        | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
      | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
  mu_add_right := fun p q a b1 b2 => by
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.mul_add a b1 b2
      | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.mul_add a b1 b2
        | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
      | succ _ => exact ((mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg).obj _).zero_add _ |>.symm
  mu_zero_left := fun p q b => by
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.zero_mul b
      | succ _ => rfl
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.zero_mul b
        | succ _ => rfl
      | succ _ => rfl
  mu_zero_right := fun p q a => by
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.mul_zero a
      | succ _ => rfl
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.mul_zero a
        | succ _ => rfl
      | succ _ => rfl
  mu_neg_left := fun p q a b => by
    have hneg0 : ∀ (G : TopAbGroup), G.zero = G.neg G.zero := fun G => by
      have h := G.add_left_neg G.zero
      rw [G.add_comm, G.zero_add] at h
      exact h.symm
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.neg_mul a b
      | succ _ => exact hneg0 _
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.neg_mul a b
        | succ _ => exact hneg0 _
      | succ _ => exact hneg0 _
  mu_neg_right := fun p q a b => by
    have hneg0 : ∀ (G : TopAbGroup), G.zero = G.neg G.zero := fun G => by
      have h := G.add_left_neg G.zero
      rw [G.add_comm, G.zero_add] at h
      exact h.symm
    cases p with
    | zero =>
      cases q with
      | zero => exact Int.mul_neg a b
      | succ _ => exact hneg0 _
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact Int.mul_neg a b
        | succ _ => exact hneg0 _
      | succ _ => exact hneg0 _
  mu_cont := fun p q _ _ x hx =>
    ⟨fun a => a = x.1, fun b => b = x.2,
      by cases p with | zero => trivial | succ p' => cases p' <;> trivial,
      by cases q <;> trivial,
      rfl, rfl,
      fun y hy1 hy2 => by
        rcases y with ⟨a, b⟩
        dsimp only at hy1 hy2
        rw [hy1, hy2]
        exact hx⟩
  leibniz := fun p q a b => by
    cases p with
    | zero =>
      cases q with
      | zero =>
        exact (Int.mul_assoc m a b).symm.trans (Int.add_zero _).symm
      | succ q' => cases q' <;> rfl
    | succ p' =>
      cases p' with
      | zero => cases q <;> rfl
      | succ _ => cases q <;> rfl

/-- The generator `[1]` of `H^0(unitDiscComplex)`. -/
def unitClass : Cohom unitDiscComplex 0 :=
  Quotient.mk (cohomSetoid unitDiscComplex 0) ⟨(1 : Int), rfl⟩

/-! ### Main Theorem -/

/-- Complete characterization of continuity and Hausdorff-transfer properties for the
Künneth isomorphism on topological cochain complexes (mo-443742). -/
theorem main :
    -- Part 1: General topological cochain complexes
    (∀ (C : TopCochainComplex) (n : Nat),
      IsHausdorff (cohomTop C n) ↔ IsClosed (cocycleTop C n) (coboundarySub C n)) ∧
    (∀ (C D : TopCochainComplex) (F : TopCochainMap C D) (n : Nat),
      Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n)) ∧
    (∀ (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat),
      (∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
      (∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
      (IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n))) ∧
    -- Part 2: Künneth cross-product continuity & Hausdorff transfer
    (∀ (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : Nat),
      Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p + q))
        (kunnethCross P p q)) ∧
    (∀ (X Y : Type) (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y),
      Continuous tX tY f → (∀ x1 x2, f x1 = f x2 → x1 = x2) → IsHausdorff tY → IsHausdorff tX) ∧
    (∀ (C M : TopCochainComplex), ContChainHomotopyEquiv C M → ∀ (n : Nat),
      (∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero) →
      IsHausdorff (M.obj n).top →
      IsHausdorff (cohomTop C n) ∧ IsClosed (cocycleTop C n) (coboundarySub C n)) ∧
    -- Part 3: Concrete 2-adic obstruction (forward continuity of Künneth bijection does NOT imply Hausdorff target)
    ((∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top) ∧
     IsHausdorff (cohomTop discComplex3 1) ∧
     IsHausdorff (cohomTop unitDiscComplex 0) ∧
     Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
       (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) ∧
     (∀ a1 a2 : Cohom discComplex3 1,
       kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
         kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2) ∧
     (∀ y : Cohom twoAdicComplex3 1,
       ∃ a : Cohom discComplex3 1, kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y) ∧
     ¬ IsHausdorff (cohomTop twoAdicComplex3 1) ∧
     ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1)) ∧
    -- Part 4: Concrete 2-adic positive contrast (closed coboundaries yield a Künneth homeomorphism)
    (IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) ∧
     IsHausdorff (cohomTop twoAdicComplex2 1) ∧
     ∃ inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1,
       Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv ∧
       (∀ a : Cohom discComplex2 1,
         inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a) ∧
       (∀ y : Cohom twoAdicComplex2 1,
         kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y)) := by
  sorry

end OMA.S_mo_443742
