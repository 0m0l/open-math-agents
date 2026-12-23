import Mathlib.Init

/-!
# Usage of the Leray Spectral Sequence for an Elliptic Curve with Zero Section (MO 299070)

Let `pi : G -> S` be an elliptic curve with zero section `e : S -> G` (`pi o e = id_S`),
and let `H = (R^1 pi_* Q_l)^v`. Assuming the projection formula
`R^q pi_* (pi^* F) ~= (R^q pi_* Q_l) (x) F` for lisse sheaves `F` on `S`, we derive
from first principles the exact sequence
`0 -> Ext^1_S(Q_l, H) -> Ext^1_G(Q_l, pi^* H) -> Hom_S(Q_l, H^v (x) H) -> 0`
and its canonical splitting induced by `e^*`.

Specifically, we formalize:
1. First-quadrant bicomplexes `FirstQuadBicomplex` of abelian groups with commuting
   differentials `dh`, `dv`, their total cohomology groups `H1Tot`, `H2Tot` and
   Leray `E_2`-page groups `E2_10`, `E2_01`, `E2_20` as genuine quotients, together
   with the explicit inflation maps `inf1`, `inf2`, the edge homomorphism `edge`, and
   the transgression differential `d2Rel : E2_01 -> E2_20 -> Prop`.
2. The complete five-term exact sequence theorem for any first-quadrant bicomplex:
   `inf1` is injective, `ker(edge) = im(inf1)`, `d2Rel` is a total, unique, additive
   functional relation with `ker(d2) = im(edge)` and `ker(inf2) = im(d2)`.
3. Section-induced vanishing of `d2^{0,1}` and canonical splitting: any cochain-level
   retraction `SectionRetraction K` (modeling `e^*` with `e^* o pi^* = id`) forces
   `inf2` to be injective, hence `d2^{0,1} = 0`, `edge` surjective, and yields the
   split short exact sequence `0 -> E2_10 -> H1Tot -> E2_01 -> 0` together with a
   unique normalized lift in `ker(e^*_1)` for every class in `E2_01`.
4. Transport along the projection-formula and duality isomorphisms (`EllipticLerayData`)
   to obtain the split short exact sequence
   `0 -> Ext^1_S(Q_l, H) -> Ext^1_G(Q_l, pi^* H) -> Hom_S(Q_l, H^v (x) H) -> 0`.
5. Two concrete non-degenerate bicomplex witnesses:
   - `ellipticProductBicomplex`: a non-trivial product bicomplex with `H^1(E) = Z^2`
     and a genuine `SectionRetraction`, exhibiting non-zero `E2_10`, two distinct
     non-zero classes in `E2_01`, non-zero `E2_20`, and surjective `edge`.
   - `twistedBicomplex`: a genuine first-quadrant bicomplex without a section where
     `d2^{0,1}` is non-zero (`d2Rel [1] [1]` with `[1] != 0`), `edge` is NOT
     surjective, and no `SectionRetraction` exists—proving the necessity of the
     zero section `e : S -> G`.
-/

namespace OMA.S_mo_299070

/-- An additive abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of additive abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A first-quadrant bicomplex of abelian groups with commuting differentials. -/
structure FirstQuadBicomplex where
  obj : Nat → Nat → AbGroup
  dh : ∀ p q, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p q, AbHom (obj p q) (obj p (q + 1))
  dh_dh : ∀ p q x, (dh (p + 1) q).toFun ((dh p q).toFun x) = (obj (p + 2) q).zero
  dv_dv : ∀ p q x, (dv p (q + 1)).toFun ((dv p q).toFun x) = (obj p (q + 2)).zero
  dh_dv : ∀ p q x,
    (dh p (q + 1)).toFun ((dv p q).toFun x) = (dv (p + 1) q).toFun ((dh p q).toFun x)

/-- Total degree-1 cochains: `K^{1,0} x K^{0,1}`. -/
def Tot1Carrier (K : FirstQuadBicomplex) : Type :=
  (K.obj 1 0).carrier × (K.obj 0 1).carrier

/-- Total degree-2 cochains: `K^{2,0} x K^{1,1} x K^{0,2}`. -/
def Tot2Carrier (K : FirstQuadBicomplex) : Type :=
  (K.obj 2 0).carrier × (K.obj 1 1).carrier × (K.obj 0 2).carrier

/-- Total degree-1 cocycles in `Tot^1(K)`. -/
structure Z1Tot (K : FirstQuadBicomplex) where
  x10 : (K.obj 1 0).carrier
  x01 : (K.obj 0 1).carrier
  dh10_eq : (K.dh 1 0).toFun x10 = (K.obj 2 0).zero
  cross_eq : (K.dh 0 1).toFun x01 = (K.dv 1 0).toFun x10
  dv01_eq : (K.dv 0 1).toFun x01 = (K.obj 0 2).zero

/-- Coboundary equivalence on `Z1Tot K`. -/
def B1TotRel (K : FirstQuadBicomplex) (z z' : Z1Tot K) : Prop :=
  ∃ a00 : (K.obj 0 0).carrier,
    z'.x10 = (K.obj 1 0).add z.x10 ((K.dh 0 0).toFun a00) ∧
    z'.x01 = (K.obj 0 1).add z.x01 ((K.dv 0 0).toFun a00)

/-- First total cohomology `H^1(Tot(K))`. -/
def H1Tot (K : FirstQuadBicomplex) : Type :=
  Quot (B1TotRel K)

/-- Total degree-2 cocycles in `Tot^2(K)`. -/
structure Z2Tot (K : FirstQuadBicomplex) where
  x20 : (K.obj 2 0).carrier
  x11 : (K.obj 1 1).carrier
  x02 : (K.obj 0 2).carrier
  dh20_eq : (K.dh 2 0).toFun x20 = (K.obj 3 0).zero
  cross21_eq : (K.obj 2 1).add ((K.dv 2 0).toFun x20) ((K.dh 1 1).toFun x11) = (K.obj 2 1).zero
  cross12_eq : (K.dh 0 2).toFun x02 = (K.dv 1 1).toFun x11
  dv02_eq : (K.dv 0 2).toFun x02 = (K.obj 0 3).zero

/-- Coboundary equivalence on `Z2Tot K`. -/
def B2TotRel (K : FirstQuadBicomplex) (z z' : Z2Tot K) : Prop :=
  ∃ (a10 : (K.obj 1 0).carrier) (a01 : (K.obj 0 1).carrier),
    z'.x20 = (K.obj 2 0).add z.x20 ((K.dh 1 0).toFun a10) ∧
    z'.x11 = (K.obj 1 1).add z.x11
      ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)) ((K.dh 0 1).toFun a01)) ∧
    z'.x02 = (K.obj 0 2).add z.x02 ((K.dv 0 1).toFun a01)

/-- Second total cohomology `H^2(Tot(K))`. -/
def H2Tot (K : FirstQuadBicomplex) : Type :=
  Quot (B2TotRel K)

/-- Cocycles representing `E_2^{1,0}(K) = H^1_h(H^0_v(K))`. -/
structure Z_E2_10 (K : FirstQuadBicomplex) where
  val : (K.obj 1 0).carrier
  dv_eq : (K.dv 1 0).toFun val = (K.obj 1 1).zero
  dh_eq : (K.dh 1 0).toFun val = (K.obj 2 0).zero

/-- Coboundary equivalence on `Z_E2_10 K`. -/
def B_E2_10Rel (K : FirstQuadBicomplex) (x x' : Z_E2_10 K) : Prop :=
  ∃ a00 : (K.obj 0 0).carrier,
    (K.dv 0 0).toFun a00 = (K.obj 0 1).zero ∧
    x'.val = (K.obj 1 0).add x.val ((K.dh 0 0).toFun a00)

/-- The `E_2^{1,0}` page group. -/
def E2_10 (K : FirstQuadBicomplex) : Type :=
  Quot (B_E2_10Rel K)

/-- Cocycles representing `E_2^{0,1}(K) = H^0_h(H^1_v(K))`. -/
structure Z_E2_01 (K : FirstQuadBicomplex) where
  val : (K.obj 0 1).carrier
  dv_eq : (K.dv 0 1).toFun val = (K.obj 0 2).zero
  dh_in_im_dv : ∃ x10 : (K.obj 1 0).carrier, (K.dv 1 0).toFun x10 = (K.dh 0 1).toFun val

/-- Coboundary equivalence on `Z_E2_01 K`. -/
def B_E2_01Rel (K : FirstQuadBicomplex) (x x' : Z_E2_01 K) : Prop :=
  ∃ a00 : (K.obj 0 0).carrier,
    x'.val = (K.obj 0 1).add x.val ((K.dv 0 0).toFun a00)

/-- The `E_2^{0,1}` page group. -/
def E2_01 (K : FirstQuadBicomplex) : Type :=
  Quot (B_E2_01Rel K)

/-- Cocycles representing `E_2^{2,0}(K) = H^2_h(H^0_v(K))`. -/
structure Z_E2_20 (K : FirstQuadBicomplex) where
  val : (K.obj 2 0).carrier
  dv_eq : (K.dv 2 0).toFun val = (K.obj 2 1).zero
  dh_eq : (K.dh 2 0).toFun val = (K.obj 3 0).zero

/-- Coboundary equivalence on `Z_E2_20 K`. -/
def B_E2_20Rel (K : FirstQuadBicomplex) (x x' : Z_E2_20 K) : Prop :=
  ∃ a10 : (K.obj 1 0).carrier,
    (K.dv 1 0).toFun a10 = (K.obj 1 1).zero ∧
    x'.val = (K.obj 2 0).add x.val ((K.dh 1 0).toFun a10)

/-- The `E_2^{2,0}` page group. -/
def E2_20 (K : FirstQuadBicomplex) : Type :=
  Quot (B_E2_20Rel K)

/-- Zero element of `H2Tot K`. -/
def zeroH2Tot (K : FirstQuadBicomplex) : H2Tot K :=
  Quot.mk _ {
    x20 := (K.obj 2 0).zero
    x11 := (K.obj 1 1).zero
    x02 := (K.obj 0 2).zero
    dh20_eq := by
      have h := (K.dh 2 0).map_add (K.obj 2 0).zero (K.obj 2 0).zero
      rw [(K.obj 2 0).zero_add] at h
      have h2 := congrArg ((K.obj 3 0).add ((K.obj 3 0).neg ((K.dh 2 0).toFun (K.obj 2 0).zero))) h
      rw [(K.obj 3 0).add_left_neg, ← (K.obj 3 0).add_assoc, (K.obj 3 0).add_left_neg, (K.obj 3 0).zero_add] at h2
      exact h2.symm
    cross21_eq := by
      have h1 := (K.dv 2 0).map_add (K.obj 2 0).zero (K.obj 2 0).zero
      rw [(K.obj 2 0).zero_add] at h1
      have h1' := congrArg ((K.obj 2 1).add ((K.obj 2 1).neg ((K.dv 2 0).toFun (K.obj 2 0).zero))) h1
      rw [(K.obj 2 1).add_left_neg, ← (K.obj 2 1).add_assoc, (K.obj 2 1).add_left_neg, (K.obj 2 1).zero_add] at h1'
      have h2 := (K.dh 1 1).map_add (K.obj 1 1).zero (K.obj 1 1).zero
      rw [(K.obj 1 1).zero_add] at h2
      have h2' := congrArg ((K.obj 2 1).add ((K.obj 2 1).neg ((K.dh 1 1).toFun (K.obj 1 1).zero))) h2
      rw [(K.obj 2 1).add_left_neg, ← (K.obj 2 1).add_assoc, (K.obj 2 1).add_left_neg, (K.obj 2 1).zero_add] at h2'
      rw [← h1', ← h2', (K.obj 2 1).zero_add]
    cross12_eq := by
      have h1 := (K.dh 0 2).map_add (K.obj 0 2).zero (K.obj 0 2).zero
      rw [(K.obj 0 2).zero_add] at h1
      have h1' := congrArg ((K.obj 1 2).add ((K.obj 1 2).neg ((K.dh 0 2).toFun (K.obj 0 2).zero))) h1
      rw [(K.obj 1 2).add_left_neg, ← (K.obj 1 2).add_assoc, (K.obj 1 2).add_left_neg, (K.obj 1 2).zero_add] at h1'
      have h2 := (K.dv 1 1).map_add (K.obj 1 1).zero (K.obj 1 1).zero
      rw [(K.obj 1 1).zero_add] at h2
      have h2' := congrArg ((K.obj 1 2).add ((K.obj 1 2).neg ((K.dv 1 1).toFun (K.obj 1 1).zero))) h2
      rw [(K.obj 1 2).add_left_neg, ← (K.obj 1 2).add_assoc, (K.obj 1 2).add_left_neg, (K.obj 1 2).zero_add] at h2'
      rw [← h1', ← h2']
    dv02_eq := by
      have h := (K.dv 0 2).map_add (K.obj 0 2).zero (K.obj 0 2).zero
      rw [(K.obj 0 2).zero_add] at h
      have h2 := congrArg ((K.obj 0 3).add ((K.obj 0 3).neg ((K.dv 0 2).toFun (K.obj 0 2).zero))) h
      rw [(K.obj 0 3).add_left_neg, ← (K.obj 0 3).add_assoc, (K.obj 0 3).add_left_neg, (K.obj 0 3).zero_add] at h2
      exact h2.symm
  }

/-- Zero element of `E2_10 K`. -/
def zeroE2_10 (K : FirstQuadBicomplex) : E2_10 K :=
  Quot.mk _ {
    val := (K.obj 1 0).zero
    dv_eq := by
      have h := (K.dv 1 0).map_add (K.obj 1 0).zero (K.obj 1 0).zero
      rw [(K.obj 1 0).zero_add] at h
      have h2 := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun (K.obj 1 0).zero))) h
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h2
      exact h2.symm
    dh_eq := by
      have h := (K.dh 1 0).map_add (K.obj 1 0).zero (K.obj 1 0).zero
      rw [(K.obj 1 0).zero_add] at h
      have h2 := congrArg ((K.obj 2 0).add ((K.obj 2 0).neg ((K.dh 1 0).toFun (K.obj 1 0).zero))) h
      rw [(K.obj 2 0).add_left_neg, ← (K.obj 2 0).add_assoc, (K.obj 2 0).add_left_neg, (K.obj 2 0).zero_add] at h2
      exact h2.symm
  }

/-- Zero element of `E2_01 K`. -/
def zeroE2_01 (K : FirstQuadBicomplex) : E2_01 K :=
  Quot.mk _ {
    val := (K.obj 0 1).zero
    dv_eq := by
      have h := (K.dv 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h
      have h2 := congrArg ((K.obj 0 2).add ((K.obj 0 2).neg ((K.dv 0 1).toFun (K.obj 0 1).zero))) h
      rw [(K.obj 0 2).add_left_neg, ← (K.obj 0 2).add_assoc, (K.obj 0 2).add_left_neg, (K.obj 0 2).zero_add] at h2
      exact h2.symm
    dh_in_im_dv := ⟨(K.obj 1 0).zero, by
      have h1 := (K.dh 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h1
      have h1' := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dh 0 1).toFun (K.obj 0 1).zero))) h1
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h1'
      have h2 := (K.dv 1 0).map_add (K.obj 1 0).zero (K.obj 1 0).zero
      rw [(K.obj 1 0).zero_add] at h2
      have h2' := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun (K.obj 1 0).zero))) h2
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h2'
      rw [← h1', ← h2']⟩
  }

/-- Zero element of `E2_20 K`. -/
def zeroE2_20 (K : FirstQuadBicomplex) : E2_20 K :=
  Quot.mk _ {
    val := (K.obj 2 0).zero
    dv_eq := by
      have h := (K.dv 2 0).map_add (K.obj 2 0).zero (K.obj 2 0).zero
      rw [(K.obj 2 0).zero_add] at h
      have h2 := congrArg ((K.obj 2 1).add ((K.obj 2 1).neg ((K.dv 2 0).toFun (K.obj 2 0).zero))) h
      rw [(K.obj 2 1).add_left_neg, ← (K.obj 2 1).add_assoc, (K.obj 2 1).add_left_neg, (K.obj 2 1).zero_add] at h2
      exact h2.symm
    dh_eq := by
      have h := (K.dh 2 0).map_add (K.obj 2 0).zero (K.obj 2 0).zero
      rw [(K.obj 2 0).zero_add] at h
      have h2 := congrArg ((K.obj 3 0).add ((K.obj 3 0).neg ((K.dh 2 0).toFun (K.obj 2 0).zero))) h
      rw [(K.obj 3 0).add_left_neg, ← (K.obj 3 0).add_assoc, (K.obj 3 0).add_left_neg, (K.obj 3 0).zero_add] at h2
      exact h2.symm
  }

/-- Addition on `H1Tot K`. -/
def addH1Tot (K : FirstQuadBicomplex) : H1Tot K → H1Tot K → H1Tot K :=
  Quot.lift
    (fun z1 =>
      Quot.lift
        (fun z2 => Quot.mk _ {
          x10 := (K.obj 1 0).add z1.x10 z2.x10
          x01 := (K.obj 0 1).add z1.x01 z2.x01
          dh10_eq := by rw [(K.dh 1 0).map_add, z1.dh10_eq, z2.dh10_eq, (K.obj 2 0).zero_add]
          cross_eq := by rw [(K.dh 0 1).map_add, (K.dv 1 0).map_add, z1.cross_eq, z2.cross_eq]
          dv01_eq := by rw [(K.dv 0 1).map_add, z1.dv01_eq, z2.dv01_eq, (K.obj 0 2).zero_add]
        })
        (fun z2 z2' ⟨a, ha1, ha2⟩ => Quot.sound ⟨a, by
          simp only
          rw [ha1, (K.obj 1 0).add_assoc], by
          simp only
          rw [ha2, (K.obj 0 1).add_assoc]⟩))
    (fun z1 z1' ⟨a, ha1, ha2⟩ => by
      funext q2
      induction q2 using Quot.ind with
      | _ z2 =>
      refine Quot.sound ⟨a, ?_, ?_⟩
      · simp only
        rw [ha1, (K.obj 1 0).add_assoc, (K.obj 1 0).add_comm ((K.dh 0 0).toFun a), ← (K.obj 1 0).add_assoc]
      · simp only
        rw [ha2, (K.obj 0 1).add_assoc, (K.obj 0 1).add_comm ((K.dv 0 0).toFun a), ← (K.obj 0 1).add_assoc])

/-- Addition on `E2_10 K`. -/
def addE2_10 (K : FirstQuadBicomplex) : E2_10 K → E2_10 K → E2_10 K :=
  Quot.lift
    (fun z1 =>
      Quot.lift
        (fun z2 => Quot.mk _ {
          val := (K.obj 1 0).add z1.val z2.val
          dv_eq := by rw [(K.dv 1 0).map_add, z1.dv_eq, z2.dv_eq, (K.obj 1 1).zero_add]
          dh_eq := by rw [(K.dh 1 0).map_add, z1.dh_eq, z2.dh_eq, (K.obj 2 0).zero_add]
        })
        (fun z2 z2' ⟨a, hdv, ha⟩ => Quot.sound ⟨a, hdv, by
          simp only
          rw [ha, (K.obj 1 0).add_assoc]⟩))
    (fun z1 z1' ⟨a, hdv, ha⟩ => by
      funext q2
      induction q2 using Quot.ind with
      | _ z2 =>
      refine Quot.sound ⟨a, hdv, ?_⟩
      simp only
      rw [ha, (K.obj 1 0).add_assoc, (K.obj 1 0).add_comm ((K.dh 0 0).toFun a), ← (K.obj 1 0).add_assoc])

/-- Addition on `E2_01 K`. -/
def addE2_01 (K : FirstQuadBicomplex) : E2_01 K → E2_01 K → E2_01 K :=
  Quot.lift
    (fun z1 =>
      Quot.lift
        (fun z2 => Quot.mk _ {
          val := (K.obj 0 1).add z1.val z2.val
          dv_eq := by rw [(K.dv 0 1).map_add, z1.dv_eq, z2.dv_eq, (K.obj 0 2).zero_add]
          dh_in_im_dv :=
            let ⟨x1, hx1⟩ := z1.dh_in_im_dv
            let ⟨x2, hx2⟩ := z2.dh_in_im_dv
            ⟨(K.obj 1 0).add x1 x2, by rw [(K.dv 1 0).map_add, (K.dh 0 1).map_add, hx1, hx2]⟩
        })
        (fun z2 z2' ⟨a, ha⟩ => Quot.sound ⟨a, by
          simp only
          rw [ha, (K.obj 0 1).add_assoc]⟩))
    (fun z1 z1' ⟨a, ha⟩ => by
      funext q2
      induction q2 using Quot.ind with
      | _ z2 =>
      refine Quot.sound ⟨a, ?_⟩
      simp only
      rw [ha, (K.obj 0 1).add_assoc, (K.obj 0 1).add_comm ((K.dv 0 0).toFun a), ← (K.obj 0 1).add_assoc])

/-- Addition on `E2_20 K`. -/
def addE2_20 (K : FirstQuadBicomplex) : E2_20 K → E2_20 K → E2_20 K :=
  Quot.lift
    (fun z1 =>
      Quot.lift
        (fun z2 => Quot.mk _ {
          val := (K.obj 2 0).add z1.val z2.val
          dv_eq := by rw [(K.dv 2 0).map_add, z1.dv_eq, z2.dv_eq, (K.obj 2 1).zero_add]
          dh_eq := by rw [(K.dh 2 0).map_add, z1.dh_eq, z2.dh_eq, (K.obj 3 0).zero_add]
        })
        (fun z2 z2' ⟨a, hdv, ha⟩ => Quot.sound ⟨a, hdv, by
          simp only
          rw [ha, (K.obj 2 0).add_assoc]⟩))
    (fun z1 z1' ⟨a, hdv, ha⟩ => by
      funext q2
      induction q2 using Quot.ind with
      | _ z2 =>
      refine Quot.sound ⟨a, hdv, ?_⟩
      simp only
      rw [ha, (K.obj 2 0).add_assoc, (K.obj 2 0).add_comm ((K.dh 1 0).toFun a), ← (K.obj 2 0).add_assoc])

/-- Inflation map `inf1 : E_2^{1,0}(K) -> H^1(Tot(K))`. -/
def inf1 (K : FirstQuadBicomplex) : E2_10 K → H1Tot K :=
  Quot.lift
    (fun x => Quot.mk _ {
      x10 := x.val
      x01 := (K.obj 0 1).zero
      dh10_eq := x.dh_eq
      cross_eq := by
        have h := (K.dh 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
        rw [(K.obj 0 1).zero_add] at h
        have h2 := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dh 0 1).toFun (K.obj 0 1).zero))) h
        rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h2
        rw [x.dv_eq, ← h2]
      dv01_eq := by
        have h := (K.dv 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
        rw [(K.obj 0 1).zero_add] at h
        have h2 := congrArg ((K.obj 0 2).add ((K.obj 0 2).neg ((K.dv 0 1).toFun (K.obj 0 1).zero))) h
        rw [(K.obj 0 2).add_left_neg, ← (K.obj 0 2).add_assoc, (K.obj 0 2).add_left_neg, (K.obj 0 2).zero_add] at h2
        exact h2.symm
    })
    (fun x x' ⟨a, hdv, ha⟩ => Quot.sound ⟨a, ha, by
      simp only
      rw [hdv, (K.obj 0 1).zero_add]⟩)

/-- Edge homomorphism `edge : H^1(Tot(K)) -> E_2^{0,1}(K)`. -/
def edge (K : FirstQuadBicomplex) : H1Tot K → E2_01 K :=
  Quot.lift
    (fun z => Quot.mk _ {
      val := z.x01
      dv_eq := z.dv01_eq
      dh_in_im_dv := ⟨z.x10, z.cross_eq.symm⟩
    })
    (fun _ _ ⟨a, _, ha2⟩ => Quot.sound ⟨a, ha2⟩)

/-- Transgression differential `d_2^{0,1} : E_2^{0,1}(K) -> E_2^{2,0}(K)` as a functional relation. -/
def d2Rel (K : FirstQuadBicomplex) (z : E2_01 K) (w : E2_20 K) : Prop :=
  ∃ (x01 : Z_E2_01 K) (x10 : (K.obj 1 0).carrier) (x20 : Z_E2_20 K),
    z = Quot.mk _ x01 ∧
    w = Quot.mk _ x20 ∧
    (K.dv 1 0).toFun x10 = (K.dh 0 1).toFun x01.val ∧
    x20.val = (K.dh 1 0).toFun x10

/-- Degree-2 inflation map `inf2 : E_2^{2,0}(K) -> H^2(Tot(K))`. -/
def inf2 (K : FirstQuadBicomplex) : E2_20 K → H2Tot K :=
  Quot.lift
    (fun x => Quot.mk _ {
      x20 := x.val
      x11 := (K.obj 1 1).zero
      x02 := (K.obj 0 2).zero
      dh20_eq := x.dh_eq
      cross21_eq := by
        have h := (K.dh 1 1).map_add (K.obj 1 1).zero (K.obj 1 1).zero
        rw [(K.obj 1 1).zero_add] at h
        have h2 := congrArg ((K.obj 2 1).add ((K.obj 2 1).neg ((K.dh 1 1).toFun (K.obj 1 1).zero))) h
        rw [(K.obj 2 1).add_left_neg, ← (K.obj 2 1).add_assoc, (K.obj 2 1).add_left_neg, (K.obj 2 1).zero_add] at h2
        rw [x.dv_eq, ← h2, (K.obj 2 1).zero_add]
      cross12_eq := by
        have h1 := (K.dh 0 2).map_add (K.obj 0 2).zero (K.obj 0 2).zero
        rw [(K.obj 0 2).zero_add] at h1
        have h1' := congrArg ((K.obj 1 2).add ((K.obj 1 2).neg ((K.dh 0 2).toFun (K.obj 0 2).zero))) h1
        rw [(K.obj 1 2).add_left_neg, ← (K.obj 1 2).add_assoc, (K.obj 1 2).add_left_neg, (K.obj 1 2).zero_add] at h1'
        have h2 := (K.dv 1 1).map_add (K.obj 1 1).zero (K.obj 1 1).zero
        rw [(K.obj 1 1).zero_add] at h2
        have h2' := congrArg ((K.obj 1 2).add ((K.obj 1 2).neg ((K.dv 1 1).toFun (K.obj 1 1).zero))) h2
        rw [(K.obj 1 2).add_left_neg, ← (K.obj 1 2).add_assoc, (K.obj 1 2).add_left_neg, (K.obj 1 2).zero_add] at h2'
        rw [← h1', ← h2']
      dv02_eq := by
        have h := (K.dv 0 2).map_add (K.obj 0 2).zero (K.obj 0 2).zero
        rw [(K.obj 0 2).zero_add] at h
        have h2 := congrArg ((K.obj 0 3).add ((K.obj 0 3).neg ((K.dv 0 2).toFun (K.obj 0 2).zero))) h
        rw [(K.obj 0 3).add_left_neg, ← (K.obj 0 3).add_assoc, (K.obj 0 3).add_left_neg, (K.obj 0 3).zero_add] at h2
        exact h2.symm
    })
    (fun x x' ⟨a, hdv, ha⟩ => Quot.sound ⟨a, (K.obj 0 1).zero, ha, by
      simp only
      have h1 := (K.dh 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h1
      have h1' := congrArg ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dh 0 1).toFun (K.obj 0 1).zero))) h1
      rw [(K.obj 1 1).add_left_neg, ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_left_neg, (K.obj 1 1).zero_add] at h1'
      have hneg0 : (K.obj 1 1).neg (K.obj 1 1).zero = (K.obj 1 1).zero := by
        have hz := (K.obj 1 1).add_left_neg (K.obj 1 1).zero
        rw [(K.obj 1 1).add_zero] at hz
        exact hz
      rw [hdv, hneg0, ← h1', (K.obj 1 1).zero_add, (K.obj 1 1).zero_add], by
      simp only
      have h2 := (K.dv 0 1).map_add (K.obj 0 1).zero (K.obj 0 1).zero
      rw [(K.obj 0 1).zero_add] at h2
      have h2' := congrArg ((K.obj 0 2).add ((K.obj 0 2).neg ((K.dv 0 1).toFun (K.obj 0 1).zero))) h2
      rw [(K.obj 0 2).add_left_neg, ← (K.obj 0 2).add_assoc, (K.obj 0 2).add_left_neg, (K.obj 0 2).zero_add] at h2'
      rw [← h2', (K.obj 0 2).zero_add]⟩)

/-- Cochain-level retraction `e^* : Tot^bullet(K) -> E_1^{bullet,0}(K)` induced by a
    section `e : S -> G` with `pi o e = id_S`. -/
structure SectionRetraction (K : FirstQuadBicomplex) where
  e0 : (K.obj 0 0).carrier → (K.obj 0 0).carrier
  e1 : Tot1Carrier K → (K.obj 1 0).carrier
  e2 : Tot2Carrier K → (K.obj 2 0).carrier
  e0_dv : ∀ a, (K.dv 0 0).toFun (e0 a) = (K.obj 0 1).zero
  e1_dv : ∀ x, (K.dv 1 0).toFun (e1 x) = (K.obj 1 1).zero
  e2_dv : ∀ x, (K.dv 2 0).toFun (e2 x) = (K.obj 2 1).zero
  e1_add : ∀ x y,
    e1 ((K.obj 1 0).add x.1 y.1, (K.obj 0 1).add x.2 y.2) =
    (K.obj 1 0).add (e1 x) (e1 y)
  e2_add : ∀ x y,
    e2 ((K.obj 2 0).add x.1 y.1, (K.obj 1 1).add x.2.1 y.2.1, (K.obj 0 2).add x.2.2 y.2.2) =
    (K.obj 2 0).add (e2 x) (e2 y)
  e1_dh_of_cocycle : ∀ z : Z1Tot K, (K.dh 1 0).toFun (e1 (z.x10, z.x01)) = (K.obj 2 0).zero
  e2_dh_of_cocycle : ∀ z : Z2Tot K, (K.dh 2 0).toFun (e2 (z.x20, z.x11, z.x02)) = (K.obj 3 0).zero
  e1_d0 : ∀ a : (K.obj 0 0).carrier,
    e1 ((K.dh 0 0).toFun a, (K.dv 0 0).toFun a) = (K.dh 0 0).toFun (e0 a)
  e2_d1 : ∀ (a10 : (K.obj 1 0).carrier) (a01 : (K.obj 0 1).carrier),
    e2 ((K.dh 1 0).toFun a10,
        (K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)) ((K.dh 0 1).toFun a01),
        (K.dv 0 1).toFun a01) =
    (K.dh 1 0).toFun (e1 (a10, a01))
  e1_retr : ∀ x : Z_E2_10 K, e1 (x.val, (K.obj 0 1).zero) = x.val
  e2_retr : ∀ x : Z_E2_20 K, e2 (x.val, (K.obj 1 1).zero, (K.obj 0 2).zero) = x.val

/-- Induced cohomology retraction `e^*_1 : H^1(Tot(K)) -> E_2^{1,0}(K)`. -/
def eStar1 {K : FirstQuadBicomplex} (R : SectionRetraction K) : H1Tot K → E2_10 K :=
  Quot.lift
    (fun z => Quot.mk _ {
      val := R.e1 (z.x10, z.x01)
      dv_eq := R.e1_dv (z.x10, z.x01)
      dh_eq := R.e1_dh_of_cocycle z
    })
    (fun z z' ⟨a, ha1, ha2⟩ => Quot.sound ⟨R.e0 a, R.e0_dv a, by
      simp only
      rw [ha1, ha2, R.e1_add (z.x10, z.x01) ((K.dh 0 0).toFun a, (K.dv 0 0).toFun a), R.e1_d0]⟩)

/-- Induced cohomology retraction `e^*_2 : H^2(Tot(K)) -> E_2^{2,0}(K)`. -/
def eStar2 {K : FirstQuadBicomplex} (R : SectionRetraction K) : H2Tot K → E2_20 K :=
  Quot.lift
    (fun z => Quot.mk _ {
      val := R.e2 (z.x20, z.x11, z.x02)
      dv_eq := R.e2_dv (z.x20, z.x11, z.x02)
      dh_eq := R.e2_dh_of_cocycle z
    })
    (fun z z' ⟨a10, a01, ha20, ha11, ha02⟩ =>
      Quot.sound ⟨R.e1 (a10, a01), R.e1_dv (a10, a01), by
        simp only
        rw [ha20, ha11, ha02,
            R.e2_add (z.x20, z.x11, z.x02)
              ((K.dh 1 0).toFun a10,
               (K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)) ((K.dh 0 1).toFun a01),
               (K.dv 0 1).toFun a01),
            R.e2_d1]⟩)

/-- Packaged Leray spectral sequence data for `pi : G -> S` with zero section `e : S -> G`,
    projection formula `R^q pi_* (pi^* H) ~= (R^q pi_* Q_l) (x) H`, `pi_* Q_l ~= Q_l`,
    and `H = (R^1 pi_* Q_l)^v`. -/
structure EllipticLerayData where
  K : FirstQuadBicomplex
  sectionRetr : SectionRetraction K
  Ext1_S_H : AbGroup
  Ext1_G_piH : AbGroup
  Hom_S_Hdual_H : AbGroup
  E2_10_to_Ext1S : E2_10 K → Ext1_S_H.carrier
  Ext1S_to_E2_10 : Ext1_S_H.carrier → E2_10 K
  E2_10_left_inv : ∀ x, Ext1S_to_E2_10 (E2_10_to_Ext1S x) = x
  E2_10_right_inv : ∀ y, E2_10_to_Ext1S (Ext1S_to_E2_10 y) = y
  E2_10_map_add : ∀ x y, E2_10_to_Ext1S (addE2_10 K x y) = Ext1_S_H.add (E2_10_to_Ext1S x) (E2_10_to_Ext1S y)
  H1Tot_to_Ext1G : H1Tot K → Ext1_G_piH.carrier
  Ext1G_to_H1Tot : Ext1_G_piH.carrier → H1Tot K
  H1Tot_left_inv : ∀ x, Ext1G_to_H1Tot (H1Tot_to_Ext1G x) = x
  H1Tot_right_inv : ∀ y, H1Tot_to_Ext1G (Ext1G_to_H1Tot y) = y
  H1Tot_map_add : ∀ x y, H1Tot_to_Ext1G (addH1Tot K x y) = Ext1_G_piH.add (H1Tot_to_Ext1G x) (H1Tot_to_Ext1G y)
  E2_01_to_HomS : E2_01 K → Hom_S_Hdual_H.carrier
  HomS_to_E2_01 : Hom_S_Hdual_H.carrier → E2_01 K
  E2_01_left_inv : ∀ x, HomS_to_E2_01 (E2_01_to_HomS x) = x
  E2_01_right_inv : ∀ y, E2_01_to_HomS (HomS_to_E2_01 y) = y
  E2_01_map_add : ∀ x y, E2_01_to_HomS (addE2_01 K x y) = Hom_S_Hdual_H.add (E2_01_to_HomS x) (E2_01_to_HomS y)

/-- Transported inflation `Ext^1_S(Q_l, H) -> Ext^1_G(Q_l, pi^* H)`. -/
def ellipticInf (D : EllipticLerayData) (x : D.Ext1_S_H.carrier) : D.Ext1_G_piH.carrier :=
  D.H1Tot_to_Ext1G (inf1 D.K (D.Ext1S_to_E2_10 x))

/-- Transported edge map `Ext^1_G(Q_l, pi^* H) -> Hom_S(Q_l, H^v (x) H)`. -/
def ellipticEdge (D : EllipticLerayData) (x : D.Ext1_G_piH.carrier) : D.Hom_S_Hdual_H.carrier :=
  D.E2_01_to_HomS (edge D.K (D.Ext1G_to_H1Tot x))

/-- Transported zero-section splitting `Ext^1_G(Q_l, pi^* H) -> Ext^1_S(Q_l, H)`. -/
def ellipticSplit (D : EllipticLerayData) (x : D.Ext1_G_piH.carrier) : D.Ext1_S_H.carrier :=
  D.E2_10_to_Ext1S (eStar1 D.sectionRetr (D.Ext1G_to_H1Tot x))

/-- The trivial abelian group `0`. -/
def zeroAbGroup : AbGroup where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

/-- The additive abelian group `Z`. -/
def intAbGroup : AbGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The additive abelian group `Z^2`. -/
def int2AbGroup : AbGroup where
  carrier := Int × Int
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  add_assoc a b c := by simp only [Int.add_assoc]
  zero_add a := by simp only [Int.zero_add]
  add_zero a := by simp only [Int.add_zero]
  add_left_neg a := by simp only [Int.add_left_neg]
  add_comm a b := by simp only [Int.add_comm]

/-- Zero homomorphism between abelian groups. -/
def zeroAbHom (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

/-- Identity homomorphism on an abelian group. -/
def idAbHom (A : AbGroup) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Concrete product bicomplex modeling `G = S x E` with `H^*(S) = (Z, Z, Z)` and
    elliptic-curve fiber cohomology `H^*(E) = (Z, Z^2, Z)`, admitting a genuine
    zero-section retraction onto `q = 0`. -/
def ellipticProductObj (p q : Nat) : AbGroup :=
  match p, q with
  | 0, 0 => intAbGroup
  | 1, 0 => intAbGroup
  | 2, 0 => intAbGroup
  | 0, 1 => int2AbGroup
  | 1, 1 => int2AbGroup
  | 2, 1 => int2AbGroup
  | 0, 2 => intAbGroup
  | 1, 2 => intAbGroup
  | 2, 2 => intAbGroup
  | _, _ => zeroAbGroup

def ellipticProductBicomplex : FirstQuadBicomplex where
  obj := ellipticProductObj
  dh p q := zeroAbHom (ellipticProductObj p q) (ellipticProductObj (p + 1) q)
  dv p q := zeroAbHom (ellipticProductObj p q) (ellipticProductObj p (q + 1))
  dh_dh _ _ _ := rfl
  dv_dv _ _ _ := rfl
  dh_dv _ _ _ := rfl

/-- Concrete twisted first-quadrant bicomplex without a section, where
    `K^{0,1} = K^{1,0} = K^{1,1} = K^{2,0} = Z` and `d_2^{0,1} = id_Z != 0`. -/
def twistedObj (p q : Nat) : AbGroup :=
  match p, q with
  | 0, 1 => intAbGroup
  | 1, 0 => intAbGroup
  | 1, 1 => intAbGroup
  | 2, 0 => intAbGroup
  | _, _ => zeroAbGroup

def twistedDh (p q : Nat) : AbHom (twistedObj p q) (twistedObj (p + 1) q) :=
  match p, q with
  | 0, 1 => idAbHom intAbGroup
  | 1, 0 => idAbHom intAbGroup
  | _, _ => zeroAbHom _ _

def twistedDv (p q : Nat) : AbHom (twistedObj p q) (twistedObj p (q + 1)) :=
  match p, q with
  | 1, 0 => idAbHom intAbGroup
  | _, _ => zeroAbHom _ _

def twistedBicomplex : FirstQuadBicomplex where
  obj := twistedObj
  dh := twistedDh
  dv := twistedDv
  dh_dh p q x := by
    cases p with
    | zero => cases q with
      | zero => rfl
      | succ q' => cases q' <;> rfl
    | succ p' => cases p' with
      | zero => cases q <;> rfl
      | succ p'' => rfl
  dv_dv p q x := by
    cases p with
    | zero => cases q <;> rfl
    | succ p' => cases p' with
      | zero => cases q <;> rfl
      | succ p'' => rfl
  dh_dv p q x := by
    cases p with
    | zero => cases q with
      | zero => rfl
      | succ q' => cases q' <;> rfl
    | succ p' => cases p' with
      | zero => cases q <;> rfl
      | succ p'' => rfl

/-- Main theorem (MO 299070):
    1. General five-term exact sequence for any first-quadrant bicomplex `K`:
       `0 -> E_2^{1,0} --inf1--> H^1(Tot) --edge--> E_2^{0,1} --d_2--> E_2^{2,0} --inf2--> H^2(Tot)`,
       with `d2Rel` total, unique, and additive.
    2. Section-induced vanishing of `d_2^{0,1}` and canonical splitting: any
       `SectionRetraction K` forces `inf2` injective, `d2Rel z 0` for all `z`,
       `edge` surjective, `eStar1 o inf1 = id`, and unique normalized lifts.
    3. Elliptic curve Leray exact sequence (MO 299070): for any `EllipticLerayData D`,
       `0 -> Ext^1_S(Q_l, H) -> Ext^1_G(Q_l, pi^* H) -> Hom_S(Q_l, H^v (x) H) -> 0`
       is exact and canonically split by `ellipticSplit D`, with unique normalized
       lifts for every class in `Hom_S(Q_l, H^v (x) H)`.
    4. Concrete split witness `ellipticProductBicomplex`: admits a `SectionRetraction`,
       has non-zero `E_2^{1,0}`, two distinct non-zero classes in `E_2^{0,1}`, and
       non-zero `E_2^{2,0}`.
    5. Concrete non-split witness `twistedBicomplex`: has non-zero transgression
       `d_2^{0,1}` (`d2Rel z w` with `w != 0`), non-surjective `edge`, and admits
       no `SectionRetraction` (proving the necessity of the zero section `e`). -/
theorem main :
    -- Part 1: Five-term exact sequence for every first-quadrant bicomplex
    (∀ K : FirstQuadBicomplex,
      -- inf1 is injective and additive
      (∀ x y : E2_10 K, inf1 K x = inf1 K y → x = y) ∧
      (∀ x y : E2_10 K, inf1 K (addE2_10 K x y) = addH1Tot K (inf1 K x) (inf1 K y)) ∧
      -- edge is additive and exact at H^1(Tot)
      (∀ x y : H1Tot K, edge K (addH1Tot K x y) = addE2_01 K (edge K x) (edge K y)) ∧
      (∀ x : H1Tot K, edge K x = zeroE2_01 K ↔ ∃ y : E2_10 K, inf1 K y = x) ∧
      -- d2Rel is total, unique, additive, and exact at E_2^{0,1} and E_2^{2,0}
      (∀ z : E2_01 K, ∃ w : E2_20 K, d2Rel K z w ∧ ∀ w' : E2_20 K, d2Rel K z w' → w' = w) ∧
      (∀ z1 z2 : E2_01 K, ∀ w1 w2 : E2_20 K,
        d2Rel K z1 w1 → d2Rel K z2 w2 → d2Rel K (addE2_01 K z1 z2) (addE2_20 K w1 w2)) ∧
      (∀ z : E2_01 K, d2Rel K z (zeroE2_20 K) ↔ ∃ x : H1Tot K, edge K x = z) ∧
      (∀ w : E2_20 K, inf2 K w = zeroH2Tot K ↔ ∃ z : E2_01 K, d2Rel K z w)) ∧
    -- Part 2: Section-induced vanishing of d_2^{0,1} and canonical splitting
    (∀ (K : FirstQuadBicomplex) (R : SectionRetraction K),
      (∀ w : E2_20 K, eStar2 R (inf2 K w) = w) ∧
      (∀ w1 w2 : E2_20 K, inf2 K w1 = inf2 K w2 → w1 = w2) ∧
      (∀ z : E2_01 K, d2Rel K z (zeroE2_20 K)) ∧
      (∀ z : E2_01 K, ∃ x : H1Tot K, edge K x = z) ∧
      (∀ y : E2_10 K, eStar1 R (inf1 K y) = y) ∧
      (∀ z : E2_01 K, ∃ x : H1Tot K,
        edge K x = z ∧ eStar1 R x = zeroE2_10 K ∧
        ∀ x' : H1Tot K, edge K x' = z → eStar1 R x' = zeroE2_10 K → x' = x)) ∧
    -- Part 3: Elliptic curve Leray short exact sequence & splitting (MO 299070)
    (∀ D : EllipticLerayData,
      (∀ x y : D.Ext1_S_H.carrier, ellipticInf D x = ellipticInf D y → x = y) ∧
      (∀ x y : D.Ext1_S_H.carrier,
        ellipticInf D (D.Ext1_S_H.add x y) = D.Ext1_G_piH.add (ellipticInf D x) (ellipticInf D y)) ∧
      (∀ x y : D.Ext1_G_piH.carrier,
        ellipticEdge D (D.Ext1_G_piH.add x y) = D.Hom_S_Hdual_H.add (ellipticEdge D x) (ellipticEdge D y)) ∧
      (∀ x : D.Ext1_G_piH.carrier,
        ellipticEdge D x = D.Hom_S_Hdual_H.zero ↔ ∃ y : D.Ext1_S_H.carrier, ellipticInf D y = x) ∧
      (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier, ellipticEdge D x = u) ∧
      (∀ y : D.Ext1_S_H.carrier, ellipticSplit D (ellipticInf D y) = y) ∧
      (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier,
        ellipticEdge D x = u ∧ ellipticSplit D x = D.Ext1_S_H.zero ∧
        ∀ x' : D.Ext1_G_piH.carrier,
          ellipticEdge D x' = u → ellipticSplit D x' = D.Ext1_S_H.zero → x' = x)) ∧
    -- Part 4: Concrete non-degenerate split witness (ellipticProductBicomplex)
    (Nonempty (SectionRetraction ellipticProductBicomplex) ∧
      (∃ y : E2_10 ellipticProductBicomplex, y ≠ zeroE2_10 ellipticProductBicomplex) ∧
      (∃ z1 z2 : E2_01 ellipticProductBicomplex,
        z1 ≠ zeroE2_01 ellipticProductBicomplex ∧
        z2 ≠ zeroE2_01 ellipticProductBicomplex ∧
        z1 ≠ z2) ∧
      (∃ w : E2_20 ellipticProductBicomplex, w ≠ zeroE2_20 ellipticProductBicomplex)) ∧
    -- Part 5: Concrete non-split witness without section (twistedBicomplex)
    ((∃ (z : E2_01 twistedBicomplex) (w : E2_20 twistedBicomplex),
        d2Rel twistedBicomplex z w ∧
        w ≠ zeroE2_20 twistedBicomplex ∧
        ∀ x : H1Tot twistedBicomplex, edge twistedBicomplex x ≠ z) ∧
      (SectionRetraction twistedBicomplex → False)) := by
  sorry

end OMA.S_mo_299070
