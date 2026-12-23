import Mathlib.Init

/-!
# Picard-Brauer exact sequence for symmetric monoidal infinity-categories (mo-171757)

First-principles formalization of the Picard-Brauer long exact sequence induced by
a symmetric monoidal functor `F : A -> B` without assuming coequalisers.

In the infinity-categorical setting, the Brauer space / 2-truncated Picard-Brauer
spectrum `br(A)` (modeled via Dold-Kan as a 3-term chain complex of abelian groups
`A_2 -> A_1 -> A_0`) encodes:
- `pi_2(br(A)) = H_2(A) = U(A)` (group of units / automorphisms of the monoidal unit),
- `pi_1(br(A)) = H_1(A) = Pic(A)` (Picard group of invertible objects),
- `pi_0(br(A)) = H_0(A) = Br(A)` (Brauer group of invertible module categories).

For any morphism `f : br(A) -> br(B)`, taking the homotopy fiber `Fib(f)` produces:
1. A canonical 9-term long exact sequence (unifying both Vitale 5-term exact
   sequences without any coequaliser hypothesis):
   `0 -> RelU(f) -> U(A) -> U(B) -> Pic(f) -> Pic(A) -> Pic(B) -> Br(f) -> Br(A) -> Br(B)`.
2. Naturality of the connecting homomorphisms `U(B) -> Pic(f)` and `Pic(B) -> Br(f)`
   for every commutative square of spectrum morphisms.
3. A concrete non-degenerate realization `witnessMor : witnessA -> witnessB`
   with `U(A) = Z`, `U(B) = Z`, `Pic(A) = 0`, `Pic(B) = Z`, `Br(A) = Z/2Z`,
   `Br(B) = Z`, where both connecting homomorphisms are strictly nonzero,
   `connUPic(1)` has exact order 2 in `Pic(f)`, and `forgetBr` hits the nonzero
   Brauer class `[1]` in `Br(A)`.
-/

namespace OMA.S_mo_171757

/-- First-principles abelian group structure. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (A.neg a) = B.neg (toFun a)

/-- 2-truncated Picard-Brauer spectrum (Dold-Kan 3-term chain complex `deg2 -> deg1 -> deg0`),
    encoding units (`H_2`), Picard (`H_1`), and Brauer (`H_0`) groups. -/
structure PicardBrauerSpectrum where
  deg2 : AbGrp
  deg1 : AbGrp
  deg0 : AbGrp
  d2 : AbHom deg2 deg1
  d1 : AbHom deg1 deg0
  d1_comp_d2 : ∀ x, d1.toFun (d2.toFun x) = deg0.zero

/-- Morphism of 2-truncated Picard-Brauer spectra (induced by a symmetric monoidal functor). -/
structure SpectrumMor (A B : PicardBrauerSpectrum) where
  f2 : AbHom A.deg2 B.deg2
  f1 : AbHom A.deg1 B.deg1
  f0 : AbHom A.deg0 B.deg0
  comm2 : ∀ x, f1.toFun (A.d2.toFun x) = B.d2.toFun (f2.toFun x)
  comm1 : ∀ y, f0.toFun (A.d1.toFun y) = B.d1.toFun (f1.toFun y)

/-- Carrier of the unit group `U(A) = H_2(A) = ker(d2)`. -/
def UnitCarrier (A : PicardBrauerSpectrum) : Type :=
  { x : A.deg2.carrier // A.d2.toFun x = A.deg1.zero }

/-- 1-cycles representing elements of `Pic(A)`. -/
def PicCycle (A : PicardBrauerSpectrum) : Type :=
  { y : A.deg1.carrier // A.d1.toFun y = A.deg0.zero }

/-- Coboundary equivalence relation on `PicCycle A`. -/
def PicRel (A : PicardBrauerSpectrum) (u v : PicCycle A) : Prop :=
  ∃ x : A.deg2.carrier, A.deg1.add u.1 (A.deg1.neg v.1) = A.d2.toFun x

/-- Carrier of the Picard group `Pic(A) = H_1(A)`. -/
def PicCarrier (A : PicardBrauerSpectrum) : Type :=
  Quot (PicRel A)

/-- Coboundary equivalence relation on `A.deg0` defining `Br(A)`. -/
def BrRel (A : PicardBrauerSpectrum) (u v : A.deg0.carrier) : Prop :=
  ∃ y : A.deg1.carrier, A.deg0.add u (A.deg0.neg v) = A.d1.toFun y

/-- Carrier of the Brauer group `Br(A) = H_0(A)`. -/
def BrCarrier (A : PicardBrauerSpectrum) : Type :=
  Quot (BrRel A)

/-- Carrier of the relative unit group `RelU(f) = H_2(Fib(f))`. -/
def RelUnitCarrier {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : Type :=
  { x : A.deg2.carrier // A.d2.toFun x = A.deg1.zero ∧ f.f2.toFun x = B.deg2.zero }

/-- 1-cycles of the homotopy fiber `Fib(f)` representing `Pic(f)`. -/
def RelPicCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : Type :=
  { p : A.deg1.carrier × B.deg2.carrier //
      A.d1.toFun p.1 = A.deg0.zero ∧
      B.deg1.add (f.f1.toFun p.1) (B.d2.toFun p.2) = B.deg1.zero }

/-- Coboundary equivalence relation on `RelPicCycle f`. -/
def RelPicRel {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p q : RelPicCycle f) : Prop :=
  ∃ a2 : A.deg2.carrier,
    A.deg1.add p.1.1 (A.deg1.neg q.1.1) = A.d2.toFun a2 ∧
    B.deg2.add p.1.2 (B.deg2.neg q.1.2) = B.deg2.neg (f.f2.toFun a2)

/-- Carrier of the relative Picard group `Pic(f) = H_1(Fib(f))`. -/
def RelPicCarrier {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : Type :=
  Quot (RelPicRel f)

/-- 0-cycles of the homotopy fiber `Fib(f)` representing `Br(f)`. -/
def RelBrCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : Type :=
  { p : A.deg0.carrier × B.deg1.carrier //
      B.deg0.add (f.f0.toFun p.1) (B.deg0.neg (B.d1.toFun p.2)) = B.deg0.zero }

/-- Coboundary equivalence relation on `RelBrCycle f`. -/
def RelBrRel {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p q : RelBrCycle f) : Prop :=
  ∃ (a1 : A.deg1.carrier) (b2 : B.deg2.carrier),
    A.deg0.add p.1.1 (A.deg0.neg q.1.1) = A.d1.toFun a1 ∧
    B.deg1.add p.1.2 (B.deg1.neg q.1.2) = B.deg1.add (f.f1.toFun a1) (B.d2.toFun b2)

/-- Carrier of the relative Brauer group `Br(f) = H_0(Fib(f))`. -/
def RelBrCarrier {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : Type :=
  Quot (RelBrRel f)

/-- Canonical `RelPicCycle` attached to a unit `y \in U(B)` under the connecting map. -/
def connUPicCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (y : UnitCarrier B) : RelPicCycle f :=
  ⟨(A.deg1.zero, y.1), ⟨A.d1.map_zero, by
    rw [f.f1.map_zero, y.2, B.deg1.zero_add]⟩⟩

/-- Canonical `PicCycle B` obtained by pushing forward a `PicCycle A` along `f`. -/
def pushPicCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p : PicCycle A) : PicCycle B :=
  ⟨f.f1.toFun p.1, by rw [← f.comm1, p.2, f.f0.map_zero]⟩

/-- Canonical `RelBrCycle` attached to a `PicCycle B` under the connecting map. -/
def connPicBrCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (q : PicCycle B) : RelBrCycle f :=
  ⟨(A.deg0.zero, q.1), by
    have hneg : B.deg0.neg B.deg0.zero = B.deg0.zero := by
      have h := B.deg0.add_left_neg B.deg0.zero
      rw [B.deg0.add_zero] at h
      exact h
    rw [f.f0.map_zero, q.2, hneg, B.deg0.zero_add]⟩

/-- Exactness at the middle object `Y`: `ker(h) = im(g)`. -/
def IsExactAt {X Y Z : AbGrp} (g : AbHom X Y) (h : AbHom Y Z) : Prop :=
  ∀ y : Y.carrier, h.toFun y = Z.zero ↔ ∃ x : X.carrier, g.toFun x = y

/-- Injectivity of an abelian group homomorphism (`ker(g) = {0}`). -/
def IsInjective {X Y : AbGrp} (g : AbHom X Y) : Prop :=
  ∀ x : X.carrier, g.toFun x = Y.zero → x = X.zero

/-- Complete 9-term Picard-Brauer long exact sequence associated to `f : A -> B`,
    with all nine abelian groups anchored to their canonical carriers and all eight
    homomorphisms anchored to their canonical formulas on representatives. -/
structure PicardBrauerSequence {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) where
  gRelU : AbGrp
  gUA : AbGrp
  gUB : AbGrp
  gRelPic : AbGrp
  gPicA : AbGrp
  gPicB : AbGrp
  gRelBr : AbGrp
  gBrA : AbGrp
  gBrB : AbGrp
  hcRelU : gRelU.carrier = RelUnitCarrier f
  hcUA : gUA.carrier = UnitCarrier A
  hcUB : gUB.carrier = UnitCarrier B
  hcRelPic : gRelPic.carrier = RelPicCarrier f
  hcPicA : gPicA.carrier = PicCarrier A
  hcPicB : gPicB.carrier = PicCarrier B
  hcRelBr : gRelBr.carrier = RelBrCarrier f
  hcBrA : gBrA.carrier = BrCarrier A
  hcBrB : gBrB.carrier = BrCarrier B
  iRelU : AbHom gRelU gUA
  mapU : AbHom gUA gUB
  connUPic : AbHom gUB gRelPic
  forgetPic : AbHom gRelPic gPicA
  mapPic : AbHom gPicA gPicB
  connPicBr : AbHom gPicB gRelBr
  forgetBr : AbHom gRelBr gBrA
  mapBr : AbHom gBrA gBrB
  add_UB_val : ∀ x y : UnitCarrier B,
    (Eq.rec (motive := fun T _ => T)
      (gUB.add (Eq.rec (motive := fun T _ => T) x hcUB.symm)
               (Eq.rec (motive := fun T _ => T) y hcUB.symm)) hcUB).1 = B.deg2.add x.1 y.1
  zero_RelPic : Eq.rec (motive := fun T _ => T) gRelPic.zero hcRelPic =
    Quot.mk (RelPicRel f) ⟨(A.deg1.zero, B.deg2.zero),
      ⟨A.d1.map_zero, by rw [f.f1.map_zero, B.d2.map_zero, B.deg1.zero_add]⟩⟩
  zero_RelBr : Eq.rec (motive := fun T _ => T) gRelBr.zero hcRelBr =
    Quot.mk (RelBrRel f) ⟨(A.deg0.zero, B.deg1.zero), by
      have hneg : B.deg0.neg B.deg0.zero = B.deg0.zero := by
        have h := B.deg0.add_left_neg B.deg0.zero
        rw [B.deg0.add_zero] at h
        exact h
      rw [f.f0.map_zero, B.d1.map_zero, hneg, B.deg0.zero_add]⟩
  zero_BrA : Eq.rec (motive := fun T _ => T) gBrA.zero hcBrA =
    Quot.mk (BrRel A) A.deg0.zero
  iRelU_val : ∀ x : RelUnitCarrier f,
    (Eq.rec (motive := fun T _ => T)
      (iRelU.toFun (Eq.rec (motive := fun T _ => T) x hcRelU.symm)) hcUA).1 = x.1
  mapU_val : ∀ x : UnitCarrier A,
    (Eq.rec (motive := fun T _ => T)
      (mapU.toFun (Eq.rec (motive := fun T _ => T) x hcUA.symm)) hcUB).1 = f.f2.toFun x.1
  connUPic_val : ∀ y : UnitCarrier B,
    Eq.rec (motive := fun T _ => T)
      (connUPic.toFun (Eq.rec (motive := fun T _ => T) y hcUB.symm)) hcRelPic =
      Quot.mk (RelPicRel f) (connUPicCycle f y)
  forgetPic_val : ∀ p : RelPicCycle f,
    Eq.rec (motive := fun T _ => T)
      (forgetPic.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (RelPicRel f) p) hcRelPic.symm)) hcPicA =
      Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩
  mapPic_val : ∀ p : PicCycle A,
    Eq.rec (motive := fun T _ => T)
      (mapPic.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel A) p) hcPicA.symm)) hcPicB =
      Quot.mk (PicRel B) (pushPicCycle f p)
  connPicBr_val : ∀ q : PicCycle B,
    Eq.rec (motive := fun T _ => T)
      (connPicBr.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel B) q) hcPicB.symm)) hcRelBr =
      Quot.mk (RelBrRel f) (connPicBrCycle f q)
  forgetBr_val : ∀ p : RelBrCycle f,
    Eq.rec (motive := fun T _ => T)
      (forgetBr.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (RelBrRel f) p) hcRelBr.symm)) hcBrA =
      Quot.mk (BrRel A) p.1.1
  mapBr_val : ∀ a : A.deg0.carrier,
    Eq.rec (motive := fun T _ => T)
      (mapBr.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (BrRel A) a) hcBrA.symm)) hcBrB =
      Quot.mk (BrRel B) (f.f0.toFun a)
  exact_RelU : IsInjective iRelU
  exact_UA : IsExactAt iRelU mapU
  exact_UB : IsExactAt mapU connUPic
  exact_RelPic : IsExactAt connUPic forgetPic
  exact_PicA : IsExactAt forgetPic mapPic
  exact_PicB : IsExactAt mapPic connPicBr
  exact_RelBr : IsExactAt connPicBr forgetBr
  exact_BrA : IsExactAt forgetBr mapBr

/-- Commutative square of 2-truncated Picard-Brauer spectrum morphisms. -/
structure SpectrumSquare {A B A' B' : PicardBrauerSpectrum}
    (f : SpectrumMor A B) (f' : SpectrumMor A' B') where
  alpha : SpectrumMor A A'
  beta : SpectrumMor B B'
  sq2 : ∀ x, beta.f2.toFun (f.f2.toFun x) = f'.f2.toFun (alpha.f2.toFun x)
  sq1 : ∀ y, beta.f1.toFun (f.f1.toFun y) = f'.f1.toFun (alpha.f1.toFun y)
  sq0 : ∀ z, beta.f0.toFun (f.f0.toFun z) = f'.f0.toFun (alpha.f0.toFun z)

/-- Pushforward of a `RelPicCycle` along a commutative square of spectrum morphisms. -/
def sqRelPicCycle {A B A' B' : PicardBrauerSpectrum}
    {f : SpectrumMor A B} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f') (p : RelPicCycle f) : RelPicCycle f' :=
  ⟨(sq.alpha.f1.toFun p.1.1, sq.beta.f2.toFun p.1.2),
    ⟨by rw [← sq.alpha.comm1, p.2.1, sq.alpha.f0.map_zero],
     by rw [← sq.sq1, ← sq.beta.comm2, ← sq.beta.f1.map_add, p.2.2, sq.beta.f1.map_zero]⟩⟩

/-- Pushforward of a `RelBrCycle` along a commutative square of spectrum morphisms. -/
def sqRelBrCycle {A B A' B' : PicardBrauerSpectrum}
    {f : SpectrumMor A B} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f') (p : RelBrCycle f) : RelBrCycle f' :=
  ⟨(sq.alpha.f0.toFun p.1.1, sq.beta.f1.toFun p.1.2),
    by rw [← sq.sq0, ← sq.beta.comm1, ← sq.beta.f0.map_neg, ← sq.beta.f0.map_add,
         p.2, sq.beta.f0.map_zero]⟩

/-- Additive group of integers `\mathbb{Z}`. -/
def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- Zero endomorphism on `\mathbb{Z}`. -/
def intZeroHom : AbHom intAbGrp intAbGrp where
  toFun := fun (_ : Int) => (0 : Int)
  map_zero := rfl
  map_add := fun (_ _ : Int) => rfl
  map_neg := fun (_ : Int) => rfl

/-- Multiplication by 2 endomorphism on `\mathbb{Z}`. -/
def intMul2Hom : AbHom intAbGrp intAbGrp where
  toFun := fun (x : Int) => x + x
  map_zero := rfl
  map_add := fun (a b : Int) => by
    show (a + b) + (a + b) = (a + a) + (b + b)
    omega
  map_neg := fun (a : Int) => by
    show (-a) + (-a) = -(a + a)
    omega

/-- Concrete witness spectrum `A`: `Z --0--> Z --x2--> Z`
    (`U(A) = Z`, `Pic(A) = 0`, `Br(A) = Z/2Z`). -/
def witnessA : PicardBrauerSpectrum where
  deg2 := intAbGrp
  deg1 := intAbGrp
  deg0 := intAbGrp
  d2 := intZeroHom
  d1 := intMul2Hom
  d1_comp_d2 := fun _ => rfl

/-- Concrete witness spectrum `B`: `Z --0--> Z --0--> Z`
    (`U(B) = Z`, `Pic(B) = Z`, `Br(B) = Z`). -/
def witnessB : PicardBrauerSpectrum where
  deg2 := intAbGrp
  deg1 := intAbGrp
  deg0 := intAbGrp
  d2 := intZeroHom
  d1 := intZeroHom
  d1_comp_d2 := fun _ => rfl

/-- Concrete non-degenerate spectrum morphism `witnessMor : witnessA -> witnessB`
    with `f2 = x2`, `f1 = x2`, `f0 = 0`. -/
def witnessMor : SpectrumMor witnessA witnessB where
  f2 := intMul2Hom
  f1 := intMul2Hom
  f0 := intZeroHom
  comm2 := fun _ => rfl
  comm1 := fun _ => rfl

/--
Main theorem for mo-171757:
Picard-Brauer long exact sequence for 2-truncated Brauer spectra (symmetric monoidal
infinity-categories without coequaliser hypotheses).

1. Existence: Every morphism `f : A -> B` of 2-truncated Picard-Brauer spectra
   induces a canonical 9-term Picard-Brauer long exact sequence
   `0 -> RelU(f) -> U(A) -> U(B) -> Pic(f) -> Pic(A) -> Pic(B) -> Br(f) -> Br(A) -> Br(B)`.
2. Naturality: Every commutative square `sq` of spectrum morphisms induces
   homomorphisms `relPicMap : RelPicCarrier f -> RelPicCarrier f'` and
   `relBrMap : RelBrCarrier f -> RelBrCarrier f'` (acting on representatives by
   `sqRelPicCycle` and `sqRelBrCycle`) making both connecting-homomorphism squares
   strictly commute.
3. Non-degeneracy: For every `PicardBrauerSequence witnessMor`:
   - `connUPic(1)` is strictly nonzero in `Pic(witnessMor)` and has exact order 2;
   - `connPicBr([1])` is strictly nonzero in `Br(witnessMor)`;
   - `forgetBr` hits the nonzero Brauer class `[1]` in `Br(witnessA) = Z/2Z`.
-/
theorem main :
    (∀ (A B : PicardBrauerSpectrum) (f : SpectrumMor A B),
      Nonempty (PicardBrauerSequence f)) ∧
    (∀ (A B A' B' : PicardBrauerSpectrum)
      (f : SpectrumMor A B) (f' : SpectrumMor A' B')
      (sq : SpectrumSquare f f')
      (s : PicardBrauerSequence f) (s' : PicardBrauerSequence f'),
      ∃ (relPicMap : RelPicCarrier f → RelPicCarrier f')
        (relBrMap : RelBrCarrier f → RelBrCarrier f'),
        (∀ p : RelPicCycle f, relPicMap (Quot.mk (RelPicRel f) p) =
          Quot.mk (RelPicRel f') (sqRelPicCycle sq p)) ∧
        (∀ p : RelBrCycle f, relBrMap (Quot.mk (RelBrRel f) p) =
          Quot.mk (RelBrRel f') (sqRelBrCycle sq p)) ∧
        (∀ y : UnitCarrier B,
          relPicMap (Eq.rec (motive := fun T _ => T)
            (s.connUPic.toFun (Eq.rec (motive := fun T _ => T) y s.hcUB.symm)) s.hcRelPic) =
          Eq.rec (motive := fun T _ => T)
            (s'.connUPic.toFun (Eq.rec (motive := fun T _ => T)
              ⟨sq.beta.f2.toFun y.1, by rw [← sq.beta.comm2, y.2, sq.beta.f1.map_zero]⟩
              s'.hcUB.symm)) s'.hcRelPic) ∧
        (∀ q : PicCycle B,
          relBrMap (Eq.rec (motive := fun T _ => T)
            (s.connPicBr.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel B) q) s.hcPicB.symm)) s.hcRelBr) =
          Eq.rec (motive := fun T _ => T)
            (s'.connPicBr.toFun (Eq.rec (motive := fun T _ => T)
              (Quot.mk (PicRel B') (pushPicCycle sq.beta q)) s'.hcPicB.symm)) s'.hcRelBr)) ∧
    (∀ (s : PicardBrauerSequence witnessMor),
      let u1 : s.gUB.carrier := Eq.rec (motive := fun T _ => T) (⟨(1 : Int), rfl⟩ : UnitCarrier witnessB) s.hcUB.symm
      let p1 : s.gPicB.carrier := Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel witnessB) ⟨(1 : Int), rfl⟩) s.hcPicB.symm
      s.connUPic.toFun u1 ≠ s.gRelPic.zero ∧
      s.gRelPic.add (s.connUPic.toFun u1) (s.connUPic.toFun u1) = s.gRelPic.zero ∧
      s.connPicBr.toFun p1 ≠ s.gRelBr.zero ∧
      ∃ r : s.gRelBr.carrier,
        Eq.rec (motive := fun T _ => T) (s.forgetBr.toFun r) s.hcBrA = Quot.mk (BrRel witnessA) (1 : Int) ∧
        Quot.mk (BrRel witnessA) (1 : Int) ≠ Eq.rec (motive := fun T _ => T) s.gBrA.zero s.hcBrA) := by
  sorry

end OMA.S_mo_171757
