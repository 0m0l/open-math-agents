import Mathlib

/-!
Source: https://mathoverflow.net/questions/432216

Let (X) be a smooth separated rigid analytic variety over (\mathbb Q_p),
(\mathcal F) a coherent sheaf, and (U) an open subvariety admissibly covered
by increasing opens (U_n). Put (Z=X\setminus U) and (Z_n=X\setminus U_n).
The question asks whether the surjection in Schneider–Stuhler, §2 Proposition 4,
composed with projection to (H^q_{Z_n}(X,\mathcal F)), is the map induced by
(Z\subseteq Z_n).

The statement works with sections of an injective resolution on (X,U,U_n).
The restrictions to these opens, the gluing and uniqueness for the admissible
cover, and surjectivity of restriction from (X) to (U) are the data used in
the proof of Proposition 4. This gives the same comparison for any site with
these section data, without a choice of geometric presentation of the opens.
The support complexes are the kernels of restriction from (X).

For a countable tower the two-column Roos model for derived inverse limit uses
the map `Δ = 1 - shift` between two copies of the product complex.
The comparison from the first spectral sequence is induced by the inclusion
of the support complex into the total complex. The edge of the second spectral
sequence is obtained by projection to column zero on cohomology, followed by
the identification of product cohomology with the product of cohomologies.
Its target inside this product is the kernel of `Δ` on cohomology.
We assert that this edge after comparison is surjective onto that kernel and
has the stated components. Both the tower and the cochain degrees start at
zero. The shifted column is zero in total degree zero.
-/

namespace OMA.S_mo_432216

universe u

structure Complex where
  obj : ℕ → Type u
  [group : ∀ q, AddCommGroup (obj q)]
  d : ∀ q, obj q →+ obj (q + 1)
  square : ∀ q x, d (q + 1) (d q x) = 0

instance (C : Complex.{u}) (q : ℕ) : AddCommGroup (C.obj q) := C.group q

structure CochainMap (C D : Complex.{u}) where
  f : ∀ q, C.obj q →+ D.obj q
  comm : ∀ q x, f (q + 1) (C.d q x) = D.d q (f q x)

abbrev Cycles (C : Complex.{u}) (q : ℕ) := (C.d q).ker

def Boundaries (C : Complex.{u}) : (q : ℕ) → AddSubgroup (Cycles C q)
  | 0 => ⊥
  | q + 1 => (C.d q).range.comap (Cycles C (q + 1)).subtype

abbrev H (C : Complex.{u}) (q : ℕ) := Cycles C q ⧸ Boundaries C q

def cyclesMap {C D : Complex.{u}} (f : CochainMap C D) (q : ℕ) :
    Cycles C q →+ Cycles D q where
  toFun x := ⟨f.f q x, by
    change D.d q (f.f q x) = 0
    rw [← f.comm, show C.d q x = 0 from x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

def Hmap {C D : Complex.{u}} (f : CochainMap C D) (q : ℕ) : H C q →+ H D q :=
  QuotientAddGroup.map (Boundaries C q) (Boundaries D q) (cyclesMap f q) (by
    cases q with
    | zero => exact bot_le
    | succ q =>
      rintro z ⟨x, hx⟩
      exact ⟨f.f q x, by
        change D.d q (f.f q x) = f.f (q + 1) z.1
        rw [← f.comm]
        exact congrArg (f.f (q + 1)) hx⟩)

def kerComplex {C D : Complex.{u}} (f : CochainMap C D) : Complex.{u} where
  obj q := (f.f q).ker
  d q :=
    { toFun := fun x => ⟨C.d q x, by
        change f.f (q + 1) (C.d q x) = 0
        rw [f.comm, show f.f q x = 0 from x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  square q x := Subtype.ext (C.square q x)

def kerInclusion {C D D' : Complex.{u}} (f : CochainMap C D) (f' : CochainMap C D')
    (h : ∀ q x, f.f q x = 0 → f'.f q x = 0) :
    CochainMap (kerComplex f) (kerComplex f') where
  f q :=
    { toFun := fun x => ⟨x.1, h q x.1 x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ := rfl

/-- Section complexes on the ambient variety, the union, and the covering opens. -/
structure Sections where
  X : Complex.{u}
  U : Complex.{u}
  opens : ℕ → Complex.{u}
  restrictU : CochainMap X U
  restrictStage : ∀ n, CochainMap U (opens n)
  step : ∀ n, CochainMap (opens (n + 1)) (opens n)
  step_res : ∀ n q x, (step n).f q ((restrictStage (n + 1)).f q x) = (restrictStage n).f q x
  glue : ∀ q (x : ∀ n, (opens n).obj q),
    (∀ n, (step n).f q (x (n + 1)) = x n) →
    ∃! a : U.obj q, ∀ n, (restrictStage n).f q a = x n
  liftSection : ∀ q, Function.Surjective (restrictU.f q)

namespace Sections

variable (S : Sections.{u})

def restriction (n : ℕ) : CochainMap S.X (S.opens n) where
  f q := ((S.restrictStage n).f q).comp (S.restrictU.f q)
  comm q x := by
    change (S.restrictStage n).f (q + 1) (S.restrictU.f (q + 1) (S.X.d q x)) =
      (S.opens n).d q ((S.restrictStage n).f q (S.restrictU.f q x))
    rw [S.restrictU.comm, (S.restrictStage n).comm]

abbrev support := kerComplex S.restrictU

abbrev stage (n : ℕ) := kerComplex (S.restriction n)

def toStage (n : ℕ) : CochainMap S.support (S.stage n) :=
  kerInclusion S.restrictU (S.restriction n) (fun q x h => by
    change (S.restrictStage n).f q (S.restrictU.f q x) = 0
    rw [h, map_zero])

def transition (n : ℕ) : CochainMap (S.stage (n + 1)) (S.stage n) :=
  kerInclusion (S.restriction (n + 1)) (S.restriction n) (fun q x h => by
    change (S.restrictStage n).f q (S.restrictU.f q x) = 0
    rw [← S.step_res n, show (S.restrictStage (n + 1)).f q (S.restrictU.f q x) = 0 from h,
      map_zero])

def product : Complex.{u} where
  obj q := ∀ n, (S.stage n).obj q
  d q := AddMonoidHom.pi fun n => ((S.stage n).d q).comp (Pi.evalAddMonoidHom _ n)
  square q x := funext fun n => (S.stage n).square q (x n)

def evaluation (n : ℕ) : CochainMap S.product (S.stage n) where
  f _ := Pi.evalAddMonoidHom _ n
  comm _ _ := rfl

def delta (q : ℕ) : S.product.obj q →+ S.product.obj q :=
  AddMonoidHom.id _ - AddMonoidHom.pi
    (fun n => ((S.transition n).f q).comp (Pi.evalAddMonoidHom _ (n + 1)))

end Sections

def Previous (C : Complex.{u}) : ℕ → Type u
  | 0 => PUnit
  | q + 1 => C.obj q

instance (C : Complex.{u}) (q : ℕ) : AddCommGroup (Previous C q) :=
  match q with
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | q + 1 => C.group q

def prevDiff (C : Complex.{u}) : ∀ q, Previous C q →+ C.obj q
  | 0 => 0
  | q + 1 => C.d q

namespace Sections

variable (S : Sections.{u})

def totalD (q : ℕ) :
    S.product.obj q × Previous S.product q →+
      S.product.obj (q + 1) × Previous S.product (q + 1) :=
  ((S.product.d q).comp (AddMonoidHom.fst _ _)).prod
    ((S.delta q).comp (AddMonoidHom.fst _ _) -
      (prevDiff S.product q).comp (AddMonoidHom.snd _ _))

def total : Complex.{u} where
  obj q := S.product.obj q × Previous S.product q
  d := S.totalD
  square q x := by
    apply Prod.ext
    · exact S.product.square q x.1
    · change S.delta (q + 1) (S.product.d q x.1) -
        S.product.d q (S.delta q x.1 - prevDiff S.product q x.2) = 0
      have h : S.product.d q (prevDiff S.product q x.2) = 0 := by
        cases q with
        | zero => exact map_zero _
        | succ q => exact S.product.square q x.2
      have hcomm : S.delta (q + 1) (S.product.d q x.1) =
          S.product.d q (S.delta q x.1) := by
        funext n
        change (S.stage n).d q (x.1 n) -
          (S.transition n).f (q + 1) ((S.stage (n + 1)).d q (x.1 (n + 1))) =
            (S.stage n).d q (x.1 n - (S.transition n).f q (x.1 (n + 1)))
        rw [map_sub, (S.transition n).comm]
      rw [hcomm, map_sub, h, sub_zero, sub_self]

def augmentation : CochainMap S.support S.total where
  f q :=
    (AddMonoidHom.pi (fun n => (S.toStage n).f q)).prod 0
  comm q x := by
    apply Prod.ext
    · rfl
    · change 0 = S.delta q (fun n => (S.toStage n).f q x) - prevDiff S.product q 0
      rw [map_zero, sub_zero]
      funext n
      change 0 = (S.toStage n).f q x - (S.transition n).f q ((S.toStage (n + 1)).f q x)
      exact (sub_self _).symm

def zeroColumn : CochainMap S.total S.product where
  f _ := AddMonoidHom.fst _ _
  comm _ _ := rfl

/-- The spectral-sequence edge into the product, before restricting to the limit. -/
def edge (q : ℕ) : H S.total q →+ (∀ n, H (S.stage n) q) :=
  (AddMonoidHom.pi fun n => Hmap (S.evaluation n) q).comp (Hmap S.zeroColumn q)

def cohomologyDelta (q : ℕ) : (∀ n, H (S.stage n) q) →+ (∀ n, H (S.stage n) q) :=
  AddMonoidHom.id _ - AddMonoidHom.pi
    (fun n => (Hmap (S.transition n) q).comp (Pi.evalAddMonoidHom _ (n + 1)))

abbrev LimitH (q : ℕ) := (S.cohomologyDelta q).ker

end Sections

theorem main :
    ∀ (S : Sections.{u}) (q : ℕ),
      Function.Bijective (Hmap S.augmentation q) ∧
      ∃ g : H S.support q →+ S.LimitH q,
        (S.cohomologyDelta q).ker.subtype.comp g =
          (S.edge q).comp (Hmap S.augmentation q) ∧
        Function.Surjective g ∧
        ∀ n, (Pi.evalAddMonoidHom _ n).comp ((S.cohomologyDelta q).ker.subtype.comp g) =
          Hmap (S.toStage n) q := by
  sorry

end OMA.S_mo_432216
