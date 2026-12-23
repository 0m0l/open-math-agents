import OMAStatements.S_mo_431009
import Mathlib.Tactic

namespace OMA.W31_431009
open OMA.S_mo_431009

section
variable {Obj : Type} {B : BicatOn Obj}

abbrev Iso2 (B : BicatOn Obj) {X Y : Obj} (f g : B.Hom X Y) :=
  TwoIso B.TwoMor B.id₂ B.vcomp f g

theorem epiC {X Y : Obj} {f g h : B.Hom X Y} (φ : Iso2 B f g)
    {x y : B.TwoMor g h} (hxy : B.vcomp x φ.to = B.vcomp y φ.to) : x = y := by
  have h1 : B.vcomp (B.vcomp x φ.to) φ.inv = B.vcomp (B.vcomp y φ.to) φ.inv := by rw [hxy]
  rwa [B.vcomp_assoc, B.vcomp_assoc, φ.to_inv, B.vcomp_id_right, B.vcomp_id_right] at h1

theorem monoC {X Y : Obj} {f g h : B.Hom X Y} (φ : Iso2 B g h)
    {x y : B.TwoMor f g} (hxy : B.vcomp φ.to x = B.vcomp φ.to y) : x = y := by
  have h1 : B.vcomp φ.inv (B.vcomp φ.to x) = B.vcomp φ.inv (B.vcomp φ.to y) := by rw [hxy]
  rwa [← B.vcomp_assoc, ← B.vcomp_assoc, φ.inv_to, B.vcomp_id_left, B.vcomp_id_left] at h1

theorem hcL {X Y Z : Obj} {g g' g'' : B.Hom Y Z} (β₂ : B.TwoMor g' g'') (β₁ : B.TwoMor g g')
    (f : B.Hom X Y) :
    B.hcomp₂ (B.vcomp β₂ β₁) (B.id₂ f) =
      B.vcomp (B.hcomp₂ β₂ (B.id₂ f)) (B.hcomp₂ β₁ (B.id₂ f)) := by
  rw [← B.interchange, B.vcomp_id_left]

theorem hcR {X Y Z : Obj} (g : B.Hom Y Z) {f f' f'' : B.Hom X Y} (α₂ : B.TwoMor f' f'')
    (α₁ : B.TwoMor f f') :
    B.hcomp₂ (B.id₂ g) (B.vcomp α₂ α₁) =
      B.vcomp (B.hcomp₂ (B.id₂ g) α₂) (B.hcomp₂ (B.id₂ g) α₁) := by
  rw [← B.interchange, B.vcomp_id_left]

def whR {X Y Z : Obj} {g g' : B.Hom Y Z} (φ : Iso2 B g g') (f : B.Hom X Y) :
    Iso2 B (B.hcomp g f) (B.hcomp g' f) :=
  ⟨B.hcomp₂ φ.to (B.id₂ f), B.hcomp₂ φ.inv (B.id₂ f),
   by rw [← hcL, φ.to_inv, B.hcomp₂_id], by rw [← hcL, φ.inv_to, B.hcomp₂_id]⟩

def whL {X Y Z : Obj} (g : B.Hom Y Z) {f f' : B.Hom X Y} (φ : Iso2 B f f') :
    Iso2 B (B.hcomp g f) (B.hcomp g f') :=
  ⟨B.hcomp₂ (B.id₂ g) φ.to, B.hcomp₂ (B.id₂ g) φ.inv,
   by rw [← hcR, φ.to_inv, B.hcomp₂_id], by rw [← hcR, φ.inv_to, B.hcomp₂_id]⟩

def isoTrans {X Y : Obj} {f g h : B.Hom X Y} (φ : Iso2 B f g) (ψ : Iso2 B g h) :
    Iso2 B f h :=
  ⟨B.vcomp ψ.to φ.to, B.vcomp φ.inv ψ.inv,
   by rw [B.vcomp_assoc, ← B.vcomp_assoc φ.to, φ.to_inv, B.vcomp_id_left, ψ.to_inv],
   by rw [B.vcomp_assoc, ← B.vcomp_assoc ψ.inv, ψ.inv_to, B.vcomp_id_left, φ.inv_to]⟩

def isoSymm {X Y : Obj} {f g : B.Hom X Y} (φ : Iso2 B f g) : Iso2 B g f :=
  ⟨φ.inv, φ.to, φ.inv_to, φ.to_inv⟩

theorem faithL {A : Obj} (U : AltUnit B A) {X : Obj} {f g : B.Hom X A} {x y : B.TwoMor f g}
    (h : B.hcomp₂ (B.id₂ U.e) x = B.hcomp₂ (B.id₂ U.e) y) : x = y := by
  apply epiC (U.lunit' f)
  rw [← U.lunit'_nat, ← U.lunit'_nat, h]

theorem faithR {A : Obj} (U : AltUnit B A) {Y : Obj} {f g : B.Hom A Y} {x y : B.TwoMor f g}
    (h : B.hcomp₂ x (B.id₂ U.e) = B.hcomp₂ y (B.id₂ U.e)) : x = y := by
  apply epiC (U.runit' f)
  rw [← U.runit'_nat, ← U.runit'_nat, h]

theorem K1 {A : Obj} (U : AltUnit B A) {X Z : Obj} (g : B.Hom Z A) (f : B.Hom X Z) :
    B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to =
      B.hcomp₂ (U.lunit' g).to (B.id₂ f) := by
  apply faithL U
  apply epiC (B.assoc U.e (B.hcomp U.e g) f)
  apply epiC (whR (B.assoc U.e U.e g) f)
  show B.vcomp (B.vcomp (B.hcomp₂ (B.id₂ U.e)
      (B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to))
      (B.assoc U.e (B.hcomp U.e g) f).to) (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f)) =
    B.vcomp (B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.hcomp₂ (U.lunit' g).to (B.id₂ f)))
      (B.assoc U.e (B.hcomp U.e g) f).to) (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f))
  have lhs : B.vcomp (B.vcomp (B.hcomp₂ (B.id₂ U.e)
      (B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to))
      (B.assoc U.e (B.hcomp U.e g) f).to) (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f)) =
      B.vcomp (B.hcomp₂ (U.runit' U.e).to (B.id₂ (B.hcomp g f)))
        (B.assoc (B.hcomp U.e U.e) g f).to := by
    rw [hcR, B.vcomp_assoc, B.vcomp_assoc, B.pentagon, ← B.vcomp_assoc,
      U.triangle']
  have rhs : B.vcomp (B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.hcomp₂ (U.lunit' g).to (B.id₂ f)))
      (B.assoc U.e (B.hcomp U.e g) f).to) (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f)) =
      B.vcomp (B.hcomp₂ (U.runit' U.e).to (B.id₂ (B.hcomp g f)))
        (B.assoc (B.hcomp U.e U.e) g f).to := by
    rw [← B.assoc_nat, B.vcomp_assoc, ← hcL, U.triangle', B.assoc_nat, B.hcomp₂_id]
  rw [lhs, rhs]

theorem K2 {A : Obj} (U : AltUnit B A) {Y Z : Obj} (g : B.Hom Z Y) (f : B.Hom A Z) :
    B.vcomp (B.hcomp₂ (B.id₂ g) (U.runit' f).to) (B.assoc g f U.e).to =
      (U.runit' (B.hcomp g f)).to := by
  apply faithR U
  apply monoC (B.assoc g f U.e)
  rw [hcL, ← B.vcomp_assoc, B.assoc_nat, ← U.triangle' f U.e, hcR, B.vcomp_assoc,
    B.vcomp_assoc, B.pentagon, ← B.vcomp_assoc, ← B.assoc_nat, B.hcomp₂_id, B.vcomp_assoc,
    U.triangle']

theorem K3 {A : Obj} (U : AltUnit B A) : (U.lunit' U.e).to = (U.runit' U.e).to := by
  apply faithR U
  have h1 := K1 U U.e U.e
  have h2 := U.triangle' U.e U.e
  have h3 : (U.lunit' (B.hcomp U.e U.e)).to = B.hcomp₂ (B.id₂ U.e) (U.lunit' U.e).to := by
    apply monoC (U.lunit' U.e)
    exact (U.lunit'_nat (U.lunit' U.e).to).symm
  rw [← h1, ← h2, h3]

def stdAlt (B : BicatOn Obj) (A : Obj) : AltUnit B A where
  e := B.id₁ A
  lunit' := fun f => B.lunit f
  runit' := fun g => B.runit g
  lunit'_nat := fun α => B.lunit_nat α
  runit'_nat := fun α => B.runit_nat α
  triangle' := fun g f => B.triangle g f

theorem K2std {A Y Z : Obj} (g : B.Hom Z Y) (f : B.Hom A Z) :
    B.vcomp (B.hcomp₂ (B.id₂ g) (B.runit f).to) (B.assoc g f (B.id₁ A)).to =
      (B.runit (B.hcomp g f)).to :=
  K2 (stdAlt B A) g f

def phiIso {A : Obj} (U : AltUnit B A) : Iso2 B (B.id₁ A) U.e :=
  isoTrans (isoSymm (U.lunit' (B.id₁ A))) (B.runit U.e)

theorem phi_comp {A : Obj} (U : AltUnit B A) :
    B.vcomp (phiIso U).to (U.lunit' (B.id₁ A)).to = (B.runit U.e).to := by
  show B.vcomp (B.vcomp (B.runit U.e).to (U.lunit' (B.id₁ A)).inv) (U.lunit' (B.id₁ A)).to = _
  rw [B.vcomp_assoc, (U.lunit' _).inv_to, B.vcomp_id_right]

theorem cond1 {A : Obj} (U : AltUnit B A) {X : Obj} (f : B.Hom X A) :
    B.vcomp (U.lunit' f).to (B.hcomp₂ (phiIso U).to (B.id₂ f)) = (B.lunit f).to := by
  apply epiC (whR (U.lunit' (B.id₁ A)) f)
  show B.vcomp (B.vcomp (U.lunit' f).to (B.hcomp₂ (phiIso U).to (B.id₂ f)))
      (B.hcomp₂ (U.lunit' (B.id₁ A)).to (B.id₂ f)) =
    B.vcomp (B.lunit f).to (B.hcomp₂ (U.lunit' (B.id₁ A)).to (B.id₂ f))
  rw [B.vcomp_assoc, ← hcL, phi_comp, ← B.triangle U.e f, ← K1 U (B.id₁ A) f,
    ← B.vcomp_assoc, ← B.vcomp_assoc, U.lunit'_nat]

theorem cond2 {A : Obj} (U : AltUnit B A) {Y : Obj} (g : B.Hom A Y) :
    B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) (phiIso U).to) = (B.runit g).to := by
  apply epiC (whL g (U.lunit' (B.id₁ A)))
  apply epiC (B.assoc g U.e (B.id₁ A))
  show B.vcomp (B.vcomp (B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) (phiIso U).to))
      (B.hcomp₂ (B.id₂ g) (U.lunit' (B.id₁ A)).to)) (B.assoc g U.e (B.id₁ A)).to =
    B.vcomp (B.vcomp (B.runit g).to (B.hcomp₂ (B.id₂ g) (U.lunit' (B.id₁ A)).to))
      (B.assoc g U.e (B.id₁ A)).to
  rw [B.vcomp_assoc (U.runit' g).to, ← hcR, phi_comp, B.vcomp_assoc, K2std, B.vcomp_assoc,
    U.triangle', B.runit_nat]

theorem uniq {A : Obj} (U : AltUnit B A) (ψ : B.TwoMor (B.id₁ A) U.e)
    (h : B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ ψ (B.id₂ (B.id₁ A))) =
      (B.lunit (B.id₁ A)).to) :
    ψ = (phiIso U).to := by
  apply faithR (stdAlt B A)
  show B.hcomp₂ ψ (B.id₂ (B.id₁ A)) = B.hcomp₂ (phiIso U).to (B.id₂ (B.id₁ A))
  apply monoC (U.lunit' (B.id₁ A))
  rw [h, cond1 U (B.id₁ A)]

end

def triv : BicatOn Unit where
  Hom := fun _ _ => ℕ
  TwoMor := fun _ _ => Unit
  id₂ := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  id₁ := fun _ => (0 : ℕ)
  hcomp := fun {_ _ _} (g : ℕ) (f : ℕ) => g + f + 1
  hcomp₂ := fun _ _ => ()
  hcomp₂_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  pentagon := fun _ _ _ _ => rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := fun _ => rfl
  runit_nat := fun _ => rfl
  triangle := fun _ _ => rfl

def trivD : DoubleBicat where
  Obj := Unit
  H := triv
  V := triv
  Sq := fun _ _ _ _ => Unit
  hSqComp := fun _ _ => ()
  vSqComp := fun _ _ => ()
  hSqId := fun _ => ()
  vSqId := fun _ => ()
  act := fun _ _ _ _ _ => ()
  act_id := fun _ => rfl
  act_comp := fun _ _ _ _ _ _ _ _ _ => rfl
  sq_interchange := fun _ _ _ _ => rfl
  hSq_lunit := fun _ => rfl
  hSq_runit := fun _ => rfl
  vSq_lunit := fun _ => rfl
  vSq_runit := fun _ => rfl
  id_sq_compat := fun _ => rfl

end OMA.W31_431009

open OMA.S_mo_431009 OMA.W31_431009 in
theorem OMA.solution : type_of% @OMA.S_mo_431009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Obj B
    refine ⟨?_, ?_, ?_⟩
    · intro A B' C g f
      exact K1 (stdAlt B C) g f
    · intro A B' C g f
      exact K2std g f
    · intro A
      exact K3 (stdAlt B A)
  · intro Obj B A U
    refine ⟨phiIso U, ?_, ?_, ?_⟩
    · intro X f
      exact cond1 U f
    · intro Y g
      exact cond2 U g
    · intro ψ h
      exact uniq U ψ h
  · intro D
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B C D' h₁ h₂ v₁ v₂ σ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [D.hSq_lunit, D.act_comp, (D.H.lunit h₁).to_inv, (D.H.lunit h₂).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.hSq_runit, D.act_comp, (D.H.runit h₁).to_inv, (D.H.runit h₂).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.vSq_lunit, D.act_comp, (D.V.lunit v₁).to_inv, (D.V.lunit v₂).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
      · rw [D.vSq_runit, D.act_comp, (D.V.runit v₁).to_inv, (D.V.runit v₂).to_inv,
          D.H.vcomp_id_left, D.H.vcomp_id_left, D.act_id]
    · intro A
      rw [D.id_sq_compat A]
    · intro A B h
      exact D.act_id _
    · intro A B h h' h'' β α
      unfold embedH
      rw [D.act_comp, D.H.vcomp_id_left, D.V.vcomp_id_left, D.V.vcomp_id_left]
    · intro A B C D' E F h m k v₁ v₂ w₁ w₂ σ₂ σ₁
      exact D.sq_interchange _ _ _ _
  · refine ⟨trivD, (), (), (0 : ℕ), (0 : ℕ), ?_, ?_⟩
    · show (0 + 0 + 1 : ℕ) ≠ 0
      omega
    · show (0 + 0 + 1 : ℕ) ≠ 0
      omega
