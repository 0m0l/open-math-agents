import OMAStatements.S_mo_292291
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_292291
namespace OMA.S_mo_292291.Pf

theorem deg_sub {P : Type} [AddCommGroup P] {deg : P → Int} (hdeg : IsGradedPic deg)
    (a b : P) : deg (a - b) = deg a - deg b := by
  have := hdeg (a - b) b
  rw [sub_add_cancel] at this
  omega

theorem pa_val {X P : Type} [AddCommGroup P] {deg : P → Int} (hdeg : IsGradedPic deg)
    (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (h : IsAbelJacobiIso deg iota iotaInv) (y : X) (g : PicZero deg) :
    (iota (picAction hdeg iota iotaInv y g)).1 = (iota y).1 + g.1 := by
  exact congrArg Subtype.val (h.2 _)

theorem ext_iota {X P : Type} [AddCommGroup P] {deg : P → Int}
    (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (h : IsAbelJacobiIso deg iota iotaInv) {y1 y2 : X} (e : (iota y1).1 = (iota y2).1) :
    y1 = y2 := by
  have : iota y1 = iota y2 := Subtype.ext e
  rw [← h.1 y1, ← h.1 y2, this]

def subZ {X P : Type} [AddCommGroup P] {deg : P → Int} (hdeg : IsGradedPic deg)
    (iota : X → PicOne deg) (y1 y2 : X) : PicZero deg :=
  ⟨(iota y2).1 - (iota y1).1, by rw [deg_sub hdeg, (iota y2).2, (iota y1).2]; rfl⟩

theorem part1 : ∀ {X P : Type} [AddCommGroup P] {deg : P → Int}
      (hdeg : IsGradedPic deg)
      (iota : X → PicOne deg) (iotaInv : PicOne deg → X),
      IsAbelJacobiIso deg iota iotaInv →
      (∀ y : X, picAction hdeg iota iotaInv y (picZeroZero hdeg) = y) ∧
      (∀ (y : X) (g1 g2 : PicZero deg),
        picAction hdeg iota iotaInv (picAction hdeg iota iotaInv y g1) g2 =
          picAction hdeg iota iotaInv y (picZeroAdd hdeg g1 g2)) ∧
      (∃ psi : X × X → X × PicZero deg,
        (∀ y1 y2 : X, (psi (y1, y2)).1 = y1 ∧ (psi (y1, y2)).2.1 = (iota y2).1 - (iota y1).1) ∧
        (∀ p : X × PicZero deg, psi (shearMap hdeg iota iotaInv p) = p) ∧
        (∀ q : X × X, shearMap hdeg iota iotaInv (psi q) = q)) ∧
      (∀ y1 y2 : X, ∃ g : PicZero deg,
        picAction hdeg iota iotaInv y1 g = y2 ∧
        ∀ g' : PicZero deg, picAction hdeg iota iotaInv y1 g' = y2 → g' = g) ∧
      (∀ act : X → PicZero deg → X,
        (∀ (y : X) (g : PicZero deg), (iota (act y g)).1 = (iota y).1 + g.1) →
        act = picAction hdeg iota iotaInv) := by
  intro X P _ deg hdeg iota iotaInv h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    apply ext_iota iota iotaInv h
    rw [pa_val hdeg iota iotaInv h]
    show (iota y).1 + 0 = _
    rw [add_zero]
  · intro y g1 g2
    apply ext_iota iota iotaInv h
    rw [pa_val hdeg iota iotaInv h, pa_val hdeg iota iotaInv h, pa_val hdeg iota iotaInv h]
    show _ = (iota y).1 + (g1.1 + g2.1)
    rw [add_assoc]
  · refine ⟨fun q => (q.1, subZ hdeg iota q.1 q.2), fun y1 y2 => ⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨y, g⟩
      show (y, subZ hdeg iota y (picAction hdeg iota iotaInv y g)) = (y, g)
      congr 1
      apply Subtype.ext
      show (iota (picAction hdeg iota iotaInv y g)).1 - (iota y).1 = g.1
      rw [pa_val hdeg iota iotaInv h]
      abel
    · rintro ⟨y1, y2⟩
      show (y1, picAction hdeg iota iotaInv y1 (subZ hdeg iota y1 y2)) = (y1, y2)
      congr 1
      apply ext_iota iota iotaInv h
      rw [pa_val hdeg iota iotaInv h]
      show (iota y1).1 + ((iota y2).1 - (iota y1).1) = _
      abel
  · intro y1 y2
    refine ⟨subZ hdeg iota y1 y2, ?_, ?_⟩
    · apply ext_iota iota iotaInv h
      rw [pa_val hdeg iota iotaInv h]
      show (iota y1).1 + ((iota y2).1 - (iota y1).1) = _
      abel
    · intro g' hg'
      apply Subtype.ext
      show g'.1 = (iota y2).1 - (iota y1).1
      rw [← hg', pa_val hdeg iota iotaInv h]
      abel
  · intro act hact
    funext y g
    apply ext_iota iota iotaInv h
    rw [hact, pa_val hdeg iota iotaInv h]

theorem part2 : ∀ {X1 X2 P1 P2 : Type} [AddCommGroup P1] [AddCommGroup P2]
      {deg1 : P1 → Int} {deg2 : P2 → Int}
      (hdeg1 : IsGradedPic deg1) (hdeg2 : IsGradedPic deg2)
      (iota1 : X1 → PicOne deg1) (iotaInv1 : PicOne deg1 → X1)
      (iota2 : X2 → PicOne deg2) (iotaInv2 : PicOne deg2 → X2)
      (fX : X1 → X2) (fP : P1 → P2),
      IsAbelJacobiIso deg1 iota1 iotaInv1 →
      IsAbelJacobiIso deg2 iota2 iotaInv2 →
      (∀ a b : P1, fP (a + b) = fP a + fP b) →
      ∀ (hdegCompat : ∀ a : P1, deg2 (fP a) = deg1 a),
      (∀ y : X1, (iota2 (fX y)).1 = fP (iota1 y).1) →
      ∀ (y : X1) (g : PicZero deg1),
        let g2 : PicZero deg2 := ⟨fP g.1, Eq.trans (hdegCompat g.1) g.2⟩
        fX (picAction hdeg1 iota1 iotaInv1 y g) =
          picAction hdeg2 iota2 iotaInv2 (fX y) g2 ∧
        let q := shearMap hdeg1 iota1 iotaInv1 (y, g)
        (fX q.1, fX q.2) = shearMap hdeg2 iota2 iotaInv2 (fX y, g2) := by
  intro X1 X2 P1 P2 _ _ deg1 deg2 hdeg1 hdeg2 iota1 iotaInv1 iota2 iotaInv2 fX fP h1 h2 hadd
    hdc hcomp y g
  have key : fX (picAction hdeg1 iota1 iotaInv1 y g) =
      picAction hdeg2 iota2 iotaInv2 (fX y) ⟨fP g.1, Eq.trans (hdc g.1) g.2⟩ := by
    apply ext_iota iota2 iotaInv2 h2
    refine (hcomp _).trans ?_
    refine Eq.trans ?_ (pa_val hdeg2 iota2 iotaInv2 h2 _ _).symm
    rw [pa_val hdeg1 iota1 iotaInv1 h1, hadd, hcomp]
  refine ⟨key, ?_⟩
  show (fX y, fX (picAction hdeg1 iota1 iotaInv1 y g)) = (fX y, _)
  rw [key]

theorem part3 : ∀ {X P : Type} [AddCommGroup P] {deg : P → Int}
      (hdeg : IsGradedPic deg)
      (iota : X → PicOne deg) (iotaInv : PicOne deg → X),
      IsAbelJacobiIso deg iota iotaInv →
      ∀ e : X,
        ∃ (trivInv : X → PicZero deg) (addE : X → X → X),
          (∀ y : X, (trivInv y).1 = (iota y).1 - (iota e).1) ∧
          (∀ g : PicZero deg, trivInv (picAction hdeg iota iotaInv e g) = g) ∧
          (∀ y : X, picAction hdeg iota iotaInv e (trivInv y) = y) ∧
          (∀ y1 y2 : X, addE y1 y2 = picAction hdeg iota iotaInv y1 (trivInv y2)) ∧
          (∀ y : X, addE y e = y) ∧
          (∀ y1 y2 : X, addE y1 y2 = addE y2 y1) ∧
          (∀ y1 y2 y3 : X, addE (addE y1 y2) y3 = addE y1 (addE y2 y3)) ∧
          (∀ y : X, ∃ yInv : X, addE y yInv = e) ∧
          (∀ g1 g2 : PicZero deg,
            picAction hdeg iota iotaInv e (picZeroAdd hdeg g1 g2) =
              addE (picAction hdeg iota iotaInv e g1) (picAction hdeg iota iotaInv e g2)) := by
  intro X P _ deg hdeg iota iotaInv h e
  have pv := pa_val hdeg iota iotaInv h
  have ei : ∀ {y1 y2 : X}, (iota y1).1 = (iota y2).1 → y1 = y2 :=
    fun e => ext_iota iota iotaInv h e
  refine ⟨fun y => subZ hdeg iota e y,
    fun y1 y2 => picAction hdeg iota iotaInv y1 (subZ hdeg iota e y2),
    fun y => rfl, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    apply Subtype.ext
    show (iota (picAction hdeg iota iotaInv e g)).1 - (iota e).1 = g.1
    rw [pv]; abel
  · intro y
    apply ei
    rw [pv]; show (iota e).1 + ((iota y).1 - (iota e).1) = _; abel
  · intro y
    apply ei
    rw [pv]; show (iota y).1 + ((iota e).1 - (iota e).1) = _; abel
  · intro y1 y2
    apply ei
    rw [pv, pv]
    show (iota y1).1 + ((iota y2).1 - (iota e).1) = (iota y2).1 + ((iota y1).1 - (iota e).1)
    abel
  · intro y1 y2 y3
    apply ei
    rw [pv, pv, pv]
    show (iota y1).1 + ((iota y2).1 - (iota e).1) + ((iota y3).1 - (iota e).1) =
      (iota y1).1 + ((iota (picAction hdeg iota iotaInv y2 (subZ hdeg iota e y3))).1 - (iota e).1)
    rw [pv]
    show _ = (iota y1).1 + ((iota y2).1 + ((iota y3).1 - (iota e).1) - (iota e).1)
    abel
  · intro y
    refine ⟨picAction hdeg iota iotaInv e (subZ hdeg iota y e), ?_⟩
    apply ei
    rw [pv]
    show (iota y).1 + ((iota (picAction hdeg iota iotaInv e (subZ hdeg iota y e))).1 - (iota e).1)
      = _
    rw [pv]
    show (iota y).1 + ((iota e).1 + ((iota e).1 - (iota y).1) - (iota e).1) = _
    abel
  · intro g1 g2
    apply ei
    rw [pv, pv]
    show (iota e).1 + (g1.1 + g2.1) =
      (iota (picAction hdeg iota iotaInv e g1)).1 +
        ((iota (picAction hdeg iota iotaInv e g2)).1 - (iota e).1)
    rw [pv, pv]
    abel

end OMA.S_mo_292291.Pf

theorem OMA.solution : type_of% @OMA.S_mo_292291.main :=
  ⟨OMA.S_mo_292291.Pf.part1, OMA.S_mo_292291.Pf.part2, OMA.S_mo_292291.Pf.part3⟩
