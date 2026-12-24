import OMAStatements.S_mo_81983
import Mathlib

open OMA.S_mo_81983

namespace OMA.P_mo_81983

def picSetoid (P : PicGroupoid) : Setoid P.Obj where
  r A B := Nonempty (P.Iso A B)
  iseqv := ⟨fun A => ⟨P.id A⟩, fun ⟨f⟩ => ⟨P.inv f⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨P.comp f g⟩⟩

def Q (P : PicGroupoid) := Quotient (picSetoid P)

def q (P : PicGroupoid) (A : P.Obj) : Q P := Quotient.mk _ A

theorem qe (P : PicGroupoid) {A B : P.Obj} (f : P.Iso A B) : q P A = q P B :=
  Quotient.sound ⟨f⟩

instance (P : PicGroupoid) : Zero (Q P) := ⟨q P P.unit⟩
instance (P : PicGroupoid) : Add (Q P) :=
  ⟨Quotient.map₂ P.tensor (fun _ _ ⟨f⟩ _ _ ⟨g⟩ => ⟨P.tensorIso f g⟩)⟩
instance (P : PicGroupoid) : Neg (Q P) :=
  ⟨Quotient.map P.dual (fun _ _ ⟨f⟩ => ⟨P.dualIso f⟩)⟩

instance (P : PicGroupoid) : AddCommGroup (Q P) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact qe P (P.assoc _ _ _)
  zero_add := by
    intro a
    induction a using Quotient.inductionOn
    exact qe P (P.unitL _)
  add_zero := by
    intro a
    induction a using Quotient.inductionOn
    exact qe P (P.unitR _)
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn
    exact qe P (P.evalL _)
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact qe P (P.braid _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem q_tensor (P : PicGroupoid) (a b : P.Obj) :
    q P (P.tensor a b) = q P a + q P b := rfl
@[simp] theorem q_dual (P : PicGroupoid) (a : P.Obj) :
    q P (P.dual a) = -q P a := rfl
@[simp] theorem q_unit (P : PicGroupoid) : q P P.unit = 0 := rfl

theorem isoQ (P : PicGroupoid) {a b : P.Obj} (h : q P a = q P b) :
    Nonempty (P.Iso a b) := Quotient.exact h

theorem filt (D : DetSystem) (n : Nat) (gr : Fin n → D.Obj)
    (F : Fin (n+1) → D.Obj) (ht : F ⟨n, Nat.lt_succ_self n⟩ = D.zero)
    (hs : ∀ i : Fin n, D.Triangle (F i.succ) (F i.castSucc) (gr i)) :
    q D.P (D.det (F 0)) = q D.P (iterTensor D.P n (fun i => D.det (gr i))) := by
  induction n with
  | zero =>
    rw [show F 0 = D.zero from ht]
    exact qe D.P D.det_zero
  | succ n ih =>
    have h := ih (fun i => gr i.succ) (fun i => F i.succ) ht (fun i => hs i.succ)
    have h0 := qe D.P (D.det_tri (hs 0))
    change q D.P (D.det (F 0)) = _
    rw [show F 0 = F (0 : Fin (n+1)).castSucc from rfl, h0, q_tensor]
    change q D.P (D.det (F (0 : Fin (n+1)).succ)) + _ = _
    rw [h]
    rfl

theorem direct (D : DetSystem) (n : Nat) (gr : Fin n → D.Obj) :
    q D.P (D.det (iterOplus D n gr)) =
      q D.P (iterTensor D.P n (fun i => D.det (gr i))) := by
  induction n with
  | zero => exact qe D.P D.det_zero
  | succ n ih =>
    rw [iterOplus, iterTensor, qe D.P (D.det_tri (D.tri_oplus _ _)), q_tensor, q_tensor, ih]

theorem tel (P : PicGroupoid) (n : Nat) (C H : Fin n → P.Obj)
    (B : Fin (n+1) → P.Obj)
    (hs : ∀ i : Fin n, q P (C i) =
      q P (B i.castSucc) + q P (H i) + q P (B i.succ)) :
    q P (altTensor P n C) = q P (altTensor P n H) + q P (B 0) +
      (if n % 2 = 0 then -q P (B ⟨n, Nat.lt_succ_self n⟩) else q P (B ⟨n, Nat.lt_succ_self n⟩)) := by
  induction n with
  | zero => simp [altTensor]
  | succ n ih =>
    have h := ih (fun i => C i.castSucc) (fun i => H i.castSucc)
      (fun i => B i.castSucc) (fun i => hs i.castSucc)
    have hlast := hs ⟨n, Nat.lt_succ_self n⟩
    have he : (n+1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
    simp only [altTensor, q_tensor, he, ite_not]
    rw [h]
    by_cases hp : n % 2 = 0
    · simp only [hp, if_true, q_tensor] at *
      rw [hlast, show (Fin.castSucc (0 : Fin (n+1))) = 0 from rfl,
        show (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)).succ = ⟨n+1, Nat.lt_succ_self (n+1)⟩ from rfl]
      abel
    · simp only [hp, if_false, q_dual] at *
      rw [hlast, show (Fin.castSucc (0 : Fin (n+1))) = 0 from rfl,
        show (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)).succ = ⟨n+1, Nat.lt_succ_self (n+1)⟩ from rfl]
      abel

end OMA.P_mo_81983

open OMA.P_mo_81983

theorem OMA.solution : type_of% @OMA.S_mo_81983.main := by
  have hc : ∀ (D : DetSystem) (n : Nat) (cd : BoundedCohomologyData D n),
      Nonempty (D.P.Iso (altTensor D.P n (fun i => D.det (cd.H i)))
                        (altTensor D.P n (fun i => D.det (cd.C i)))) := by
    intro D n cd
    apply isoQ
    symm
    have h := tel D.P n (fun i => D.det (cd.C i)) (fun i => D.det (cd.H i))
      (fun i => D.det (cd.B i)) (fun i => by
        rw [qe D.P (D.det_tri (cd.tri_CZB i)), q_tensor,
          qe D.P (D.det_tri (cd.tri_BZH i)), q_tensor])
    change _ = _ at h
    rw [show cd.B 0 = D.zero from cd.B_zero, cd.B_top, qe D.P D.det_zero, q_unit] at h
    simpa using h
  refine ⟨?_, hc, ⟨by change (1 : Nat) ≠ 2; decide, by change (1 : Nat) ≠ 2; decide, hc f5DetSystem 2 rank1ComplexData⟩, ?_⟩
  · intro D K n gr F
    have h := filt D n gr F.F F.F_top F.tri_step
    rw [show F.F 0 = K from F.F_zero] at h
    exact ⟨isoQ D.P h, isoQ D.P (h.trans (direct D n gr).symm)⟩
  · constructor
    · intro A B
      simp only [det2F5, mul2F5]
      letI := Fin.instCommRing 5
      ring
    · refine ⟨by decide, by decide, ?_⟩
      intro h
      have h' := congrArg Subtype.val h
      revert h'
      decide
