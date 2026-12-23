import OMAStatements.S_mo_21923
import Mathlib

namespace OMA.P_mo_21923
open OMA.S_mo_21923

instance zz (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance aa (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance nn (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := fun x => by
    show A.add (A.neg x) x = A.zero
    rw [A.add_comm]; exact A.add_neg_cancel x
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem neg_eq (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl
theorem zero_eq (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl

def hom {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem hom_apply {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) : hom f x = f.toFun x := rfl

theorem f_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [← hom_apply, ← hom_apply, ← hom_apply, map_sub]

theorem f_zero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := f.map_zero

variable (E : DiffKExactSeq)

theorem Ia (ω : E.Form.Carrier) : E.I.toFun (E.a.toFun ω) = 0 :=
  (E.exact_at_Khat _).2 ⟨ω, rfl⟩

theorem a_eq_iff (ω₁ ω₂ : E.Form.Carrier) :
    E.a.toFun ω₁ = E.a.toFun ω₂ ↔ ∃ x : E.K_prev.Carrier, E.ch.toFun x = ω₁ - ω₂ := by
  rw [← E.exact_at_Form, zero_eq, f_sub, sub_eq_zero]

theorem I_eq_iff (u v : E.K_hat.Carrier) :
    E.I.toFun u = E.I.toFun v ↔ ∃ ω, E.a.toFun ω = u - v := by
  rw [← E.exact_at_Khat, zero_eq, f_sub, sub_eq_zero]

theorem decomp (s : AbHom E.K_top E.K_hat) (hs : ∀ y, E.I.toFun (s.toFun y) = y)
    (u : E.K_hat.Carrier) : ∃ y ω, s.toFun y + E.a.toFun ω = u := by
  obtain ⟨ω, hω⟩ := (I_eq_iff E u (s.toFun (E.I.toFun u))).1 (by rw [hs])
  exact ⟨E.I.toFun u, ω, by rw [hω]; abel⟩

theorem eq_split (s : AbHom E.K_top E.K_hat) (hs : ∀ y, E.I.toFun (s.toFun y) = y)
    (y₁ y₂ : E.K_top.Carrier) (ω₁ ω₂ : E.Form.Carrier)
    (h : s.toFun y₁ + E.a.toFun ω₁ = s.toFun y₂ + E.a.toFun ω₂) :
    y₁ = y₂ ∧ E.a.toFun ω₁ = E.a.toFun ω₂ := by
  have h1 := congrArg E.I.toFun h
  rw [← add_eq, ← add_eq, E.I.map_add, E.I.map_add, hs, hs, Ia, Ia, add_eq, add_eq,
    add_zero, add_zero] at h1
  subst h1
  exact ⟨rfl, add_left_cancel h⟩

end OMA.P_mo_21923

open OMA.S_mo_21923 OMA.P_mo_21923 in
/-- Transport each custom abelian group to a Mathlib AddCommGroup and chase the exact sequence. -/
theorem OMA.solution : type_of% @OMA.S_mo_21923.main := by
  simp only [add_eq, neg_eq, zero_eq, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hF
    refine ⟨fun u v h => ?_, E.I_surj⟩
    obtain ⟨ω, hω⟩ := (I_eq_iff E u v).1 h
    rw [hF ω, f_zero] at hω
    exact (sub_eq_zero.1 hω.symm)
  · intro E hT
    refine ⟨fun u => (E.exact_at_Khat u).1 (by rw [hT (E.I.toFun u), zero_eq]), a_eq_iff E⟩
  · intro E hP s hs
    have ainj : ∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂ := by
      intro ω₁ ω₂ h
      obtain ⟨x, hx⟩ := (a_eq_iff E ω₁ ω₂).1 h
      rw [hP x, f_zero] at hx
      exact sub_eq_zero.1 hx.symm
    refine ⟨ainj, fun y₁ y₂ ω₁ ω₂ h => ?_, decomp E s hs⟩
    obtain ⟨h1, h2⟩ := eq_split E s hs y₁ y₂ ω₁ ω₂ h
    exact ⟨h1, ainj _ _ h2⟩
  · intro E
    refine ⟨fun hch => ?_, fun s hs => ⟨decomp E s hs, fun y₁ y₂ ω₁ ω₂ => ⟨fun h => ?_, ?_⟩⟩⟩
    · have a0 : ∀ ω, E.a.toFun ω = 0 := fun ω => (E.exact_at_Form ω).2 (hch ω)
      refine ⟨a0, fun u v h => ?_, E.I_surj⟩
      obtain ⟨ω, hω⟩ := (I_eq_iff E u v).1 h
      rw [a0] at hω
      exact sub_eq_zero.1 hω.symm
    · obtain ⟨h1, h2⟩ := eq_split E s hs y₁ y₂ ω₁ ω₂ h
      exact ⟨h1, (a_eq_iff E ω₁ ω₂).1 h2⟩
    · rintro ⟨rfl, h⟩
      rw [(a_eq_iff E ω₁ ω₂).2 h]
