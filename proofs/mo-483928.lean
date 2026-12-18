import OMAStatements.S_mo_483928
import Mathlib

-- Problem: mo-483928
-- Upstream: https://mathoverflow.net/questions/483928
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_483928

namespace OMA.Aux_mo_483928

theorem preservesZero {M N : AbGroup} (f : AbHom M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

def four := zmodAbGroup 4 (by decide)

def filtered : FilteredAbGroup where
  grp := four
  level := 2
  mem p x := match p with
    | 0 => x = four.zero
    | 1 => four.add x x = four.zero
    | _ + 2 => True
  mem_bottom _ h := h
  mem_top _ := trivial

def twice : AbHom filtered.grp filtered.grp where
  toFun x := four.add x x
  map_add := by
    change ∀ a b : Fin 4, @Eq (Fin 4) (four.add (four.add a b) (four.add a b))
      (four.add (four.add a a) (four.add b b))
    intro a b
    fin_cases a <;> fin_cases b <;> rfl

theorem drops : LowersFiltration filtered filtered twice := by
  intro p
  match p with
  | 0 => exact fun _ h => h
  | 1 =>
    have h : ∀ x : Fin 4, @Eq (Fin 4) (four.add (four.add x x) (four.add x x)) four.zero := by intro x; fin_cases x <;> rfl
    exact fun x _ => h x
  | _ + 2 => exact fun _ _ => trivial

end OMA.Aux_mo_483928

open OMA.Aux_mo_483928

theorem OMA.solution : type_of% @OMA.S_mo_483928.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro C D φ k
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact C.d_comp_d k w
    · intro z hz
      unfold IsCycle at *
      rw [φ.comm, hz, preservesZero]
    · rintro _ ⟨w, rfl⟩
      exact ⟨(φ.f (k + 2)).toFun w, φ.comm (k + 1) w⟩
  · rintro C D φ k ht hf z ⟨m, hm, he⟩
    refine ⟨1, le_rfl, ?_⟩
    rw [nsmul, nsmul, AbGroup.zero_add]
    exact hf z (ht m hm _ he)
  · intro k z hz
    match k with
    | 0 => exact ⟨(0 : Int), rfl⟩
    | 1 =>
      refine ⟨PUnit.unit, ?_⟩
      exact (show ∀ t : Int, t + t = 0 → 0 = t by omega) z hz
    | _ + 2 => exact ⟨PUnit.unit, rfl⟩
  · intro h
    obtain ⟨w, hw⟩ := h (1 : Fin 2) rfl
    exact absurd (show (0 : Fin 2) = 1 from hw) (by decide)
  · refine ⟨rfl, ?_⟩
    rintro ⟨w, hw⟩
    exact absurd (show (0 : Fin 2) = 1 from hw) (by decide)
  · intro y
    refine ⟨y, ?_, rfl, fun _ h => h⟩
    have h : ∀ x : Fin 2, @Eq (Fin 2) (z2Group.add x x) z2Group.zero := by intro x; fin_cases x <;> rfl
    exact h y
  · intro A F h x
    have step : ∀ n p : Nat, A.mem (p + n) x → A.mem p (iterEndo F n x) := by
      intro n
      induction n with
      | zero => exact fun _ hx => hx
      | succ n ih =>
        intro p hx
        apply h p
        apply ih
        rw [show p + 1 + n = p + n.succ by omega]
        exact hx
    apply A.mem_bottom
    apply step
    rw [Nat.zero_add]
    exact A.mem_top x
  · exact ⟨filtered, twice, rfl, drops, (1 : Fin 4), show (2 : Fin 4) ≠ 0 by decide⟩
