import OMAStatements.S_mo_280693
import Mathlib

-- Problem: mo-280693
-- Upstream: https://mathoverflow.net/questions/280693
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  have form : ∀ (C : OMA.S_mo_280693.Calculus) (d : Nat) (Y : OMA.S_mo_280693.SmoothPiece C d)
      (n : Int), Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
    intro C d Y n
    rw [Y.projection, Y.purity, C.commute, C.twist_add]
    congr 2
  have effiff : ∀ (C : OMA.S_mo_280693.Calculus) (d : Nat) (Y : OMA.S_mo_280693.SmoothPiece C d)
      (n : Int), (C.H00 Y.motive ≃ Int) → (C.eff (Y.shriek n) ↔ (d : Int) ≤ n) := by
    intro C d Y n e
    rw [form]
    constructor
    · intro h
      by_contra hn
      have h1 := C.shift_eff (2 * (d : Int)) _ h
      rw [C.shift_add, show 2 * (d : Int) + -2 * d = 0 by omega, C.shift_zero] at h1
      have h2 := C.negative ((d : Int) - n) _ (by omega) h1
      rw [C.twist_add, show (d : Int) - n + (n - d) = 0 by omega, C.twist_zero] at h2
      have := e.symm.injective (h2.elim (e.symm 0) (e.symm 1))
      omega
    · intro h
      exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)
  have totiff : ∀ (C : OMA.S_mo_280693.Calculus) (f : OMA.S_mo_280693.Row C → C.Obj)
      (rows : List (OMA.S_mo_280693.Row C)),
      C.eff (OMA.S_mo_280693.total C f rows) ↔ ∀ r ∈ rows, C.eff (f r) := by
    intro C f rows
    induction rows with
    | nil => simp [OMA.S_mo_280693.total, C.zero_eff]
    | cons r rs ih => simp [OMA.S_mo_280693.total, C.sum_eff, ih]
  refine ⟨form, ?_, ?_⟩
  · intro C rows n
    rw [totiff, totiff]
    refine ⟨⟨fun h r hr => (effiff C r.dim r.whole n r.degree_zero).1 (h r hr),
      fun h r hr => (effiff C r.dim r.whole n r.degree_zero).2 (h r hr)⟩, ?_⟩
    intro h r hr
    have := (effiff C r.dim r.whole n r.degree_zero).1 (h r hr)
    rw [form]
    exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) r.inside.effective)
  · let C : OMA.S_mo_280693.Calculus :=
      { Obj := Int, shift := fun _ E => E, twist := fun a E => a + E, zero := 0,
        direct := fun E F => min E F, eff := fun E => 0 ≤ E,
        H00 := fun E => if E ≤ 0 then Int else PUnit,
        shift_zero := fun _ => rfl, shift_add := fun _ _ _ => rfl,
        twist_zero := fun E => Int.zero_add E,
        twist_add := fun a b E => by show a + (b + E) = (a + b) + E; omega,
        commute := fun _ _ _ => rfl, zero_eff := Int.le_refl _,
        sum_eff := fun E F => by show 0 ≤ min E F ↔ 0 ≤ E ∧ 0 ≤ F; omega,
        shift_eff := fun _ _ h => h,
        twist_eff := fun m E hm h => by show 0 ≤ m + E; omega,
        negative := fun m E hm h => by
          show Subsingleton (if m + E ≤ 0 then Int else PUnit)
          rw [if_neg (by omega)]
          infer_instance }
    refine ⟨C, fun d => ?_⟩
    let P : OMA.S_mo_280693.SmoothPiece C d :=
      { motive := (0 : Int), shriek := fun n => n + (-(d : Int) + 0),
        effective := Int.le_refl (0 : Int),
        purity := by show (0 : Int) + (-(d : Int) + 0) = -(d : Int) + 0; omega,
        projection := fun n => by show n + (-(d : Int) + 0) = n + (0 + (-(d : Int) + 0)); omega }
    exact ⟨⟨d, P, P, Equiv.cast (@if_pos ((0 : Int) ≤ 0) _ (Int.le_refl 0) Type Int PUnit)⟩, rfl⟩
