import OMAStatements.S_mo_133135
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_133135

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hsurj hprod ht hdeg
  have hA : ∀ x, A x = 0 := by
    intro x
    by_contra hx
    obtain ⟨hbb, hcc⟩ := hprod x x
    have hb : B x = 0 :=
      (Int.mul_eq_zero.mp (show A x * B x = 0 by omega)).resolve_left hx
    have hc : C x = 0 :=
      (Int.mul_eq_zero.mp (show A x * C x = 0 by omega)).resolve_left hx
    have hBC (y : X) : B y = 0 ∧ C y = 0 := by
      obtain ⟨hby, hcy⟩ := hprod x y
      rw [hb, Int.mul_zero, Int.add_zero] at hby
      rw [hc, Int.mul_zero, Int.add_zero] at hcy
      exact ⟨(Int.mul_eq_zero.mp hby).resolve_left hx, (Int.mul_eq_zero.mp hcy).resolve_left hx⟩
    obtain ⟨n, y, _, hnB, hnC⟩ := hsurj 0 1 0
    obtain ⟨m, z, _, _, hmC⟩ := hsurj 0 0 1
    rw [(hBC y).1, Int.add_zero] at hnB
    rw [(hBC y).2, Int.add_zero] at hnC
    rw [(hBC z).2, Int.add_zero] at hmC
    have hn : n ≠ 0 := by
      intro h
      simp [h] at hnB
    have hc0 := (Int.mul_eq_zero.mp hnC).resolve_left hn
    simp [hc0] at hmC
  obtain ⟨n, x, hn, _, _⟩ := hsurj 1 0 0
  rw [hA x, Int.add_zero, Int.mul_comm] at hn
  have ha := Int.eq_one_or_neg_one_of_mul_eq_one hn
  refine ⟨hA, ha, ?_⟩
  rcases ha with ha | ha <;> rcases hdeg with hd | hd <;>
    rw [ha] at ht hd <;> omega
