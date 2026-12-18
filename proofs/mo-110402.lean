import OMAStatements.S_mo_110402
import Mathlib

/-!
Exactness gives the surjectivity and injectivity criterion.
Nondegeneracy transfers vanishing to the filtered group, where induction applies.
-/

open OMA.S_mo_110402 in
theorem OMA.solution : type_of% @OMA.S_mo_110402.main := by
  intro A B E C D F k _ _ _ _ _ _ _ u δ j v P les pair
  obtain ⟨_, _, hj, hv, huδ, hδj, hjv, sur⟩ := les
  obtain ⟨pl, pr, nl, nr⟩ := pair
  have zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
      (hf : IsAddHom f) : f 0 = 0 := by
    have h := hf 0 0
    rw [zero_add] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [add_zero, ← h])
  have eqv : IsSubsingletonGroup E ↔
      (∀ y, ∃ x, u x = y) ∧ (∀ x y, v x = v y → x = y) := by
    constructor
    · intro he
      refine ⟨fun y => (huδ y).mp (he _), ?_⟩
      intro x y h
      have hh : v (x - y) = 0 := by
        suffices v (x - y) + v y = 0 + v y from add_right_cancel this
        rw [← hv, sub_add_cancel, zero_add, h]
      obtain ⟨z, hz⟩ := (hjv _).mp hh
      rw [he z, zero j hj] at hz
      exact sub_eq_zero.mp hz.symm
    · rintro ⟨hs, hi⟩ z
      have hz := hi (j z) 0 (((hjv _).mpr ⟨z, rfl⟩).trans (zero v hv).symm)
      obtain ⟨y, rfl⟩ := (hδj _).mp hz
      exact (huδ _).mpr (hs y)
  have dual : IsSubsingletonGroup E ↔ IsSubsingletonGroup F := by
    constructor
    · intro he y
      apply nr
      intro x
      rw [he x]
      exact zero (fun z => P z y) (fun a b => pl a b y)
    · intro hf x
      apply nl
      intro y
      rw [hf y]
      exact zero (P x) (pr x)
  refine ⟨⟨eqv, fun he => ⟨hv, (eqv.mp he).2, sur⟩⟩, ⟨dual, dual.symm.trans eqv⟩, ?_⟩
  intro m G L _ _ ι π iso hm filt hIso
  obtain ⟨base, hi, _, inj, ex⟩ := filt
  obtain ⟨ha, hb, hc⟩ := hIso
  have vanish (h : ∀ r, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) :
      IsSubsingletonGroup E := by
    have step (r : ℕ) (hr : r ≤ m - 1) : IsSubsingletonGroup (G r) := by
      induction r with
      | zero => exact base
      | succ r ih =>
        intro x
        obtain ⟨y, rfl⟩ := (ex r x).mp (ih (by omega) _)
        rw [h _ (by omega) hr y, zero _ (hi r)]
    apply dual.mpr
    intro x
    obtain ⟨y, rfl⟩ := hc x
    rw [step _ le_rfl y, zero _ ha]
  refine ⟨vanish, ?_, ?_⟩
  · have nz (r : ℕ) (hr : m - 1 = r + 1) : ∀ x : L (r + 1), x ≠ 0 →
        ¬ IsSubsingletonGroup E := by
      intro x hx he
      have hg : IsSubsingletonGroup (G (m - 1)) :=
        fun y => hb y 0 ((dual.mp he _).trans (dual.mp he _).symm)
      rw [hr] at hg
      exact hx (inj r x 0 ((hg _).trans (hg _).symm))
    rw [show m - 1 = m - 2 + 1 by omega]
    rintro ⟨x, hx⟩
    exact nz _ (by omega) x hx
  · intro d e s he hs hl
    have small (h : ((d : ℤ) - 4) * e < s) : IsSubsingletonGroup E := by
      apply vanish
      intro r hr _
      apply hl r hr
      have hr' : (1 : ℤ) ≤ r := by omega
      nlinarith
    refine ⟨small, ?_, ?_⟩
    · intro hd
      apply small
      have hd' : (d : ℤ) ≤ 3 := by omega
      have he' : (1 : ℤ) ≤ e := by omega
      nlinarith
    · rintro rfl h
      apply small
      norm_num
      exact h
