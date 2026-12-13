import OMAStatements.S_mo_497796
import Mathlib
open Submodule Module

theorem OMA.solution : type_of% @OMA.S_mo_497796.main := by
  intro K P M W H BC U V
  intro _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _
  intro c q s D L b i π p l
  let f := L.range.mkQ.comp D
  have t : q.ker ≤ f.ker := by
    intro p hp
    exact (Quotient.mk_eq_zero _).mpr (b hp)
  let δ := (q.ker.liftQ f t).comp (q.quotKerEquivOfSurjective s).symm.toLinearMap
  have g (p : P) : δ (q p) = L.range.mkQ (D p) := by simp [δ, f]
  have k : δ.ker = π.range := by
    ext y
    rw [l]
    constructor
    · obtain ⟨p, rfl⟩ := s y
      intro h
      exact ⟨p, rfl, (Quotient.mk_eq_zero _).mp ((g p).symm.trans h)⟩
    · rintro ⟨p, rfl, hp⟩
      exact (g p).trans ((Quotient.mk_eq_zero _).mpr hp)
  refine ⟨⟨δ, g, k⟩, ?_⟩
  have u : π.range = ⊤ ↔ D.range ≤ L.range := by
    constructor
    · intro s w hw
      obtain ⟨p, rfl⟩ := hw
      have h : q p ∈ δ.ker := by rw [k, s]; trivial
      exact (Quotient.mk_eq_zero _).mp ((g p).symm.trans h)
    · intro h
      apply top_unique
      intro y _
      obtain ⟨p, rfl⟩ := s y
      exact (l _).mpr ⟨p, rfl, h ⟨p, rfl⟩⟩
  have w : finrank K (U × V) = 2 * finrank K V := by rw [Module.finrank_prod, c]; omega
  have r := π.finrank_range_add_finrank_ker
  have j := i.finrank_range_add_finrank_ker
  rw [p] at j
  have e := π.range.finrank_le
  rw [w] at e
  have a : finrank K π.range = 2 * finrank K V ↔ D.range ≤ L.range := by
    rw [← u, ← w]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h]; simp⟩
  have b : finrank K i.ker = 0 ↔ Function.Injective i := Submodule.finrank_eq_zero.trans LinearMap.ker_eq_bot
  constructor
  · omega
  constructor
  · rw [← a]; omega
  constructor
  · omega
  · rw [← a, ← b]; omega
