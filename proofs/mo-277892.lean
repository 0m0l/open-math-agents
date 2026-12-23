import OMAStatements.S_mo_277892
import Mathlib

-- Problem: mo-277892
-- Upstream: https://mathoverflow.net/questions/277892
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_277892
open OMA.S_mo_277892

abbrev X (m : ℤ) (i : ℕ) (k : ℤ) := PLift (i = 1 ∧ k ≤ m - 2) → ℤ

def shift (m : ℤ) (i : ℕ) (k : ℤ) : X m i (k - 1) →+ X m i k where
  toFun f h := f ⟨⟨h.down.1, by have := h.down.2; omega⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def exampleSeq (m : ℤ) : HyperplaneCohomSeq where
  HX := X m
  HXH i k := (shift m (i + 1) k).ker
  addX _ _ := inferInstance
  addXH _ _ := inferInstance
  mulH := shift m
  res _ _ := 0
  conn i k := (shift m (i + 1) k).ker.subtype
  exact_X i k x := by
    refine iff_of_true rfl ?_
    by_cases h : i = 1 ∧ k ≤ m - 2
    · exact ⟨fun _ => x ⟨h⟩, by funext a; congr 1⟩
    · exact ⟨0, by funext a; exact (h a.down).elim⟩
  exact_XH i k y := by
    constructor
    · intro h
      exact ⟨0, Subtype.ext h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  exact_conn i k z := by
    constructor
    · intro h
      exact ⟨⟨z, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property

end OMA.Aux_mo_277892

open OMA.Aux_mo_277892

theorem OMA.solution : type_of% @OMA.S_mo_277892.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S m h i hi y
    let _ : ∀ i k, AddCommGroup (S.HX i k) := S.addX
    let _ : ∀ i k, AddCommGroup (S.HXH i k) := S.addXH
    have hz : ∀ z : S.HX (i + 1) (m - i - 1), z = (S.addX _ _).zero := by
      rw [show m - (i : ℤ) - 1 = m - ↑(i + 1) by omega]
      exact h (i + 1) (by omega)
    obtain ⟨x, rfl⟩ := (S.exact_XH i _ y).mp (hz _)
    rw [h i hi x]
    exact (S.res i _).map_zero'
  · intro S m
    let _ : ∀ i k, AddCommGroup (S.HX i k) := S.addX
    let _ : ∀ i k, AddCommGroup (S.HXH i k) := S.addXH
    constructor
    · intro h i hi
      refine ⟨fun x => (S.exact_X i _ x).mp (h i hi _), ?_⟩
      intro a b hab
      apply sub_eq_zero.mp
      obtain ⟨y, hy⟩ := (S.exact_conn i (m - 1 - i) (a - b)).mp (by
        rw [map_sub, hab, sub_self]; rfl)
      rw [← hy, h i hi y]
      exact (S.conn i _).map_zero'
    · intro h i hi y
      obtain ⟨sur, inj⟩ := h i hi
      obtain ⟨x, rfl⟩ := (S.exact_XH i _ y).mp (inj (by
        exact ((S.exact_conn i _ _).mpr ⟨y, rfl⟩).trans (S.mulH _ _).map_zero'.symm))
      exact (S.exact_X i _ x).mpr (sur x)
  · intro m
    refine ⟨exampleSeq m, ?_, ?_, ?_⟩
    · intro i hi x
      funext a
      obtain ⟨e, l⟩ := a.down
      omega
    · intro h
      have e := h 1 le_rfl (fun _ => 1)
      have bad : (1 : ℤ) = 0 := congrFun e ⟨⟨rfl, by omega⟩⟩
      omega
    · intro i hi y
      apply Subtype.ext
      funext a
      have := a.down.1
      omega
