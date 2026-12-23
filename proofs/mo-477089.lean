import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089

private def color (n : ℕ) : (ℤ × ℤ) →+ ZMod n where
  toFun p := (p.1 : ZMod n) + 2 * (p.2 : ZMod n)
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]; ring

private lemma tile (n : ℕ) (s : Finset (ℤ × ℤ))
    (h : ∀ r : ZMod n, ∃! p : ↥s, color n p = r) :
    ∃ L : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! q : (ℤ × ℤ) × (ℤ × ℤ),
      q.1 ∈ L ∧ q.2 ∈ s ∧ q.1 + q.2 = z := by
  refine ⟨(color n).ker, fun z => ?_⟩
  obtain ⟨p, hp, hu⟩ := h (color n z)
  refine ⟨(z - p.val, p.val), ⟨?_, p.property, sub_add_cancel ..⟩, ?_⟩
  · change color n (z - p.val) = 0
    simp [hp]
  · rintro ⟨a,b⟩ ⟨ha,hb,rfl⟩
    change color n a = 0 at ha
    have e := hu ⟨b,hb⟩ (by simp [ha])
    have eb : b = p.val := congrArg Subtype.val e
    simp [eb]

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · apply tile 5 plus
    unfold ExistsUnique
    decide +revert +kernel
  · apply tile 7 rosette
    unfold ExistsUnique
    decide +revert +kernel
