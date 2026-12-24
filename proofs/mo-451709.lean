import OMAStatements.S_mo_451709
import Mathlib.Data.Nat.Find

open OMA.S_mo_451709

theorem OMA.solution : type_of% @OMA.S_mo_451709.main := by
  classical
  intro S Proof neg inv
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rintro ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hylt⟩⟩
    rw [inv s] at hylt
    exact (Nat.lt_asymm (hxlt y hy)) (hylt x hx)
  · intro existsProof disjoint s
    let x := Nat.find (existsProof s)
    let y := Nat.find (existsProof (neg s))
    have hx : Proof x s := Nat.find_spec (existsProof s)
    have hy : Proof y (neg s) := Nat.find_spec (existsProof (neg s))
    have hne : x ≠ y := by
      intro h
      exact disjoint x s ⟨hx, h.symm ▸ hy⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨x, hx, fun z hz => lt_of_lt_of_le h (Nat.find_min' _ hz)⟩
    · right
      refine ⟨y, hy, ?_⟩
      rw [inv s]
      exact fun z hz => lt_of_lt_of_le h (Nat.find_min' _ hz)
  · intro s c
    rintro ⟨x, hxc, hx⟩ hcy
    exact ⟨x, hx, fun y hy => lt_of_lt_of_le hxc (hcy y hy)⟩
