import OMAStatements.S_mo_239891
import Mathlib
open OMA.S_mo_239891
theorem OMA.solution : type_of% @OMA.S_mo_239891.main := by
  intro q _ hq
  dsimp only
  let n := q-1
  have hn : 1 < n := by dsimp [n]; omega
  let a : Fin n := ⟨0, by omega⟩
  let x : L n := ⟨fun i => 1 - (if i = a then (n : ℤ) else 0), by simp [Finset.sum_sub_distrib]⟩
  have hx (i : Fin n) : (x.val i : ZMod n) = 1 := by
    change ((1 - (if i = a then (n : ℤ) else 0) : ℤ) : ZMod n) = 1
    split_ifs <;> simp
  haveI : Fact (1 < n) := ⟨hn⟩
  have hnot (y : L n) (hy : sameClass n x y) (hz : ∀ i, y.val i = 0) : False := by
    obtain ⟨z,hz'⟩ := hy
    have h := hz' a
    rw [hz a, sub_zero] at h
    have H := congrArg (fun t : ℤ => (t : ZMod n)) h
    simp [hx] at H
  refine ⟨x, hx, fun i j => by simp [hx], fun h => hnot _ h (fun _ => rfl), ?_⟩
  rintro ⟨y,hy,hd⟩
  have hc (i : Fin n) : y.val i = y.val a := sub_eq_zero.mp (hd i a)
  have H := y.property
  simp_rw [hc] at H
  simp at H
  exact hnot y hy (fun i => by rw [hc]; rcases H with H|H <;> omega)
