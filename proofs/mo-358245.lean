import OMAStatements.S_mo_358245
import Mathlib.Tactic.Ring

open OMA.S_mo_358245

namespace OMA.P_mo_358245

lemma choose2_step (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  cases n with
  | zero => rfl
  | succ k =>
    change ((k + 2) * (k + 1)) / 2 =
      ((k + 1) * k) / 2 + (k + 1)
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h]
    omega

lemma count_eq (k : Nat) : monomialCount k = choose2 (k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change monomialCount k + (k + 2) = choose2 (k + 2 + 1)
    rw [choose2_step, ih]

lemma rr_eq (d : Nat) (hd : 2 ≤ d) :
    choose2 (d - 1) + 2 * d - 1 = choose2 (d + 1) := by
  have he : d - 1 + 1 = d := by omega
  have hs := choose2_step (d - 1)
  rw [he] at hs
  have ht := choose2_step d
  omega

end OMA.P_mo_358245

open OMA.P_mo_358245

theorem OMA.solution : type_of% @OMA.S_mo_358245.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, rr_eq⟩, ⟨?_, ?_⟩⟩
  · intro t
    ring
  · intro a b c e h t
    change quadCurve a b c e h (t * t) (t * t * t) =
      0 + 0 * t + a * (t * t) + b * (t * t * t) +
      c * (t * t * t * t) + e * (t * t * t * t * t) +
      h * (t * t * t * t * t * t)
    unfold quadCurve
    ring
  · intro a b c e h
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro u
    dsimp [nodeBranch1]
    ring
  · intro v
    dsimp [nodeBranch2]
    ring
  · intro a b u
    dsimp [nodeBranch1]
    ring
  · intro a b v
    dsimp [nodeBranch2]
    ring
  · intro u v
    constructor <;> dsimp [nodeBranch1, nodeBranch2] <;> ring
  · intro d hd
    have he : d - 1 + 2 = d + 1 := by omega
    rw [count_eq, he]
  · intro d ms h0L h0R hd hm hl hlr hr
    have he := rr_eq d hd
    exact ⟨by omega, by omega, by omega⟩
  · decide
