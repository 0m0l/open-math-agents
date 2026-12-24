import OMAStatements.S_mo_109052
import Mathlib

namespace OMA.Helper
open OMA.S_mo_109052

theorem v4key (f : Int → Bool × Bool) (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n))
    (n : Int) : f n = (false, false) ∨ f n = f 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left; rw [two_mul, hf]
    generalize f m = x
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> rfl
  · right; rw [hf, two_mul, hf]
    generalize f m = x
    generalize f 1 = y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

end OMA.Helper

open OMA.S_mo_109052 in
theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨?_, ⟨rfl, by decide, ?_, ?_⟩, ⟨rfl, by decide, by decide, ?_, ?_⟩⟩
  · intro g h k hk hh
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [Nat.add_sub_cancel, eulerChar]
    constructor
    · intro H
      have : (g : Int) = 1 + (k : Int) * h' := by push_cast at H; linarith
      exact_mod_cast this
    · intro H
      subst H
      push_cast
      ring
  · rintro ⟨a, b⟩
    refine ⟨a, b, ?_⟩
    cases a <;> cases b <;> rfl
  · intro f hf hs
    obtain ⟨n1, h1⟩ := hs (true, false)
    obtain ⟨n2, h2⟩ := hs (false, true)
    rcases OMA.Helper.v4key f hf n1 with e1 | e1 <;>
    rcases OMA.Helper.v4key f hf n2 with e2 | e2
    · rw [h1] at e1; cases e1
    · rw [h1] at e1; cases e1
    · rw [h2] at e2; cases e2
    · rw [h1] at e1; rw [h2, ← e1] at e2; cases e2
  · intro x
    cases x
    · exact ⟨false, 0, rfl⟩
    · exact ⟨false, 1, rfl⟩
    · exact ⟨false, 2, rfl⟩
    · exact ⟨true, 0, rfl⟩
    · exact ⟨true, 1, rfl⟩
    · exact ⟨true, 2, rfl⟩
  · intro f hf hs
    obtain ⟨a, ha⟩ := hs S3.s
    obtain ⟨b, hb⟩ := hs S3.r
    have h1 := hf a b
    have h2 := hf b a
    rw [add_comm, h1, ha, hb] at h2
    exact absurd h2 (by decide)
