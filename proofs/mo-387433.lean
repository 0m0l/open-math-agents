import OMAStatements.S_mo_387433
import Mathlib

/-!
Christian Remling's argument in the March 26, 2021 comment on
https://mathoverflow.net/questions/387433 (see also review #158874).
Apply the square subsequence map both before and after a single shift.
-/

open OMA.S_mo_387433 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387433.main) := by
  classical
  rintro ⟨L, hlim, hshift, hpow⟩
  let ind (p : ℕ+ → Prop) : Linf :=
    ⟨fun n => if p n then 1 else 0, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      by_cases h : p n <;> simp [h]⟩⟩
  let a := ind (fun n => IsSquare (n : ℕ))
  let b := ind (fun n => IsSquare (↑(n + 1) : ℕ))
  let c := ind (fun _ => True)
  have hs : L b = L a := hshift a b (fun _ => rfl)
  have ha : L c = L a := hpow 2 (by decide) a c fun n => by
    have h : IsSquare ((n : ℕ) ^ 2) := ⟨n, sq _⟩
    simp [a, c, ind, h]
  have hb : L 0 = L b := hpow 2 (by decide) b 0 fun n => by
    have h : ¬ IsSquare ((n : ℕ) ^ 2 + 1) := by
      rintro ⟨m, hm⟩
      rcases le_or_gt m (n : ℕ) with h | h
      · nlinarith [Nat.mul_self_le_mul_self h]
      · nlinarith [n.pos, Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)]
    simp [b, ind, h]
  have hc : L c = 1 := hlim c 1 (by simp [c, ind])
  rw [map_zero, hs, ← ha, hc] at hb
  exact zero_ne_one hb
