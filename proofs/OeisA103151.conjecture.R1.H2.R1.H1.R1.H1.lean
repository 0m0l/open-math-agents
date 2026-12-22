import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Step `OeisA103151.conjecture.R1.H2.R1.H1.R1.H1`: for `4 <= n <= 120` with `n = 2 [MOD 3]`,
`n - 1` composite and `n` even, the Lemoine count `a n` is at least one.

In fact every `n` in the range has a witness prime `p`, tabulated in `pw` and certified by
`decide`; `Finset.card_pos` then gives `0 < a n`.
-/

namespace OMA.A103151

open Finset Nat

def pw : Nat -> Nat
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 5
  | 8 => 3
  | 9 => 3
  | 10 => 5
  | 11 => 3
  | 12 => 3
  | 13 => 5
  | 14 => 3
  | 15 => 7
  | 16 => 5
  | 17 => 3
  | 18 => 3
  | 19 => 5
  | 20 => 5
  | 21 => 3
  | 22 => 7
  | 23 => 3
  | 24 => 3
  | 25 => 5
  | 26 => 3
  | 27 => 7
  | 28 => 5
  | 29 => 3
  | 30 => 7
  | 31 => 5
  | 32 => 3
  | 33 => 3
  | 34 => 5
  | 35 => 5
  | 36 => 3
  | 37 => 7
  | 38 => 3
  | 39 => 3
  | 40 => 5
  | 41 => 5
  | 42 => 3
  | 43 => 7
  | 44 => 3
  | 45 => 19
  | 46 => 5
  | 47 => 3
  | 48 => 7
  | 49 => 5
  | 50 => 11
  | 51 => 3
  | 52 => 11
  | 53 => 3
  | 54 => 3
  | 55 => 5
  | 56 => 3
  | 57 => 3
  | 58 => 5
  | 59 => 3
  | 60 => 7
  | 61 => 5
  | 62 => 11
  | 63 => 7
  | 64 => 11
  | 65 => 11
  | 66 => 3
  | 67 => 11
  | 68 => 3
  | 69 => 13
  | 70 => 5
  | 71 => 3
  | 72 => 3
  | 73 => 5
  | 74 => 5
  | 75 => 7
  | 76 => 7
  | 77 => 3
  | 78 => 3
  | 79 => 5
  | 80 => 5
  | 81 => 3
  | 82 => 7
  | 83 => 5
  | 84 => 3
  | 85 => 7
  | 86 => 3
  | 87 => 13
  | 88 => 5
  | 89 => 3
  | 90 => 7
  | 91 => 5
  | 92 => 3
  | 93 => 3
  | 94 => 5
  | 95 => 5
  | 96 => 7
  | 97 => 7
  | 98 => 3
  | 99 => 3
  | 100 => 5
  | 101 => 3
  | 102 => 3
  | 103 => 5
  | 104 => 5
  | 105 => 7
  | 106 => 7
  | 107 => 11
  | 108 => 3
  | 109 => 11
  | 110 => 5
  | 111 => 13
  | 112 => 7
  | 113 => 17
  | 114 => 3
  | 115 => 17
  | 116 => 3
  | 117 => 3
  | 118 => 5
  | 119 => 3
  | 120 => 7
  | _ => 3

set_option maxRecDepth 400000 in
set_option maxHeartbeats 8000000 in
theorem wok1 : ∀ m ∈ Finset.Icc 4 120,
    pw m ∈ Finset.range (m + 1) ∧
      (Nat.Prime (pw m) ∧ pw m ≠ 2 ∧ 2 * pw m < 2 * m + 1 ∧ Nat.Prime (2 * m + 1 - 2 * pw m)) := by
  decide

end OMA.A103151

open Finset Nat OMA.A103151

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h120 hm hp he
  obtain ⟨hmem, hcond⟩ := wok1 n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpos : 0 < Finset.card (Finset.filter (fun p : Nat =>
        Nat.Prime p ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ Nat.Prime (2 * n + 1 - 2 * p))
      (Finset.range (n + 1))) :=
    Finset.card_pos.mpr ⟨pw n, Finset.mem_filter.mpr ⟨hmem, hcond⟩⟩
  have hsum : OeisA103151.a n = Finset.card (Finset.filter (fun p : Nat =>
        Nat.Prime p ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ Nat.Prime (2 * n + 1 - 2 * p))
      (Finset.range (n + 1))) := rfl
  rw [hsum]
  omega
