import OMAReductions.R_oeis_a230107_R1_H2_R1
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a230107

/-! A bounded certificate: each of the 67 relevant starts reaches 309, as does 3.
The table supplies exponents only; Lean evaluates each equality for the registered step. -/
private def stepsTo309 : ℕ → ℕ
  | 3 => 36
  | 6 => 35
  | 12 => 34
  | 15 => 33
  | 21 => 32
  | 24 => 31
  | 30 => 30
  | 33 => 29
  | 39 => 28
  | 42 => 29
  | 48 => 28
  | 51 => 27
  | 57 => 26
  | 60 => 27
  | 66 => 26
  | 69 => 25
  | 75 => 26
  | 78 => 25
  | 84 => 24
  | 87 => 25
  | 93 => 24
  | 96 => 23
  | 102 => 24
  | 105 => 23
  | 111 => 22
  | 114 => 21
  | 120 => 20
  | 123 => 19
  | 129 => 18
  | 132 => 17
  | 138 => 16
  | 141 => 17
  | 147 => 16
  | 150 => 15
  | 156 => 14
  | 159 => 15
  | 165 => 14
  | 168 => 13
  | 174 => 14
  | 177 => 13
  | 183 => 12
  | 186 => 13
  | 192 => 12
  | 195 => 11
  | 201 => 12
  | 204 => 11
  | 210 => 10
  | 213 => 9
  | 219 => 8
  | 222 => 9
  | 228 => 8
  | 231 => 7
  | 237 => 6
  | 240 => 7
  | 246 => 6
  | 249 => 5
  | 255 => 4
  | 258 => 5
  | 264 => 4
  | 267 => 3
  | 273 => 4
  | 276 => 3
  | 282 => 2
  | 285 => 3
  | 291 => 2
  | 294 => 1
  | 300 => 2
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a230107_R1_H2_R1.H1 := by
  intro n hn hle h3 h9
  refine ⟨stepsTo309 n, 36, ?_⟩
  interval_cases n <;> first | omega | decide
