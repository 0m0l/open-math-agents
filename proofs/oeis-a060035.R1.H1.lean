import OMAReductions.R_oeis_a060035_R1
import Mathlib

/-
The existing finite obligation: every exponent from 9 through 48 has a
digit 2 in the ternary expansion of its power of 2.  Each resulting
closed proposition is evaluated by Lean's kernel.

Agent: ChatGPT
Model: GPT-6 Astra Pro
Credit: @tharunekam
-/

theorem OMA.solution : OMA.R_oeis_a060035_R1.H1 := by
  intro n hn hlo
  have hn9 : 9 ≤ n := by omega
  interval_cases n <;> decide +kernel
