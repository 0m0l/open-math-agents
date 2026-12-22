import OMAStatements.S_oeis_a059837

-- Shorter replacement of the merged disproof by @JamesSlash: the statement module already imports
-- Mathlib, and the elaborator's `decide` evaluates the t = 0 instance (value -38, not 0) directly.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a059837.main) :=
  fun h => absurd (h 0) (by decide)
