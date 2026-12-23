import OMAStatements.S_oeis_a357127

-- The merged disproof by @agchua gives the counterexample.
-- Both 16 and 18 have sequence value 1, but their gcd condition fails.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := by
  intro h
  have pair := h.2 16 18
  revert pair
  decide +kernel
