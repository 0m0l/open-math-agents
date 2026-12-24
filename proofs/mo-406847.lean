import OMAStatements.S_mo_406847

/-!
Source: https://mathoverflow.net/questions/406847
Credit: @Kay0k1

Flat rank-one complex local system in a moving frame. Compute the Gauss-Manin derivative in flat coordinates and recover the connection coefficient in the moving frame by the product rule. No construction of the cohomology bundle.
-/

open OMA.S_mo_406847

theorem OMA.solution : type_of% @OMA.S_mo_406847.main := by
  intro e c t de dc he hc hn
  change deriv (c * e) t / e t = _
  rw [(hc.mul he).deriv]
  field_simp
