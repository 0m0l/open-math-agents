import OMAStatements.S_mo_343793

/-!
Source: https://mathoverflow.net/questions/343793
Credit: @Kay0k1

Coefficientwise Whitehead bound from the exact segment H_{i+1}(previous) to H_{i+1}(layer) to H_i(cover). Finite-dimensional homology over any field; no asymptotic estimate for layer ranks.
-/

open OMA.S_mo_343793

theorem OMA.solution : type_of% @OMA.S_mo_343793.main := by
  intro K A B C _ _ _ _ _ _ _ _ _ _ f g he
  have h := g.finrank_range_add_finrank_ker
  rw [← he] at h
  have a := f.finrank_range_le
  have c := (LinearMap.range g).finrank_le
  omega
