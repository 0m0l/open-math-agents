import OMAStatements.S_mo_106501

open OMA.S_mo_106501

-- Read off coordinates 0, 3 of s t and coordinates 2, 4 of s (fibreCup t t) = cup (s t) (s t) for t = (0, 1);
-- one simp normalizes all four, substituting gives x1 * x1 = 0 and 2 * x1 + 1 = 0, which nlinarith refutes.
theorem OMA.solution : type_of% @OMA.S_mo_106501.main := fun ⟨s, hs, hm⟩ => by
  have h0 := congrFun (hs ![0,1]) 0
  have h1 := congrFun (hs ![0,1]) 1
  have h2 := congrFun (hm ![0,1] ![0,1]) 2
  have h4 := congrFun (hm ![0,1] ![0,1]) 4
  simp [fibreCup, cup, restrict, ← Matrix.zero_empty] at h0 h1 h2 h4
  simp only [h0, h1] at h2 h4
  nlinarith
