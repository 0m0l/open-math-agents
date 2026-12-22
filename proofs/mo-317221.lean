import OMAStatements.S_mo_317221

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  rcases n with _ | n
  · omega
  · have h1 := hstep n
    have h2 := hprev n (by omega)
    omega
