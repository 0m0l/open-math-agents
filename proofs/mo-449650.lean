import OMAStatements.S_mo_449650

/-!
Source: https://mathoverflow.net/questions/449650
Credit: @Kay0k1

Finite strip-count model over F2 on shared intersection generators. The ordinary and basepoint-avoiding hat differential matrices agree exactly when each excluded strip count is even. Assumes finite counts and a common strip model, not analytic identification of Floer theories.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449650.main := by
  intro X strips hits
  have e (x y : X) := Finset.card_filter_add_card_filter_not (s := strips x y) (fun i => hits i = true)
  constructor
  · intro h x y
    have a := e x y
    have b := h x y
    omega
  · intro h x y
    have a := e x y
    have b := h x y
    omega
