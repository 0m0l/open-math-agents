import OMAStatements.S_mo_366570
open OMA.S_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  let A := b x (b y z) + b y (b z x) + b z (b x y)
  let D := b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)
  let E := c x (c y z) + c y (c z x) + c z (c x y)
  have h := ((hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id 0).smul_const D)).add (((hasDerivAt_id 0).pow 2).smul_const E)
  have heq : (fun t : ℝ => jac b c t x y z) = (fun t : ℝ => A + t • D + t^2 • E) := by
    funext t
    ext i
    simp only [jac, deform, A, D, E, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  simpa [D, Pi.add_def] using h