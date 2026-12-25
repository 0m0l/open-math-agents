import OMAStatements.S_mo_228833

open OMA.S_mo_228833

noncomputable section

private theorem linearInt (g : ℝ → ℝ) (l r a b : ℝ)
    (h : ∀ x, g x = a + b*x) :
    (∫ x in l..r, g x) = (r-l)*a + b*(r^2-l^2)/2 := by
  rw [show g = fun x => a + b*x from funext h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => a*x + b/2*x^2)]
  · ring
  · intro x _
    convert ((hasDerivAt_id' x).const_mul a).add
      (((hasDerivAt_id' x).pow 2).const_mul (b/2)) using 1 <;> first | rfl | (norm_num; ring)
  · exact (by fun_prop : Continuous (fun x : ℝ => a + b*x)).intervalIntegrable _ _

private theorem stiffness (u w : Face) :
    energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  unfold energy areaInt
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  let c := dx u * dx w + dy u * dy w
  rw [linearInt _ _ _ (2*c) (-c) (by intro x; dsimp [c]; ring)]
  dsimp [c]
  ring

private theorem green (u w : Face) : boundaryTerm u w = energy u w := by
  rw [stiffness]
  unfold boundaryTerm
  rw [linearInt _ _ _ (w.left * baseFlux u) ((w.right-w.left)*baseFlux u)
        (by intro x; unfold val dx dy; ring),
      linearInt _ _ _ (w.left * leftFlux u) ((w.top-w.left)*leftFlux u)
        (by intro x; unfold val dx dy; ring),
      linearInt _ _ _ (w.right * rightFlux u) ((w.top-w.right)*rightFlux u)
        (by intro x; unfold val dx dy; ring)]
  unfold baseFlux leftFlux rightFlux dx dy
  ring

private theorem moment (a b c : ℝ) :
    (∫ y in (0 : ℝ)..2, (2-y)*(a*y/2)*(b+c*y)) = a*(2*b+2*c)/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => a/2 * (b*x^2 + (2*c-b)/3*x^3 - c/4*x^4))]
  · ring
  · intro x _
    have d := hasDerivAt_id' x
    convert ((((d.pow 2).const_mul b).add ((d.pow 3).const_mul ((2*c-b)/3))).sub
      ((d.pow 4).const_mul (c/4))).const_mul (a/2) using 1 <;> first | rfl | (norm_num; ring)
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem faceMass (a : ℝ) (w : Face) :
    mass ⟨a,0,0⟩ w = a*(2*w.top+w.left+w.right)/6 := by
  unfold mass areaInt
  let b := (w.left+w.right)/2
  have h (y : ℝ) : (∫ x in (y/2-1)..(1-y/2), val ⟨a,0,0⟩ x y * val w x y) =
      (2-y)*(a*y/2)*(b+dy w*y) := by
    rw [linearInt _ _ _ (a*y/2*(b+dy w*y)) (a*y/2*dx w)
      (by intro x; simp only [val, dx, dy, b]; ring)]
    ring
  simp_rw [h]
  rw [moment]
  dsimp [b, dy]
  ring

private def mode (a : ℝ) : Field := ⟨a,-a,fun _ => 0⟩

private theorem totalMass (a : ℝ) (w : Field) :
    assemble mass (mode a) w = 4*a*(w.north-w.south)/3 := by
  simp only [assemble, mode, cap, faceMass, Fin.sum_univ_four]
  ring

private theorem totalEnergy (a : ℝ) (w : Field) :
    assemble energy (mode a) w = 2*a*(w.north-w.south) := by
  simp only [assemble, mode, cap, stiffness, dx, dy, Fin.sum_univ_four]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_228833.main := by
  refine ⟨?_, ?_, green, fun t => mode (Real.exp ((-3/2)*t)), ?_, ?_⟩
  · intro f
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold val dx dy; ring
    · unfold val dx dy; ring
    · unfold val dx dy; ring
    · intro x y
      constructor
      · unfold val
        convert (((hasDerivAt_id' x).const_mul (dx f)).const_add
          ((f.left+f.right)/2)).add_const (dy f*y) using 1 <;> first | rfl | norm_num
      · unfold val
        convert ((hasDerivAt_id' y).const_mul (dy f)).const_add
          ((f.left+f.right)/2+dx f*x) using 1 <;> first | rfl | norm_num
  · intro w p s i
    constructor <;> simp only [val, cap, dx, dy] <;> ring
  · intro w t
    simp only [totalMass, totalEnergy]
    convert (((((hasDerivAt_id' t).const_mul (-3/2)).exp).const_mul 4).mul_const
      (w.north-w.south)).div_const 3 using 1 <;> first | rfl | (norm_num; ring)
  · intro t
    have hp := Real.exp_pos ((-3/2)*t)
    constructor
    · rw [show boundaryTerm = energy from funext fun u => funext (green u), totalEnergy]
      simp only [mode, sub_neg_eq_add]
      positivity
    · intro i
      simp only [mode, cap, rightFlux, leftFlux, dx, dy]
      linarith
