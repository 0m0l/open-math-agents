import OMAStatements.S_mse_1197076

open OMA.S_mse_1197076

/-- Use the discrete two-element group acting on its indiscrete copy, as in
Genbox's original counterexample. Every pair of points in the source of a
local trivialization is inseparable, while its group coordinate separates points. -/
theorem OMA.solution : type_of% @OMA.S_mse_1197076.main := by
  intro claim
  let G := Multiplicative (ZMod 2)
  let E := ULift.{0} G
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : TopologicalSpace E := ⊤
  let _ : IndiscreteTopology E := ⟨rfl⟩
  let _ : MulAction G E :=
    { smul := fun g x => ⟨g * x.down⟩
      one_smul := fun x => by cases x; simp
      mul_smul := fun g h x => congrArg (fun y : G => (⟨y⟩ : E)) (mul_assoc g h x.down) }
  let _ : ContinuousSMul G E := ⟨continuous_of_indiscreteTopology⟩
  let e : E := ⟨1⟩
  have contractible : IsWeaklyContractible E := by
    refine ⟨⟨e⟩, fun n f => ⟨e, ⟨?_⟩⟩⟩
    exact {
      toFun := fun x => if x.1 = 0 then f x.2 else e
      continuous_toFun := continuous_of_indiscreteTopology
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
  have free (g : G) (x : E) (h : g • x = x) : g = 1 := by
    have eq : g * x.down = x.down := congrArg ULift.down h
    simpa using eq
  obtain ⟨U, _, hb, φ, _⟩ := claim G E contractible free (Quotient.mk _ e)
  let u : U := ⟨_, hb⟩
  let g : G := Multiplicative.ofAdd (1 : ZMod 2)
  apply (show (1 : G) ≠ g by decide)
  have h := (Inseparable.all (φ.symm (u, 1)) (φ.symm (u, g))).map φ.continuous
  simpa using (h.map continuous_snd).eq
