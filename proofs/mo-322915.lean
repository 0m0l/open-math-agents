import OMAStatements.S_mo_322915

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_322915
open scoped unitInterval Topology

private theorem discrete_group (X : Type) [TopologicalSpace X] [DiscreteTopology X]
    (x : X) (n : ℕ) : Subsingleton (HomotopyGroup (Fin (n+1)) X x) := by
  let N := Fin (n+1)
  have point (f : GenLoop N X x) (z : N → I) : f z = x :=
    (PreconnectedSpace.constant inferInstance f.val.continuous (x := z) (y := fun _ => 0)).trans
      (f.property _ ⟨(0 : Fin (n+1)), Or.inl rfl⟩)
  letI : Subsingleton (GenLoop N X x) :=
    ⟨fun f g => GenLoop.ext f g fun z => (point f z).trans (point g z).symm⟩
  change Subsingleton (Quotient (GenLoop.Homotopic.setoid N x))
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_322915.main := by
  classical
  refine ⟨Unit, Bool, inferInstance, inferInstance, (), false, ?_, ?_⟩
  · intro n
    letI := discrete_group Unit () n
    letI := discrete_group Bool false n
    letI := uniqueOfSubsingleton (1 : HomotopyGroup (Fin (n+1)) Unit ())
    letI := uniqueOfSubsingleton (1 : HomotopyGroup (Fin (n+1)) Bool false)
    exact ⟨MulEquiv.ofUnique⟩
  · rintro ⟨e⟩
    let c (b : Bool) : Classes Bool := Quotient.mk (freeRel Bool) (ContinuousMap.const S3 b)
    have he : c false = c true := e.symm.injective (Subsingleton.elim _ _)
    obtain ⟨H⟩ := (Quotient.exact he : ContinuousMap.Homotopic
      (ContinuousMap.const S3 false) (ContinuousMap.const S3 true))
    let x : S3 := ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere, dist_zero_right]⟩
    have hc : Continuous (fun t : I => H (t, x)) := H.continuous.comp (continuous_id.prodMk continuous_const)
    have bad := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
    simpa [H.apply_zero, H.apply_one] using bad
