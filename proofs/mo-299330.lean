import OMAStatements.S_mo_299330

open OMA.S_mo_299330

private lemma mirror_mirror {I : Type} (d : Disk I) : mirror (mirror d) = d := by
  cases d
  simp [mirror]

private lemma continuous_mirror (I : Type) : Continuous (@mirror I) := by
  have hdom : Continuous (fun d : Disk I => (d.c, d.r)) := continuous_induced_dom
  rw [continuous_induced_rng]
  exact hdom.fst.neg.prodMk hdom.snd

private def oppAlgebra {X : Type*} [TopologicalSpace X] (A : Algebra X) : Algebra X where
  op d v := A.op (mirror d) v
  cont I _ := (A.cont I).comp ((continuous_mirror I).prodMap continuous_id)
  unitLaw d v hc hr := A.unitLaw (mirror d) v (by simp [mirror, hc]) hr
  relabel e d z v hc hr :=
    A.relabel e (mirror d) (mirror z) v
      (fun i => by simp [mirror, hc i])
      hr
  substLaw d f z v hc hr :=
    A.substLaw (mirror d) (fun i => mirror (f i)) (mirror z) v
      (by intro i j; simp [mirror, hc]; ring) hr

theorem OMA.solution : type_of% @OMA.S_mo_299330.main := by
  intro X _ A
  refine ⟨oppAlgebra A.toAlgebra, fun _ _ => rfl, ?_⟩
  refine ⟨{
    toFun := A.gen
    invFun := A.gen
    left_inv := A.square
    right_inv := A.square
    continuous_toFun := A.continuous_gen
    continuous_invFun := A.continuous_gen
    preserves := fun d v => (A.eval_equivariant d v).symm
    reflects := fun d v => by
      change A.gen (A.op (mirror d) v) = A.op d (A.gen ∘ v)
      rw [← A.eval_equivariant (mirror d) v, mirror_mirror]
  }, fun _ => rfl, fun _ => rfl⟩
