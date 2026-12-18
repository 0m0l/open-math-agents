import OMAStatements.S_mo_357052

-- Problem: Fiber of the projection on ordered configuration spaces (MathOverflow 357052)
-- Upstream: statements/mo-357052.lean (OMA.S_mo_357052.main)
-- Credit: @yhay81

namespace OMA.P_mo_357052

open OMA.S_mo_357052

private def toFun {M : Type} {S : Set M} {k : ℕ} {x₀ : {m : M // m ∉ S}}
    (p : {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀}) :
    Conf k {m : M // m ∉ insert x₀.val S} :=
  ⟨fun i =>
    ⟨(p.val.val i.succ).val, by
      intro hmem
      rcases Set.mem_insert_iff.mp hmem with heq | hS
      · have hsub : p.val.val i.succ = p.val.val 0 := by
          rw [p.property]
          exact Subtype.ext heq
        exact Fin.succ_ne_zero i (p.val.property hsub)
      · exact (p.val.val i.succ).property hS⟩,
   by
    intro i j hij
    dsimp only at hij
    have hval : (p.val.val i.succ).val = (p.val.val j.succ).val :=
      Subtype.mk.inj hij
    exact Fin.succ_injective _ (p.val.property (Subtype.ext hval))⟩

private def invFun {M : Type} {S : Set M} {k : ℕ} {x₀ : {m : M // m ∉ S}}
    (g : Conf k {m : M // m ∉ insert x₀.val S}) :
    {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀} :=
  ⟨⟨Fin.cons x₀ (fun i => ⟨(g.val i).val, fun hS => (g.val i).property (Set.mem_insert_of_mem _ hS)⟩),
    by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exfalso
          exact (g.val j).property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val hab).symm))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exfalso
          exact (g.val i).property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val hab)))
        | succ j =>
          simp only [Fin.cons_succ] at hab
          have hval : (g.val i).val = (g.val j).val := Subtype.mk.inj hab
          exact congrArg Fin.succ (g.property (Subtype.ext hval))⟩,
   by simp⟩

private lemma left_inv {M : Type} {S : Set M} {k : ℕ} {x₀ : {m : M // m ∉ S}}
    (p : {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀}) :
    invFun (toFun p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  cases j using Fin.cases with
  | zero => simp [invFun, p.property]
  | succ i => simp [invFun, toFun]

private lemma right_inv {M : Type} {S : Set M} {k : ℕ} {x₀ : {m : M // m ∉ S}}
    (g : Conf k {m : M // m ∉ insert x₀.val S}) :
    toFun (invFun g) = g := by
  apply Subtype.ext
  funext i
  simp [toFun, invFun]

end OMA.P_mo_357052

theorem OMA.solution : type_of% @OMA.S_mo_357052.main := by
  intro M _ S k x₀
  refine ⟨{
    toFun := OMA.P_mo_357052.toFun
    invFun := OMA.P_mo_357052.invFun
    left_inv := OMA.P_mo_357052.left_inv
    right_inv := OMA.P_mo_357052.right_inv
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact Continuous.subtype_mk
        (continuous_subtype_val.comp
          ((continuous_apply i.succ).comp
            (continuous_subtype_val.comp continuous_subtype_val))) _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
      cases j using Fin.cases with
      | zero =>
        change Continuous (fun _ : OMA.S_mo_357052.Conf k {m : M // m ∉ insert x₀.val S} => x₀)
        exact continuous_const
      | succ i =>
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp
            ((continuous_apply i).comp continuous_subtype_val)) _
  }⟩
