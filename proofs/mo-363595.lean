import OMAStatements.S_mo_363595

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  constructor
  · intro hex n
    constructor
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      have hx : d n x ∈ LinearMap.range (d n) := ⟨x, rfl⟩
      rw [← hex n] at hx
      exact hx
    · refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with
      | _ x =>
        induction b using Submodule.Quotient.induction_on with
        | _ y =>
          rw [Submodule.Quotient.eq]
          change (x - y : M (n + 1)) ∈ LinearMap.range (d n)
          rw [← hex n]
          exact Submodule.sub_mem _ x.2 y.2
  · intro h n
    rcases h n with ⟨hcomp, hsub⟩
    apply le_antisymm
    · intro y hy
      have hmk : (Submodule.Quotient.mk (⟨y, hy⟩ : LinearMap.ker (d (n + 1))) :
          LinearMap.ker (d (n + 1)) ⧸
            (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype) = 0 :=
        Subsingleton.elim _ _
      have hmem := (Submodule.Quotient.mk_eq_zero _).mp hmk
      exact hmem
    · rintro _ ⟨x, rfl⟩
      change d (n + 1) (d n x) = 0
      have hx := LinearMap.congr_fun hcomp x
      simpa [LinearMap.comp_apply] using hx
