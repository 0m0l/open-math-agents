import OMAStatements.S_mo_227370

theorem OMA.solution : type_of% @OMA.S_mo_227370.main := by
  intro V G k
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => ⟨(c v).val / 2, by omega⟩, fun i => ?_⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v.1).val % 2, by omega⟩) ?_⟩
    intro u w hadj hmod
    have hne : c u.1 ≠ c w.1 := c.valid hadj
    have hu : (c u.1).val / 2 = i.val := by
      have := u.2
      exact congrArg Fin.val this
    have hw : (c w.1).val / 2 = i.val := by
      have := w.2
      exact congrArg Fin.val this
    have hrem : (c u.1).val % 2 = (c w.1).val % 2 := congrArg Fin.val hmod
    apply hne
    exact Fin.ext (by omega)
  · rintro ⟨p, hp⟩
    let f : ∀ i : Fin k, (G.induce {v : V | p v = i}).Coloring (Fin 2) :=
      fun i => Classical.choice (hp i)
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨2 * (p v).val + (f (p v) ⟨v, rfl⟩).val, by
        have h1 := (p v).isLt
        have h2 := (f (p v) ⟨v, rfl⟩).isLt
        omega⟩) ?_⟩
    intro u w hadj heq
    have hval : 2 * (p u).val + (f (p u) ⟨u, rfl⟩).val =
        2 * (p w).val + (f (p w) ⟨w, rfl⟩).val := congrArg Fin.val heq
    have hpu : (p u).val = (p w).val := by
      have h1 := (f (p u) ⟨u, rfl⟩).isLt
      have h2 := (f (p w) ⟨w, rfl⟩).isLt
      omega
    have hp_eq : p u = p w := Fin.ext hpu
    have hcol_val : (f (p u) ⟨u, rfl⟩).val = (f (p w) ⟨w, rfl⟩).val := by omega
    have hne : f (p u) ⟨u, rfl⟩ ≠ f (p u) ⟨w, hp_eq.symm⟩ :=
      (f (p u)).valid hadj
    apply hne
    apply Fin.ext
    rw [hcol_val]
    have hfw : ∀ (iw : Fin k) (heq : p u = iw),
        (f iw ⟨w, heq.symm.trans hp_eq |>.symm⟩).val = (f (p u) ⟨w, hp_eq.symm⟩).val := by
      rintro iw rfl
      rfl
    exact hfw (p w) hp_eq
