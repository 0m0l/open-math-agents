import OMAStatements.S_mo_419638

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_419638.main := by
  intro W hW ⟨V, hV⟩
  have hW_not_small : ¬ Small.{0} W := by
    intro hsmall
    apply hW
    obtain ⟨α, ⟨e⟩⟩ := hsmall
    refine ⟨ZFSet.range (fun a : α => (e.symm a).1), ?_⟩
    intro y
    rw [ZFSet.mem_range]
    constructor
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
    · rintro ⟨a, rfl⟩
      exact (e.symm a).2
  have hW_ge : Cardinal.univ.{0, 1} ≤ #W := by
    by_contra hlt
    push Not at hlt
    exact hW_not_small (Cardinal.small_iff_lift_mk_lt_univ.mpr (by simpa using hlt))
  have hV_le : #V ≤ #ZFSet.{0} := Cardinal.mk_subtype_le V
  have hZF_le : #ZFSet.{0} ≤ Cardinal.univ.{0, 1} := by
    have hcov : (Set.univ : Set ZFSet.{0}) = ⋃ o : Ordinal.{0}, {x : ZFSet.{0} | x.rank ≤ o} := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨x.rank, le_rfl⟩
    have h1 : #ZFSet.{0} = #(⋃ o : Ordinal.{0}, {x : ZFSet.{0} | x.rank ≤ o}) := by
      rw [← hcov]
      exact (Cardinal.mk_univ (α := ZFSet.{0})).symm
    rw [h1]
    have hord : #Ordinal.{0} ≤ Cardinal.univ.{0, 1} := by
      rw [Cardinal.mk_ordinal]
    calc #(⋃ o : Ordinal.{0}, {x : ZFSet.{0} | x.rank ≤ o})
        ≤ Cardinal.sum (fun o : Ordinal.{0} => #{x : ZFSet.{0} | x.rank ≤ o}) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Ordinal.{0} => Cardinal.univ.{0, 1}) := by
          apply Cardinal.sum_le_sum
          intro o
          have hsmall_vN : Small.{0} {x : ZFSet.{0} | x ∈ ZFSet.vonNeumann (Order.succ o)} := by
            obtain ⟨p, hp⟩ := Quotient.exists_rep (ZFSet.vonNeumann (Order.succ o))
            have hsurj : Function.Surjective (fun a : p.Type =>
                (⟨ZFSet.mk (p.Func a), by
                  show ZFSet.mk (p.Func a) ∈ ZFSet.vonNeumann (Order.succ o)
                  rw [← hp]
                  exact ⟨a, PSet.Equiv.refl _⟩⟩ : {x : ZFSet.{0} | x ∈ ZFSet.vonNeumann (Order.succ o)})) := by
              rintro ⟨x, hx⟩
              obtain ⟨q, rfl⟩ := Quotient.exists_rep x
              rw [← hp] at hx
              obtain ⟨a, ha⟩ := hx
              refine ⟨a, Subtype.ext ?_⟩
              exact Quotient.sound ha.symm
            exact small_of_surjective hsurj
          have hsmall : Small.{0} {x : ZFSet.{0} | x.rank ≤ o} := by
            have hsub : {x : ZFSet.{0} | x.rank ≤ o} ⊆ {x : ZFSet.{0} | x ∈ ZFSet.vonNeumann (Order.succ o)} := by
              intro x hx
              simp only [Set.mem_ofPred_eq] at hx ⊢
              rw [ZFSet.mem_vonNeumann]
              exact Order.lt_succ_of_le hx
            exact small_subset hsub
          exact le_of_lt (by simpa using Cardinal.small_iff_lift_mk_lt_univ.mp hsmall)
      _ = #Ordinal.{0} * Cardinal.univ.{0, 1} := by
          rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ Cardinal.univ.{0, 1} * Cardinal.univ.{0, 1} := by
          gcongr
      _ = Cardinal.univ.{0, 1} := Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_univ)
  exact not_lt_of_ge (hV_le.trans (hZF_le.trans hW_ge)) hV
