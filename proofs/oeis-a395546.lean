import OMAStatements.S_oeis_a395546

-- Source: https://oeis.org/A395546
-- Shortens the refutation in #29857.
-- Uses the fixed opposite pair at n = 40 from #247574.
open OMA.S_oeis_a395546

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395546.main) := by
  classical
  intro H
  let c (b : Bool) : Clause3 40 := Sym.replicate 3 (0, b)
  -- Different multisets of three extra clauses yield distinct unsatisfiable formulas.
  let f (t : Sym (Clause3 40) 3) : {F : Formula3SAT5 40 // ¬ Satisfiable F} :=
    ⟨c true ::ₛ c false ::ₛ t, by
      rintro ⟨s, g⟩
      obtain ⟨l, hl, e⟩ := g (c (!s 0)) (by cases s 0 <;> simp [Sym.mem_cons])
      obtain rfl := (Sym.mem_replicate.mp hl).2
      simp at e⟩
  have b := Fintype.card_le_of_injective f (fun u v h => by
    simpa only [f, Sym.cons_inj_right] using congrArg Subtype.val h)
  rw [Fintype.card_subtype_compl] at b
  have h := H 40 (by decide)
  rw [a395546, Nat.card_eq_fintype_card] at h
  generalize Fintype.card { F // Satisfiable F } = x at h b
  norm_num [Sym.card_sym_eq_choose, Nat.choose_eq_descFactorial_div_factorial] at h b
  omega
