import OMAStatements.S_mo_152578
import Mathlib

/-!
(→) an edge u v with c u = i and e (c v) = j = e i would give c u = c v.
(←) put i' = e⁻¹ j ≠ i. If no edge joins the color classes i and i', recoloring the
class i' with color i is still proper and avoids the color i', so G is colorable with
n - 1 colors, contradicting n ≤ χ(G).
-/

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e h i j
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩ hij
    apply c.valid huv
    rw [hu]
    apply e.injective
    rw [hv, hij]
  · intro hij
    by_contra hno
    have hii : i ≠ e.symm j := by
      intro hh
      apply hij
      rw [hh, Equiv.apply_symm_apply]
    have hno' : ∀ u v, G.Adj u v → c u = i → c v = e.symm j → False := by
      intro u v huv hu hv
      apply hno
      refine ⟨u, v, huv, hu, ?_⟩
      rw [hv, Equiv.apply_symm_apply]
    let C : G.Coloring {k : Fin n // ¬ k = e.symm j} := SimpleGraph.Coloring.mk
      (fun v => ⟨if c v = e.symm j then i else c v, by
        split_ifs with hv
        · exact hii
        · exact hv⟩)
      (by
        intro u w huw heq
        have hval := congrArg Subtype.val heq
        simp only at hval
        by_cases hu : c u = e.symm j <;> by_cases hw : c w = e.symm j
        · exact c.valid huw (hu.trans hw.symm)
        · rw [if_pos hu, if_neg hw] at hval
          exact hno' w u huw.symm hval.symm hu
        · rw [if_neg hu, if_pos hw] at hval
          exact hno' u w huw hval hw
        · rw [if_neg hu, if_neg hw] at hval
          exact c.valid huw hval)
    have hcard : Fintype.card {k : Fin n // ¬ k = e.symm j} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hcol := C.colorable
    rw [hcard] at hcol
    have hle := h.trans hcol.chromaticNumber_le
    have hn : n ≤ n - 1 := by exact_mod_cast hle
    have := i.pos
    omega
