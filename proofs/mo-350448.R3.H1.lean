import OMAReductions.R_mo_350448_R3

-- MO 350448, reduction R3.H1: the parabola over a finite field of odd
-- characteristic is a Sidon set of field size in the additive square.
-- Proof copied verbatim from the reduction file (quadratic_graph).
-- Credit: @jeonbik

open OMA.S_mo_350448

theorem OMA.solution : OMA.R_mo_350448_R3.H1 := by
  intro F _ _ htwo
  classical
  let f : F ↪ Multiplicative (F × F) :=
    ⟨fun x => Multiplicative.ofAdd (x, x ^ 2), by
      intro x y h
      exact congrArg (fun t : Multiplicative (F × F) => t.toAdd.1) h⟩
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  intro a ha b hb c hc d hd _ hac had _ _ _ he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hd
  have hsum : x + y = z + w :=
    congrArg (fun t : Multiplicative (F × F) => t.toAdd.1) he
  have hsq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 :=
    congrArg (fun t : Multiplicative (F × F) => t.toAdd.2) he
  have hdouble : (2 : F) * (x * y - z * w) = 0 := by
    linear_combination (x + y + z + w) * hsum - hsq
  have hprod : x * y = z * w := sub_eq_zero.mp ((mul_eq_zero.mp hdouble).resolve_left htwo)
  have hfactor : (x - z) * (x - w) = 0 := by
    linear_combination x * hsum - hprod
  rcases mul_eq_zero.mp hfactor with h | h
  · exact hac (congrArg f (sub_eq_zero.mp h))
  · exact had (congrArg f (sub_eq_zero.mp h))
