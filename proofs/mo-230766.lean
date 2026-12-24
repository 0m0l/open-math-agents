import OMAStatements.S_mo_230766

/-!
Koolkao's formalization of Slava's question uses the antipodal construction
in Steffen Kionke's MathOverflow answer. Here all five vectors and the four
triple sums are signed permutations of (3/5, 4/5, 0), padded with zeros.
-/

open OMA.S_mo_230766

private theorem admits (k : ℕ) : Admits (k + 3) := by
  let p (x y z : ℝ) : EuclideanSpace ℝ (Fin (k + 3)) :=
    WithLp.toLp 2 (Fin.cons (x / 5) (Fin.cons (y / 5) (Fin.cons (z / 5) fun _ => 0)))
  refine ⟨p 3 0 4, p (-3) 0 (-4), p 3 0 (-4), p (-3) 4 0, p (-3) (-4) 0, ?_, ?_⟩
  · norm_num [p, List.nodup_cons, (WithLp.toLp_injective 2).eq_iff, funext_iff, Fin.forall_fin_succ]
  · norm_num [p, EuclideanSpace.norm_eq, PiLp.add_apply, Fin.sum_univ_succ, Real.norm_eq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_230766.main := by
  refine ⟨admits 0, fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  exact admits k
