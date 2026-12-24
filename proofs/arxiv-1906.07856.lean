import OMAStatements.S_arxiv_1906_07856

open OMA.S_arxiv_1906_07856

private theorem map_edge {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (boxes : Finset (Fin 3 → ℕ)) (u : Fin 3 → Aˣ) :
    f (edgeFunction boxes u) =
      edgeFunction boxes (fun j => Units.map f.toMonoidHom (u j)) := by
  simp only [edgeFunction, boxCharacter, map_neg, map_add, map_sub, map_one,
    map_mul, map_sum, map_prod, map_pow, Units.coe_map, Units.coe_map_inv]
  try rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_07856.main := by
  intro boxes m leg
  dsimp only
  let t := character (leg 0)
  let u : Fin 3 → Laurentˣ := fun j => character (leg j.succ)
  change (1 - (↑(t⁻¹) : Laurent)) ∣
    (↑(t⁻¹) : Laurent) * edgeFunction boxes u -
      edgeFunction boxes (fun j => u j * t ^ (-m j))
  let I : Ideal Laurent := Ideal.span {1 - (↑(t⁻¹) : Laurent)}
  let f := Ideal.Quotient.mk I
  let g := Units.map f.toMonoidHom
  have hzero : f (1 - (↑(t⁻¹) : Laurent)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hval : f (↑(t⁻¹) : Laurent) = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at hzero
    exact hzero.symm
  have hi : g t⁻¹ = 1 := by
    apply Units.ext
    exact hval
  have ht : g t = 1 := by
    simpa only [map_inv, inv_inv, inv_one] using congrArg Inv.inv hi
  have hu : (fun j => g (u j * t ^ (-m j))) = (fun j => g (u j)) := by
    funext j
    rw [map_mul, map_zpow, ht, one_zpow, mul_one]
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change f ((↑(t⁻¹) : Laurent) * edgeFunction boxes u -
    edgeFunction boxes (fun j => u j * t ^ (-m j))) = 0
  rw [map_sub, map_mul, hval, one_mul, map_edge, map_edge]
  change edgeFunction boxes (fun j => g (u j)) -
    edgeFunction boxes (fun j => g (u j * t ^ (-m j))) = 0
  rw [hu, sub_self]
