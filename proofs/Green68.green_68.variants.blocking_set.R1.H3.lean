import OMAReductions.R_Green68_green_68_variants_blocking_set_R1

/-! Lines through a point `x` inject into the points of the projective line `(V ⧸ x) ≅ ℙ¹(𝔽_p)`,
so each pencil has at most `p + 1` lines; a union of pencils is bounded by the sum. -/

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 := by
  intro p _ E L hL
  classical
  have := Fintype.ofFinite (Projectivization (ZMod p) (Fin 3 → ZMod p))
  set S := fun x : Projectivization (ZMod p) (Fin 3 → ZMod p) =>
    {W : Submodule (ZMod p) (Fin 3 → ZMod p) | Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}
  have hS : ∀ x, (S x).ncard ≤ p + 1 := by
    intro x
    let K := x.submodule
    have h1 : ∀ W ∈ S x, Module.finrank (ZMod p) (W.map K.mkQ) = 1 := by
      rintro W ⟨hW, hxW⟩
      have := LinearMap.finrank_range_add_finrank_ker (K.mkQ.comp W.subtype)
      rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
        (Submodule.comapSubtypeEquivOfLe hxW).finrank_eq, x.finrank_submodule, hW] at this
      omega
    calc (S x).ncard ≤ {U : Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ K) |
          Module.finrank (ZMod p) U = 1}.ncard :=
          Set.ncard_le_ncard_of_injOn (Submodule.map K.mkQ) h1 (fun W hW W' hW' h => by
              have := congrArg (Submodule.comap K.mkQ) h
              rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.2 hW.2,
                sup_eq_right.2 hW'.2] at this)
      _ = Nat.card (Projectivization (ZMod p) ((Fin 3 → ZMod p) ⧸ K)) :=
          (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr (Projectivization.equivSubmodule _ _).symm)
      _ = p + 1 := by
          rw [Projectivization.card_of_finrank_two, Nat.card_zmod]
          have := Submodule.finrank_quotient_add_finrank K
          rw [x.finrank_submodule, Module.finrank_fin_fun] at this
          omega
  calc L.ncard ≤ (⋃ x ∈ E.toFinset, S x).ncard :=
        Set.ncard_le_ncard (fun W hW => by
          obtain ⟨h2, x, hx, hxW⟩ := hL W hW
          exact Set.mem_biUnion (by simpa using hx) ⟨h2, hxW⟩) (Set.toFinite _)
    _ ≤ ∑ x ∈ E.toFinset, (S x).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ x ∈ E.toFinset, (p + 1) := Finset.sum_le_sum fun x _ => hS x
    _ = E.ncard * (p + 1) := by simp [Set.ncard_eq_toFinset_card']
