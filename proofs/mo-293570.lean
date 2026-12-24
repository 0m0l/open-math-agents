import OMAStatements.S_mo_293570

open OMA.S_mo_293570 Coalgebra
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_293570.main := by
  intro k A I _ _ _ _ _ g h x hg hh hx gen
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  let B : I → Bool → Bool → A := fun i a b =>
    if a then (if b then h i else 0) else (if b then x i else g i)
  let T : Idx I → Idx I → A := fun i j =>
    if i.1 = j.1 then B i.1.2 i.2 j.2 else 0
  let F := FreeAlgebra.lift k (fun u : Idx I × Idx I => T u.1 u.2)
  have rel : ∀ ⦃p q⦄, rtt k I p q → F p = F q := by
    rintro _ _ ⟨⟨⟨a,i⟩,u⟩, ⟨⟨b,j⟩,v⟩, ⟨⟨c,l⟩,w⟩, ⟨⟨d,n⟩,z⟩, rfl, rfl⟩
    simp only [F, map_mul, FreeAlgebra.lift_ι_apply, braid, T, Prod.mk.injEq]
    by_cases e : b = c <;> by_cases f : a = d <;> simp [e, f]
  let φ := RingQuot.liftAlgHom k (s := rtt k I) ⟨F, rel⟩
  have val (i j : Idx I) : φ (entry k i j) = T i j := by
    simp only [φ, entry, RingQuot.liftAlgHom_mkAlgHom_apply, F, FreeAlgebra.lift_ι_apply]
  refine ⟨φ, ?_, ?_⟩
  · apply (AlgHom.range_eq_top φ).mp
    apply top_unique
    rw [← gen]
    apply Algebra.adjoin_le
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨_, (val ((false,i),false) ((false,i),false)).trans (by simp [T, B])⟩
    · exact ⟨_, (val ((false,i),true) ((false,i),true)).trans (by simp [T, B])⟩
    · exact ⟨_, (val ((false,i),false) ((false,i),true)).trans (by simp [T, B])⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩
    simp only [val]
    constructor
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · by_cases e : i = j
        · subst j
          cases u <;> cases v <;>
            simp [T, B, (hg i.2).1, (hh i.2).1, (hx i.2).1, add_comm]
        · simp [T, e]
      · intro l _ hl
        simp [T, Ne.symm hl]
      · simp
    · by_cases e : i = j
      · subst j
        cases u <;> cases v <;> simp [T, B, (hg i.2).2, (hh i.2).2, (hx i.2).2]
      · simp [T, e]
