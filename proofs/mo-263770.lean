import OMAStatements.S_mo_263770

open OMA.S_mo_263770
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  classical
  intro G _ B hB
  let S : Set G := (B : Set G) ∪ (B : Set G)⁻¹
  letI : Finite S := B.finite_toSet.union B.finite_toSet.inv
  have shortest (x : G) : ∃ w : List G, w.length = wordLength B x ∧
      w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
    have hx : x ∈ Submonoid.closure S := by
      simp [S, ← Subgroup.closure_toSubmonoid, hB]
    obtain ⟨w, hw, hp⟩ := Submonoid.exists_list_of_mem_closure hx
    have nonempty : {n : ℕ | ∃ l : List G, l.length = n ∧ l.prod = x ∧
        ∀ y ∈ l, y ∈ B ∨ y⁻¹ ∈ B}.Nonempty := ⟨w.length, w, rfl, hp, hw⟩
    exact Nat.sInf_mem nonempty
  let F (n : ℕ) := ((List.finite_length_le S n).image
    (fun l : List S => (l.map Subtype.val).prod)).toFinset
  refine ⟨fun n => (F n).powerset.sup (fun C => B.sup (wordLength C)), ?_⟩
  intro C _ b hb
  refine (Finset.le_sup (f := wordLength C) hb).trans
    (Finset.le_sup (f := fun D => B.sup (wordLength D)) (Finset.mem_powerset.mpr ?_))
  intro x hx
  obtain ⟨w, hl, hp, hm⟩ := shortest x
  have lift : w ∈ Set.range (List.map ((↑) : S → G)) := by
    rwa [Set.range_list_map_coe]
  obtain ⟨l, rfl⟩ := lift
  simp only [F, Set.Finite.mem_toFinset, Set.mem_image]
  refine ⟨l, ?_, hp⟩
  change l.length ≤ ∑ y ∈ C, wordLength B y
  rw [← List.length_map (f := ((↑) : S → G)) (as := l), hl]
  exact Finset.single_le_sum (fun y _ => Nat.zero_le _) hx
