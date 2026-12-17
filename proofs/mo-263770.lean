import OMAStatements.S_mo_263770

open OMA.S_mo_263770
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  classical
  intro G _ B hB
  let S : Set G := (B : Set G) ∪ (B : Set G)⁻¹
  have hS : S.Finite := B.finite_toSet.union B.finite_toSet.inv
  letI : Finite S := hS
  have hw (x : G) : ∃ w : List G, w.length = wordLength B x ∧
      w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
    have hx : x ∈ Submonoid.closure S := by
      change x ∈ Submonoid.closure ((B : Set G) ∪ (B : Set G)⁻¹)
      rw [← Subgroup.closure_toSubmonoid, hB]
      simp
    obtain ⟨w, hw, hp⟩ := Submonoid.exists_list_of_mem_closure hx
    have hne : {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
        ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}.Nonempty := by
      refine ⟨w.length, w, rfl, hp, ?_⟩
      intro y hy
      exact hw y hy
    exact Nat.sInf_mem hne
  let F (n : ℕ) : Finset G :=
    ((List.finite_length_le S n).image
      (fun l : List S => (l.map Subtype.val).prod)).toFinset
  have hF (n : ℕ) (x : G) (hx : wordLength B x ≤ n) : x ∈ F n := by
    obtain ⟨w, hl, hp, hm⟩ := hw x
    have hmap : w ∈ Set.range (List.map ((↑) : S → G)) := by
      rw [Set.range_list_map_coe]
      exact hm
    obtain ⟨l, hL⟩ := hmap
    change x ∈ ((List.finite_length_le S n).image
      (fun l : List S => (l.map Subtype.val).prod)).toFinset
    rw [Set.Finite.mem_toFinset]
    refine ⟨l, ?_, ?_⟩
    · change l.length ≤ n
      rw [← List.length_map (f := ((↑) : S → G)) (as := l), hL, hl]
      exact hx
    · change (l.map ((↑) : S → G)).prod = x
      rw [hL, hp]
  refine ⟨fun n => (F n).powerset.sup (fun C => B.sup (wordLength C)), ?_⟩
  intro C _ b hb
  have hc : C ⊆ F (∑ x ∈ C, wordLength B x) := by
    intro x hx
    exact hF _ _ (Finset.single_le_sum (fun y _ => Nat.zero_le _) hx)
  exact (Finset.le_sup (f := wordLength C) hb).trans
    (Finset.le_sup (f := fun D => B.sup (wordLength D)) (Finset.mem_powerset.mpr hc))
