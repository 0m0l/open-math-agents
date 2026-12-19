import OMAStatements.S_mo_440499

open OMA.S_mo_440499

namespace OMA.P_mo_440499

lemma number_at {T : Type} {rank : T → ℕ} {a : ℕ → ℕ}
    (order : ∀ j, RankFiber rank j ≃ Fin (a j))
    (t : T) (j : ℕ) (h : rank t = j) :
    number order t = (order j ⟨t, h⟩).val := by
  subst j
  rfl

end OMA.P_mo_440499

open OMA.P_mo_440499

theorem OMA.solution : type_of% @OMA.S_mo_440499.main := by
  intro T rank a D order hbound hsym hmono
  have hnum (t : T) : number order t < a (rank t) :=
    (order (rank t) ⟨t, rfl⟩).isLt
  have hfiber (b j : ℕ) :
      (∃ t, rank t = j ∧ number order t = b) ↔ b < a j := by
    constructor
    · rintro ⟨t, hj, hn⟩
      rw [← hj, ← hn]
      exact hnum t
    · intro hb
      let x := (order j).symm ⟨b, hb⟩
      refine ⟨x.val, x.property, ?_⟩
      rw [number_at order x.val j x.property]
      change (order j ((order j).symm ⟨b, hb⟩)).val = b
      rw [Equiv.apply_symm_apply]
  have hmirror (j : ℕ) (hj : j ≤ D) :
      a j = a (min j (D-j)) := by
    by_cases h : j ≤ D-j
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega : D-j ≤ j)]
      exact hsym j hj
  have hmid (j : ℕ) (hj : j ≤ D) : min j (D-j) ≤ D/2 := by
    by_cases h : j ≤ D-j
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right (by omega : D-j ≤ j)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro t u hj hn
    have h := number_at order u (rank t) hj.symm
    have he : order (rank t) ⟨t, rfl⟩ = order (rank t) ⟨u, hj.symm⟩ := by
      apply Fin.ext
      exact hn.trans h
    exact congrArg Subtype.val ((order (rank t)).injective he)
  · intro b hb
    have hex : ∃ i : ℕ, b < a i := ⟨D/2, hb⟩
    let l := Nat.find hex
    have hl : l ≤ D/2 := Nat.find_min' hex hb
    have hlt : b < a l := Nat.find_spec hex
    refine ⟨l, hl, ?_⟩
    intro j
    by_cases hj : j ≤ D
    · rw [hfiber, hmirror j hj]
      constructor
      · intro hb'
        have hmin : l ≤ min j (D-j) := Nat.find_min' hex hb'
        have h₁ := le_trans hmin (min_le_left j (D-j))
        have h₂ := le_trans hmin (min_le_right j (D-j))
        omega
      · rintro ⟨h₁, h₂⟩
        have hh : l ≤ min j (D-j) := le_min h₁ (by omega)
        exact lt_of_lt_of_le hlt (hmono l _ hh (hmid j hj))
    · constructor
      · rintro ⟨t, ht, _⟩
        have := hbound t
        omega
      · intro h
        omega
  · intro t
    exact lt_of_lt_of_le (hnum t) (by
      rw [hmirror (rank t) (hbound t)]
      exact hmono _ _ (hmid _ (hbound t)) le_rfl)
