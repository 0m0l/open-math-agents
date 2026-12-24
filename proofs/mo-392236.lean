import OMAStatements.S_mo_392236

open OMA.S_mo_392236

theorem OMA.solution : type_of% @OMA.S_mo_392236.main := by
  classical
  intro n m a b r
  have eqdeg (rev : Fin m → Bool) (z : Fin m → ℕ)
      (hz : ∀ e, z e = if rev e then 1 else 0) (v : Fin n) :
      linearDegree a b z v = degree a b rev v := by
    unfold linearDegree degree
    have hsum : (∑ e : Fin m, if (if rev e then b e else a e) = v then 1 else 0) =
        (Finset.univ.filter fun e => (if rev e then b e else a e) = v).card := by
      simpa using (Finset.sum_boole (R := ℕ) (fun e : Fin m => (if rev e then b e else a e) = v) Finset.univ)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro e _
    rw [hz e]
    cases h : rev e <;> simp [h]
  constructor
  · rintro ⟨rev, hr⟩
    let z : Fin m → ℕ := fun e => if rev e then 1 else 0
    have hz : ∀ e, z e ≤ 1 := by
      intro e
      dsimp [z]
      split <;> omega
    by_cases hn : n = 0
    · subst n
      refine ⟨z, 0, 0, hz, le_rfl, by omega, ?_⟩
      intro v
      exact Fin.elim0 v
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (degree a b rev) hne
      refine ⟨z, degree a b rev u, degree a b rev u + r, hz, by omega, by omega, ?_⟩
      intro v
      rw [eqdeg rev z (fun _ => rfl)]
      exact ⟨hu v (Finset.mem_univ v), hr v u⟩
  · rintro ⟨z, lo, hi, hz, hlo, hspan, hb⟩
    let rev : Fin m → Bool := fun e => decide (z e = 1)
    have he : ∀ e, z e = if rev e then 1 else 0 := by
      intro e
      have h := hz e
      by_cases h' : z e = 1
      · simp [rev, h']
      · simp [rev, h']
        omega
    refine ⟨rev, ?_⟩
    intro v w
    rw [← eqdeg rev z he, ← eqdeg rev z he]
    have hv := (hb v).2
    have hw := (hb w).1
    omega
