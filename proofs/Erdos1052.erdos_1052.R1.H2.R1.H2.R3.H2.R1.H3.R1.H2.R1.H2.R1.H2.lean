import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2` by induction on the
exception budget `k`: pick one witness `(j₀, C₀)` avoiding `∅`, apply the inductive hypothesis to
the subfamily avoiding each admissible point `x ∈ C₀`, and take the maximum over `j₀` and these
finitely many bounds.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @dicksonsam
-- H2 := ∀ (k : ℕ) (allowed : ℕ → Prop) (G : ℕ → Finset ℕ → Prop),     (∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) →       ∃ j C, G j C ∧ Disjoint C D) →     ∃ B : ℕ, ∀ D : Finset ℕ, D.card ≤ k → (∀ p ∈ D, allowed p) →       ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C D

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro k allowed
  induction k with
  | zero =>
    intro G hG
    obtain ⟨j₀, C₀, hGC₀, _⟩ := hG ∅ (by simp) (by simp)
    refine ⟨j₀, fun D hD _ => ?_⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    subst hD0
    exact ⟨j₀, le_rfl, C₀, hGC₀, Finset.disjoint_empty_right C₀⟩
  | succ k ih =>
    intro G hG
    obtain ⟨j₀, C₀, hGC₀, _⟩ := hG ∅ (by simp) (by simp)
    have hsub : ∀ x : ℕ, allowed x →
        ∃ B : ℕ, ∀ D' : Finset ℕ, D'.card ≤ k → (∀ p ∈ D', allowed p) →
          ∃ j ≤ B, ∃ C, (G j C ∧ x ∉ C) ∧ Disjoint C D' := by
      intro x hx
      apply ih (fun j C => G j C ∧ x ∉ C)
      intro D' hD' hok'
      have hcard : (insert x D').card ≤ k + 1 :=
        (Finset.card_insert_le x D').trans (Nat.add_le_add_right hD' 1)
      have hok : ∀ p ∈ insert x D', allowed p := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hx
        · exact hok' p hp'
      obtain ⟨j, C, hGC, hdisj⟩ := hG (insert x D') hcard hok
      have hxC : x ∉ C := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self x D')
      exact ⟨j, C, ⟨hGC, hxC⟩, hdisj.mono_right (Finset.subset_insert x D')⟩
    let bound : ℕ → ℕ := fun x =>
      if hx : allowed x then (hsub x hx).choose else 0
    refine ⟨max j₀ (C₀.sup bound), fun D hD hok => ?_⟩
    by_cases hdisj : Disjoint C₀ D
    · exact ⟨j₀, le_max_left _ _, C₀, hGC₀, hdisj⟩
    · obtain ⟨x, hxC₀, hxD⟩ := Finset.not_disjoint_iff.mp hdisj
      have hx_ok : allowed x := hok x hxD
      have hcard' : (D.erase x).card ≤ k := by
        have he := Finset.card_erase_of_mem hxD
        omega
      have hok' : ∀ p ∈ D.erase x, allowed p := fun p hp =>
        hok p (Finset.mem_of_mem_erase hp)
      obtain ⟨j, hj, C, ⟨hGC, hxC⟩, hdisj'⟩ :=
        (hsub x hx_ok).choose_spec (D.erase x) hcard' hok'
      have hjB : j ≤ max j₀ (C₀.sup bound) := by
        have h1 : j ≤ bound x := by simpa [bound, hx_ok] using hj
        have h2 : bound x ≤ C₀.sup bound := Finset.le_sup (f := bound) hxC₀
        exact (h1.trans h2).trans (le_max_right _ _)
      have hdisjD : Disjoint C D := by
        rw [Finset.disjoint_left]
        intro y hyC hyD
        have hyx : y ≠ x := fun h => hxC (h ▸ hyC)
        exact Finset.disjoint_left.mp hdisj' hyC (Finset.mem_erase.mpr ⟨hyx, hyD⟩)
      exact ⟨j, hjB, C, hGC, hdisjD⟩
