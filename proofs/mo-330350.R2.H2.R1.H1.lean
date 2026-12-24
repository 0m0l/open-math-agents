import OMAReductions.R_mo_330350_R2_H2_R1

theorem OMA.solution : OMA.R_mo_330350_R2_H2_R1.H1 := by
  intro k hk3 V _ _ D hk1 hlt hinter hsh hnp
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · refine ⟨fun _ => ⟨0, by omega⟩, fun i x hx y hy _ => ?_⟩
    have hcard : (D i).card = 0 := by have := hlt i; omega
    exact absurd hx (by rw [Finset.card_eq_zero.mp hcard]; simp)
  · refine ⟨fun _ => ⟨0, by omega⟩, fun i x hx y hy _ => ?_⟩
    exact Finset.card_le_one.mp (show (D i).card ≤ 1 by have := hlt i; omega) x hx y hy
  · classical
    let f : V → Fin 3 := fun v =>
      if v ∈ D 0 ∧ v ∈ D 1 then 0
      else if v ∈ D 1 ∧ v ∈ D 2 then 1
      else 2
    have hno3 : ∀ v : V, ¬ (v ∈ D 0 ∧ v ∈ D 1 ∧ v ∈ D 2) := by
      rintro v ⟨h0, h1, h2⟩
      apply hnp
      exact ⟨v, fun i => by fin_cases i <;> assumption⟩
    have hf01 : ∀ v : V, v ∈ D 0 → v ∈ D 1 → f v = 0 := fun v h0 h1 => by
      dsimp only [f]; exact if_pos ⟨h0, h1⟩
    have hf12 : ∀ v : V, v ∈ D 1 → v ∈ D 2 → f v = 1 := fun v h1 h2 => by
      dsimp only [f]
      rw [if_neg (fun ⟨h0, _⟩ => hno3 v ⟨h0, h1, h2⟩), if_pos ⟨h1, h2⟩]
    have hf02 : ∀ v : V, v ∈ D 0 → v ∈ D 2 → f v = 2 := fun v h0 h2 => by
      dsimp only [f]
      rw [if_neg (fun ⟨_, h1⟩ => hno3 v ⟨h0, h1, h2⟩), if_neg (fun ⟨h1, _⟩ => hno3 v ⟨h0, h1, h2⟩)]
    have hcard_le : ∀ a b : Fin 3, a ≠ b →
        ∀ u v : V, u ∈ D a → u ∈ D b → v ∈ D a → v ∈ D b → u = v := by
      intro a b hab u v hua hub hva hvb
      exact Finset.card_le_one.mp (hinter a b hab) u
        (Finset.mem_inter.mpr ⟨hua, hub⟩) v
        (Finset.mem_inter.mpr ⟨hva, hvb⟩)
    refine ⟨f, fun i x hx y hy hxy => ?_⟩
    obtain ⟨jx, hjx_ne, hjx⟩ := hsh i x hx
    obtain ⟨jy, hjy_ne, hjy⟩ := hsh i y hy
    fin_cases i <;> fin_cases jx <;> fin_cases jy <;>
      simp only [Finset.mem_coe] at hx hy hjx hjy <;>
      first
      | exact absurd rfl hjx_ne
      | exact absurd rfl hjy_ne
      | exact hcard_le 0 1 (by decide) x y hx hjx hy hjy
      | exact hcard_le 0 1 (by decide) x y hjx hx hjy hy
      | exact hcard_le 0 2 (by decide) x y hx hjx hy hjy
      | exact hcard_le 0 2 (by decide) x y hjx hx hjy hy
      | exact hcard_le 1 2 (by decide) x y hx hjx hy hjy
      | exact hcard_le 1 2 (by decide) x y hjx hx hjy hy
      | (rw [hf01 x hx hjx, hf02 y hy hjy] at hxy; exact absurd hxy (by decide))
      | (rw [hf02 x hx hjx, hf01 y hy hjy] at hxy; exact absurd hxy (by decide))
      | (rw [hf01 x hjx hx, hf12 y hy hjy] at hxy; exact absurd hxy (by decide))
      | (rw [hf12 x hx hjx, hf01 y hjy hy] at hxy; exact absurd hxy (by decide))
      | (rw [hf12 x hjx hx, hf02 y hjy hy] at hxy; exact absurd hxy (by decide))
      | (rw [hf02 x hjx hx, hf12 y hjy hy] at hxy; exact absurd hxy (by decide))
