import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro m N hN A box
  let S := Fintype.piFinset (fun _ : Fin m => range (2 * N))
  let total (p : (Fin m → ℕ) × (Fin m → ℕ)) := p.1 + p.2
  let pairs (t : Fin m → ℕ) := (A ×ˢ A).filter (fun p => total p = t)
  have maps : Set.MapsTo total (↑(A ×ˢ A)) (↑S) := by
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    change a i + b i < 2 * N
    simpa only [two_mul] using Nat.add_lt_add (box a ha i) (box b hb i)
  have nonempty : S.Nonempty :=
    ⟨fun _ => 0, Fintype.mem_piFinset.mpr (fun _ => mem_range.mpr (by omega))⟩
  obtain ⟨t, _, largest⟩ := exists_max_image S (fun u => (pairs u).card) nonempty
  have bound : A.card ^ 2 ≤ 2 ^ m * N ^ m * (pairs t).card := by
    calc
      A.card ^ 2 = (A ×ˢ A).card := by rw [card_product, sq]
      _ = ∑ u ∈ S, (pairs u).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _u ∈ S, (pairs t).card := sum_le_sum largest
      _ = _ := by simp [S, mul_pow]
  -- A fixed sum determines the second component from the first.
  have inj : Set.InjOn Prod.fst (pairs t : Set ((Fin m → ℕ) × (Fin m → ℕ))) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    change a = c at e
    subst c
    have h : a + b = a + d := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
    exact Prod.ext rfl (add_left_cancel h)
  refine ⟨(pairs t).image Prod.fst, ?_, ?_, t, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rw [card_image_iff.mpr inj]
    exact_mod_cast bound
  · intro a ha
    obtain ⟨⟨b, c⟩, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨bc, eq⟩ := mem_filter.mp hp
    obtain ⟨hb, hc⟩ := mem_product.mp bc
    change b + c = t at eq
    have swap : (c, b) ∈ pairs t :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hc, hb⟩, (add_comm c b).trans eq⟩
    exact ⟨c, mem_image_of_mem Prod.fst swap, fun i => congrFun eq i⟩
