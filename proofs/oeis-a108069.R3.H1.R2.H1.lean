import OMAReductions.R_oeis_a108069_R3_H1_R2

-- Proof of OMA.R_oeis_a108069_R3_H1_R2.H1:
-- If n ≥ 21! and a n ≥ 5, symmetry gives at least 3 distinct pairs with i ≤ j,
-- and strict monotonicity of factorial on {m | 1 ≤ m} orders them as
-- 1 ≤ i₁ < i₂ < i₃ ≤ j₃ < j₂ < j₁.

private lemma factorial_lt_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Nat.factorial a < Nat.factorial b := by
  calc Nat.factorial a
      < (a + 1) * Nat.factorial a := by
        have hp : 0 < Nat.factorial a := Nat.factorial_pos a
        nlinarith
    _ = Nat.factorial (a + 1) := (Nat.factorial_succ a).symm
    _ ≤ Nat.factorial b := Nat.factorial_le hab

private lemma factorial_inj_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : Nat.factorial a = Nat.factorial b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (ne_of_lt (factorial_lt_of_lt ha hlt) h)
  · exact heq
  · exact False.elim (ne_of_gt (factorial_lt_of_lt hb hgt) h)

private lemma j_gt_of_i_lt {i₁ j₁ i₂ j₂ : ℕ}
    (hi1 : 1 ≤ i₁) (h12 : i₁ < i₂)
    (heq : Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂) :
    j₂ < j₁ := by
  by_contra h
  have hle : j₁ ≤ j₂ := by omega
  have hfi : Nat.factorial i₁ < Nat.factorial i₂ := factorial_lt_of_lt hi1 h12
  have hfj : Nat.factorial j₁ ≤ Nat.factorial j₂ := Nat.factorial_le hle
  have hlt : Nat.factorial i₁ * Nat.factorial j₁ < Nat.factorial i₂ * Nat.factorial j₂ :=
    calc Nat.factorial i₁ * Nat.factorial j₁
        < Nat.factorial i₂ * Nat.factorial j₁ :=
          Nat.mul_lt_mul_of_pos_right hfi (Nat.factorial_pos j₁)
      _ ≤ Nat.factorial i₂ * Nat.factorial j₂ := Nat.mul_le_mul_left _ hfj
  omega

private lemma exists_sorted_three (p1 p2 p3 : ℕ × ℕ)
    (h12 : p1.1 ≠ p2.1) (h13 : p1.1 ≠ p3.1) (h23 : p2.1 ≠ p3.1) :
    ∃ q1 q2 q3 : ℕ × ℕ,
      q1.1 < q2.1 ∧ q2.1 < q3.1 ∧
      (q1 = p1 ∨ q1 = p2 ∨ q1 = p3) ∧
      (q2 = p1 ∨ q2 = p2 ∨ q2 = p3) ∧
      (q3 = p1 ∨ q3 = p2 ∨ q3 = p3) := by
  rcases lt_or_gt_of_ne h12 with h12l | h12g <;>
  rcases lt_or_gt_of_ne h13 with h13l | h13g <;>
  rcases lt_or_gt_of_ne h23 with h23l | h23g
  · exact ⟨p1, p2, p3, h12l, h23l, by tauto, by tauto, by tauto⟩
  · exact ⟨p1, p3, p2, h13l, h23g, by tauto, by tauto, by tauto⟩
  · omega
  · exact ⟨p3, p1, p2, h13g, h12l, by tauto, by tauto, by tauto⟩
  · exact ⟨p2, p1, p3, h12g, h13l, by tauto, by tauto, by tauto⟩
  · omega
  · exact ⟨p2, p3, p1, h23l, h13g, by tauto, by tauto, by tauto⟩
  · exact ⟨p3, p2, p1, h23g, h12g, by tauto, by tauto, by tauto⟩

theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2.H1 := by
  intro n _hn h5
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)
  let half : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ p.2)
  let half' : Finset (ℕ × ℕ) := half.image Prod.swap
  have hsub : S ⊆ half ∪ half' := by
    intro p hp
    rw [Finset.mem_union]
    by_cases hle : p.1 ≤ p.2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hle⟩)
    · right
      refine Finset.mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap p⟩
      refine Finset.mem_filter.mpr ⟨?_, by simp; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [Nat.mul_comm]; exact hp.2⟩
  have hScard : S.card = OMA.S_oeis_a108069.a n := rfl
  have hhalf_ge : 3 ≤ half.card := by
    have hcard : S.card ≤ 2 * half.card :=
      calc S.card
          ≤ (half ∪ half').card := Finset.card_le_card hsub
        _ ≤ half.card + half'.card := Finset.card_union_le half half'
        _ ≤ half.card + half.card := Nat.add_le_add_left Finset.card_image_le half.card
        _ = 2 * half.card := by omega
    omega
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < half.card)
  have hc1 : 0 < (half.erase p1).card := by
    rw [Finset.card_erase_of_mem hp1]
    omega
  obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp hc1
  have hp2 : p2 ∈ half := Finset.mem_of_mem_erase hp2e
  have hne21 : p2 ≠ p1 := Finset.ne_of_mem_erase hp2e
  have hc2 : 0 < ((half.erase p1).erase p2).card := by
    rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1]
    omega
  obtain ⟨p3, hp3e⟩ := Finset.card_pos.mp hc2
  have hp3e1 : p3 ∈ half.erase p1 := Finset.mem_of_mem_erase hp3e
  have hp3 : p3 ∈ half := Finset.mem_of_mem_erase hp3e1
  have hne32 : p3 ≠ p2 := Finset.ne_of_mem_erase hp3e
  have hne31 : p3 ≠ p1 := Finset.ne_of_mem_erase hp3e1
  have hfst_inj : ∀ p ∈ half, ∀ q ∈ half, p.1 = q.1 → p = q := by
    intro p hp q hq h1
    simp only [half, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    have hmul : Nat.factorial p.1 * Nat.factorial p.2 = Nat.factorial p.1 * Nat.factorial q.2 := by
      rw [hp.1.2, ← hq.1.2, h1]
    have hfac : Nat.factorial p.2 = Nat.factorial q.2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p.1) hmul
    have h2 : p.2 = q.2 := factorial_inj_pos hp.1.1.2.1 hq.1.1.2.1 hfac
    exact Prod.ext h1 h2
  have h12 : p1.1 ≠ p2.1 := fun h => hne21 (hfst_inj p1 hp1 p2 hp2 h).symm
  have h13 : p1.1 ≠ p3.1 := fun h => hne31 (hfst_inj p1 hp1 p3 hp3 h).symm
  have h23 : p2.1 ≠ p3.1 := fun h => hne32 (hfst_inj p2 hp2 p3 hp3 h).symm
  obtain ⟨q1, q2, q3, hq12, hq23, hq1m, hq2m, hq3m⟩ := exists_sorted_three p1 p2 p3 h12 h13 h23
  have hq1 : q1 ∈ half := by rcases hq1m with rfl | rfl | rfl <;> assumption
  have hq2 : q2 ∈ half := by rcases hq2m with rfl | rfl | rfl <;> assumption
  have hq3 : q3 ∈ half := by rcases hq3m with rfl | rfl | rfl <;> assumption
  simp only [half, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq1 hq2 hq3
  have hj21 : q2.2 < q1.2 := j_gt_of_i_lt hq1.1.1.1.1 hq12 (hq1.1.2.trans hq2.1.2.symm)
  have hj32 : q3.2 < q2.2 := j_gt_of_i_lt hq2.1.1.1.1 hq23 (hq2.1.2.trans hq3.1.2.symm)
  exact ⟨q1.1, q1.2, q2.1, q2.2, q3.1, q3.2,
    hq1.1.1.1.1, hq12, hq23, hq3.2, hj32, hj21, hq1.1.2, hq2.1.2, hq3.1.2⟩
