import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

open AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1 := by
  classical
  intro S d x _ h
  obtain ⟨n, hn⟩ := not_forall.mp h
  obtain ⟨hd, missing⟩ := Classical.not_imp.mp hn
  have uses (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (e : a + b = n) :
      a = x ∨ b = x := by
    by_contra! he
    exact missing ⟨a, Finset.mem_erase.mpr ⟨he.1, ha⟩,
      b, Finset.mem_erase.mpr ⟨he.2, hb⟩, e⟩
  refine ⟨n, hd, ?_, uses⟩
  rw [sumRep_def]
  let pairs : Finset (ℕ × ℕ) := {(x, n - x), (n - x, x)}
  have bound : pairs.card ≤ 2 := by
    unfold pairs
    exact (Finset.card_insert_le _ _).trans (by simp)
  apply le_trans (Finset.card_le_card ?_) bound
  rintro ⟨a, b⟩ hp
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_coe] at hp
  obtain ⟨hs, ha, hb⟩ := hp
  have e : a + b = n := by simpa using hs
  simp only [pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases uses a ha b hb e with hax | hbx
  · exact Or.inl ⟨hax, by omega⟩
  · exact Or.inr ⟨by omega, hbx⟩
