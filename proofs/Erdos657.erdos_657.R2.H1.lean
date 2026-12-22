import OMAReductions.R_Erdos657_erdos_657_R2

open Filter Asymptotics EuclideanGeometry
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos657_erdos_657_R2.H1 := by
  intro hcore
  choose N hN using hcore
  let P : ℕ → ℕ → Prop := fun n K => K = 0 ∨ N K ≤ n
  let g : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  refine ⟨fun n => (g n : ℝ), ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_ge b
    refine ⟨max K (N K), fun n hn => ?_⟩
    have hKn : K ≤ n := le_trans (le_max_left _ _) hn
    have hNK : N K ≤ n := le_trans (le_max_right _ _) hn
    have hle : K ≤ g n := Nat.le_findGreatest hKn (Or.inr hNK)
    exact le_trans hK (by exact_mod_cast hle)
  · intro n A hcard hiso
    have hspec : P n (g n) :=
      Nat.findGreatest_spec (Nat.zero_le n) (Or.inl rfl)
    rcases hspec with hg0 | hNg
    · dsimp only
      rw [hg0]
      simp
    · dsimp only
      exact_mod_cast hN (g n) n hNg A hcard hiso
