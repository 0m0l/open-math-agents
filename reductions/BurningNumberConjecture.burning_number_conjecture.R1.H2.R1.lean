import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1

/-!
Use the first two burning rounds for two chosen centers. Their final
balls have radii `k - 1` and `k - 2`. When they leave at most `k - 2`
vertices outside, ignite each of those vertices in its own remaining round.
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1

open SimpleGraph BurningNumberConjecture

private def OutsideBoth {V : Type} (G : SimpleGraph V) (k : ℕ) (c d : V) : Set V :=
  {v | k ≤ G.dist c v ∧ k ≤ G.dist d v + 1}

private theorem burnWithTwoStarts {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 2 ≤ k) (c d : V)
    (hOutside : (OutsideBoth G k c d).ncard ≤ k - 2) : burningNumber G ≤ k := by
  classical
  let far := OutsideBoth G k c d
  have hcard : Fintype.card ↥far ≤ k - 2 := by
    calc
      Fintype.card ↥far = far.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ ≤ k - 2 := hOutside
  let enum := Fintype.equivFin ↥far
  let round0 : Fin k := ⟨0, by omega⟩
  let round1 : Fin k := ⟨1, by omega⟩
  let source (i : Fin k) : V :=
    if i.val = 0 then c
    else if i.val = 1 then d
    else if h : i.val - 2 < Fintype.card ↥far then
      (enum.symm ⟨i.val - 2, h⟩).val
    else c
  have hround0 : source round0 = c := by simp [source, round0]
  have hround1 : source round1 = d := by simp [source, round1]
  refine Nat.sInf_le ⟨source, ?_⟩
  intro v
  by_cases h0 : G.dist c v < k
  · refine ⟨round0, ?_, ?_⟩
    · rw [hround0]
      exact hc.preconnected c v
    · simpa [hround0, round0] using h0
  · by_cases h1 : G.dist d v + 1 < k
    · refine ⟨round1, ?_, ?_⟩
      · rw [hround1]
        exact hc.preconnected d v
      · simpa [hround1, round1] using h1
    · let w : ↥far := ⟨v, le_of_not_gt h0, le_of_not_gt h1⟩
      let j : Fin (Fintype.card ↥far) := enum w
      have hj := j.isLt
      let i : Fin k := ⟨j.val + 2, by omega⟩
      have hi0 : i.val ≠ 0 := by simp [i]
      have hi1 : i.val ≠ 1 := by change j.val + 2 ≠ 1; omega
      have hiVal : i.val - 2 = j.val := by simp [i]
      have hiBound : i.val - 2 < Fintype.card ↥far := by rwa [hiVal]
      have hiFin : (⟨i.val - 2, hiBound⟩ : Fin (Fintype.card ↥far)) = j :=
        Fin.ext hiVal
      have hsource : source i = v := by
        simp only [source, if_neg hi0, if_neg hi1, dif_pos hiBound, hiFin]
        change (enum.symm (enum w)).val = v
        rw [Equiv.symm_apply_apply]
      refine ⟨i, ?_, ?_⟩
      · rw [hsource]
      · simpa only [hsource, dist_self, zero_add] using i.isLt

/-- The remaining trees of diameter at most twice the round budget. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ (OutsideBoth T k c d).ncard) →
    T.diam ≤ 2 * k → burningNumber T ≤ k

/-- The remaining trees of diameter greater than twice the round budget. -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ (OutsideBoth T k c d).ncard) →
    2 * k < T.diam → burningNumber T ≤ k

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R1.H2 := by
  classical
  intro small large k V _ T hT hn hk hbranch
  by_cases h : ∃ c d : V, (OutsideBoth T k c d).ncard ≤ k - 2
  · obtain ⟨c, d, hfar⟩ := h
    exact burnWithTwoStarts T hT.connected (by omega) c d hfar
  · have hfar (c d : V) : k - 1 ≤ (OutsideBoth T k c d).ncard := by
      have hn : ¬ (OutsideBoth T k c d).ncard ≤ k - 2 := fun hh => h ⟨c, d, hh⟩
      omega
    by_cases hd : T.diam ≤ 2 * k
    · exact small k V T hT hn hk hbranch hfar hd
    · exact large k V T hT hn hk hbranch hfar (lt_of_not_ge hd)

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1
