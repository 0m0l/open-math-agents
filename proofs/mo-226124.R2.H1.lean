import OMAReductions.R_mo_226124_R2

open OMA.S_mo_226124

namespace TwoRows

private def strip : Set Cell := {p | p.1 = 0 ∧ p.2.1 ≤ 1}

-- Row lengths n+1 and n. Every non-poison cell has a mate on its diagonal.
private def stair (n : ℕ) : Set Cell :=
  {p | p ∈ strip ∧ p.2.1.val + p.2.2 ≤ n}

private def losing (S : Set Cell) : Prop :=
  ∀ d ∈ S, d ≠ (0,0,0) → Wins (chomp S d)

private lemma reply {S : Set Cell} (sub : S ⊆ strip)
    (d : Cell) (hd : d ∈ S) (hne : d ≠ (0,0,0))
    (below : stair (d.2.1.val + d.2.2) ⊆ S)
    (ih : losing (stair (d.2.1.val + d.2.2 - 1))) : Wins (chomp S d) := by
  obtain ⟨i,j,k⟩ := d
  obtain ⟨hi,hj⟩ := sub hd
  change i = 0 at hi
  subst i
  change j ≤ 1 at hj
  simp only [Ne, Prod.mk.injEq, true_and] at hne
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · have hk : 0 < k := by simp at hne; omega
    refine Wins.move (0,1,k-1) ⟨below ?_, ?_⟩ (by simp) ?_
    · simp [stair, strip]; omega
    · simp; omega
    · have e : chomp (chomp S (0,0,k)) (0,1,k-1) = stair (k-1) := by
        ext ⟨a,b,c⟩
        constructor
        · rintro ⟨⟨hm, h₁⟩, h₂⟩
          have hs := sub hm
          simp [stair, strip] at hs h₁ h₂ ⊢
          omega
        · intro hm
          refine ⟨⟨below ?_, ?_⟩, ?_⟩ <;> simp [stair, strip] at hm ⊢ <;> omega
      rw [e]
      simpa [losing] using ih
  · refine Wins.move (0,0,k+1) ⟨below ?_, ?_⟩ (by simp) ?_
    · simp [stair, strip]
    · simp
    · have e : chomp (chomp S (0,1,k)) (0,0,k+1) = stair k := by
        ext ⟨a,b,c⟩
        constructor
        · rintro ⟨⟨hm, h₁⟩, h₂⟩
          have hs := sub hm
          simp [stair, strip] at hs h₁ h₂ ⊢
          omega
        · intro hm
          refine ⟨⟨below ?_, ?_⟩, ?_⟩ <;> simp [stair, strip] at hm ⊢ <;> omega
      rw [e]
      simpa [losing, Nat.add_comm] using ih

private theorem stair_loses (n : ℕ) : losing (stair n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd hne
    have hpos : 0 < d.2.1.val + d.2.2 := by
      have h0 := hd.1.1
      rcases d with ⟨i,j,k⟩
      change i = 0 at h0
      change 0 < j.val + k
      simp only [Ne, Prod.mk.injEq] at hne
      omega
    exact reply (fun _ h => h.1) d hd hne
      (fun _ h => ⟨h.1, h.2.trans hd.2⟩) (ih _ (by have := hd.2; omega))

theorem full : losing strip := by
  intro d hd hne
  exact reply (Set.Subset.refl _) d hd hne (fun _ h => h.1) (stair_loses _)

end TwoRows

theorem OMA.solution : OMA.R_mo_226124_R2.H1 := TwoRows.full
