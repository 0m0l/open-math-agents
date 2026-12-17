import OMAReductions.R_arxiv_2611_17855_R1_H2_R1

-- Step arxiv-2611.17855.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2611.17855.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ A : Finset (Equiv.Perm (Fin 3)),     IsIndexOneArray A → 4 * A.card ≤ 3 ^ 2 + 8
-- Method: two distinct permutations of Fin 3 agreeing in exactly one point have different signs
-- (checked by `decide` over the 36 pairs), so `sign` is injective on A and |A| ≤ |ℤˣ| = 2.

namespace OMA.Arxiv261117855H1

theorem sign_ne : ∀ σ τ : Equiv.Perm (Fin 3),
    ((Finset.univ : Finset (Fin 3)).filter (fun i => σ i = τ i)).card = 1 →
      Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
  decide

end OMA.Arxiv261117855H1

theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H2_R1.H1 := by
  intro A hA
  have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ) (A : Set _) := by
    intro σ hσ τ hτ h
    by_contra hne
    exact OMA.Arxiv261117855H1.sign_ne σ τ (hA σ hσ τ hτ hne) h
  have hle : A.card ≤ (Finset.univ : Finset ℤˣ).card :=
    Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  have h2 : (Finset.univ : Finset ℤˣ).card = 2 := by
    rw [Finset.card_univ, Fintype.card_units_int]
  omega
