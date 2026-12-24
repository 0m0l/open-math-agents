import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1_H1_R1

/-!
# Finite 3-uniform hypergraph Ramsey theorem (Erdős Problem 562, step R1.H2.R1.H1.R1.H2)

We prove `OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1.H2`: for every `n : ℕ`, there exists
`k : ℕ` such that every 2-colouring of the 3-element subsets of `Fin k` admits a
monochromatic subset of size `n`.

We establish the general finite `r`-uniform 2-colour Ramsey theorem over arbitrary
finite sets `U : Finset α` by outer induction on the uniformity `r` and inner strong
induction on `a + b`: fixing any vertex `v ∈ U`, applying the `(r - 1)`-uniform Ramsey
theorem to the link colouring `e ↦ c (insert v e)` on `U.erase v` yields a large
homogeneously linked subset `T`, to which the inductive `r`-uniform bound is applied.
Specializing to `r = 3` and `a = b = n` over `Finset.univ : Finset (Fin k)` concludes.
-/

open Finset

namespace Erdos562R1H2R1H1R1H2

private def RamseyBound (r a b N : ℕ) : Prop :=
  ∀ {α : Type*} [DecidableEq α] (U : Finset α), N ≤ U.card →
    ∀ c : Finset α → Bool,
      (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = r → c e = true) ∨
      (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = r → c e = false)

private lemma ramsey_exists : ∀ r a b : ℕ, ∃ N : ℕ, RamseyBound r a b N := by
  intro r
  induction r with
  | zero =>
    intro a b
    refine ⟨max a b, fun U hU c => ?_⟩
    cases hc : c ∅
    · right
      obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (le_trans (le_max_right a b) hU)
      refine ⟨S, hSU, hSc, fun e _ he0 => ?_⟩
      rw [card_eq_zero.mp he0, hc]
    · left
      obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (le_trans (le_max_left a b) hU)
      refine ⟨S, hSU, hSc, fun e _ he0 => ?_⟩
      rw [card_eq_zero.mp he0, hc]
  | succ r ih_r =>
    have hsum : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → ∃ N : ℕ, RamseyBound (r + 1) a b N := by
      intro s
      refine Nat.strongRecOn s ?_
      intro s ih_s a b hab
      by_cases ha : a < r + 1
      · refine ⟨a, fun U hU c => Or.inl ?_⟩
        obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq hU
        refine ⟨S, hSU, hSc, fun e heS hec => ?_⟩
        have hle := card_le_card heS
        omega
      · by_cases hb : b < r + 1
        · refine ⟨b, fun U hU c => Or.inr ?_⟩
          obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq hU
          refine ⟨S, hSU, hSc, fun e heS hec => ?_⟩
          have hle := card_le_card heS
          omega
        · have ha1 : 1 ≤ a := by omega
          have hb1 : 1 ≤ b := by omega
          obtain ⟨N1, hN1⟩ := ih_s (a - 1 + b) (by omega) (a - 1) b rfl
          obtain ⟨N2, hN2⟩ := ih_s (a + (b - 1)) (by omega) a (b - 1) rfl
          obtain ⟨M, hM⟩ := ih_r N1 N2
          refine ⟨M + 1, fun U hU c => ?_⟩
          have hUne : U.Nonempty := card_pos.mp (by omega)
          obtain ⟨v, hvU⟩ := hUne
          let U' := U.erase v
          have hU'card : M ≤ U'.card := by
            dsimp [U']
            have := card_erase_of_mem hvU
            omega
          let c' : Finset _ → Bool := fun e => c (insert v e)
          rcases hM U' hU'card c' with ⟨T, hTU', hTcard, hTtrue⟩ | ⟨T, hTU', hTcard, hTfalse⟩
          · rcases hN1 T (by omega) c with ⟨S0, hS0T, hS0c, hS0true⟩ | ⟨S, hST, hSc, hSfalse⟩
            · left
              have hv_not_S0 : v ∉ S0 := fun hv => (mem_erase.mp (hTU' (hS0T hv))).1 rfl
              refine ⟨insert v S0, ?_, ?_, ?_⟩
              · exact insert_subset_iff.mpr ⟨hvU, hS0T.trans (hTU'.trans (erase_subset v U))⟩
              · rw [card_insert_of_notMem hv_not_S0, hS0c]; omega
              · intro e he hec
                by_cases hve : v ∈ e
                · have he'sub : e.erase v ⊆ T := by
                    intro x hx
                    have ⟨hxv, hxe⟩ := mem_erase.mp hx
                    have hxins := he hxe
                    rcases mem_insert.mp hxins with rfl | hxS0
                    · exact (hxv rfl).elim
                    · exact hS0T hxS0
                  have he'card : (e.erase v).card = r := by
                    have := card_erase_of_mem hve
                    omega
                  have hres := hTtrue (e.erase v) he'sub he'card
                  dsimp [c'] at hres
                  rwa [insert_erase hve] at hres
                · have hes0 : e ⊆ S0 := by
                    intro x hx
                    rcases mem_insert.mp (he hx) with rfl | hxS0
                    · exact (hve hx).elim
                    · exact hxS0
                  exact hS0true e hes0 hec
            · right
              exact ⟨S, hST.trans (hTU'.trans (erase_subset v U)), hSc, hSfalse⟩
          · rcases hN2 T (by omega) c with ⟨S, hST, hSc, hStrue⟩ | ⟨S0, hS0T, hS0c, hS0false⟩
            · left
              exact ⟨S, hST.trans (hTU'.trans (erase_subset v U)), hSc, hStrue⟩
            · right
              have hv_not_S0 : v ∉ S0 := fun hv => (mem_erase.mp (hTU' (hS0T hv))).1 rfl
              refine ⟨insert v S0, ?_, ?_, ?_⟩
              · exact insert_subset_iff.mpr ⟨hvU, hS0T.trans (hTU'.trans (erase_subset v U))⟩
              · rw [card_insert_of_notMem hv_not_S0, hS0c]; omega
              · intro e he hec
                by_cases hve : v ∈ e
                · have he'sub : e.erase v ⊆ T := by
                    intro x hx
                    have ⟨hxv, hxe⟩ := mem_erase.mp hx
                    have hxins := he hxe
                    rcases mem_insert.mp hxins with rfl | hxS0
                    · exact (hxv rfl).elim
                    · exact hS0T hxS0
                  have he'card : (e.erase v).card = r := by
                    have := card_erase_of_mem hve
                    omega
                  have hres := hTfalse (e.erase v) he'sub he'card
                  dsimp [c'] at hres
                  rwa [insert_erase hve] at hres
                · have hes0 : e ⊆ S0 := by
                    intro x hx
                    rcases mem_insert.mp (he hx) with rfl | hxS0
                    · exact (hve hx).elim
                    · exact hxS0
                  exact hS0false e hes0 hec
    intro a b
    exact hsum (a + b) a b rfl

end Erdos562R1H2R1H1R1H2

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1.H2 := by
  intro n
  obtain ⟨k, hk⟩ := Erdos562R1H2R1H1R1H2.ramsey_exists 3 n n
  refine ⟨k, fun c => ?_⟩
  have huniv : k ≤ (Finset.univ : Finset (Fin k)).card := by simp
  rcases hk (Finset.univ : Finset (Fin k)) huniv c with
    ⟨S, _, hSc, hStrue⟩ | ⟨S, _, hSc, hSfalse⟩
  · exact ⟨S, hSc, true, hStrue⟩
  · exact ⟨S, hSc, false, hSfalse⟩
