import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R2 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H2
-- Credit: @wzcxykcywl233

/-!
A short entrance into a finite set, a two-state seed, and bounded inverse
expansion on that set imply an explicit reset-word bound. The two residual
obligations concern machines without these local witnesses.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2

private lemma cover_by_preimages {α σ : Type} (M : DFA α σ) (C : Finset σ) (L : ℕ)
    (grow : ∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
      ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
        ∀ q ∈ U, M.evalFrom q w ∈ T) (k : ℕ) :
    ∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → C.card - T.card ≤ k →
      ∃ w : List α, w.length ≤ k * L ∧ ∀ q ∈ C, M.evalFrom q w ∈ T := by
  classical
  induction k with
  | zero =>
    intro T hTC htwo hd
    have hCT : C.card ≤ T.card := by omega
    have heq : T = C := Finset.eq_of_subset_of_card_le hTC hCT
    subst T
    exact ⟨[], by simp, fun q hq => by simpa using hq⟩
  | succ k ih =>
    intro T hTC htwo hd
    by_cases hCT : C.card ≤ T.card
    · have heq : T = C := Finset.eq_of_subset_of_card_le hTC hCT
      subst T
      exact ⟨[], by simp, fun q hq => by simpa using hq⟩
    · obtain ⟨U, u, hUC, hlt, hu, hmap⟩ := grow T hTC htwo (by omega)
      obtain ⟨v, hv, hvmap⟩ := ih U hUC (by omega) (by omega)
      refine ⟨v ++ u, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · intro q hq
        rw [DFA.evalFrom_of_append]
        exact hmap _ (hvmap q hq)

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (¬ ∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H2 := by
  intro hp hs α σ inst M hn hsync hreach hpair hrank
  classical
  by_cases hcert : ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2
  · obtain ⟨C, S, enter, seed, root, L, hSC, htwo, _, _, _, henter, hseed, hg, hb⟩ := hcert
    obtain ⟨w, hw, hmaps⟩ := cover_by_preimages M C L hg (C.card - 2) S hSC
      (by omega) (by omega)
    refine ⟨enter ++ w ++ seed, ⟨root, ?_⟩, ?_⟩
    · intro q
      simp only [DFA.evalFrom_of_append]
      exact hseed _ (hmaps _ (henter q))
    · simp only [List.length_append]
      omega
  · by_cases hperm : ∃ a : α, Function.Bijective (fun q => M.step q a)
    · exact hp M hn hsync hreach hpair hrank hperm hcert
    · exact hs M hn hsync hreach hpair hrank hperm hcert

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2
