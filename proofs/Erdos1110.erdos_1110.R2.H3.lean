import OMAReductions.R_Erdos1110_erdos_1110_R2
import Mathlib

/-! Iterating the extension step from the empty set gives an increasing chain of finite pairwise
coprime sets of non-representable numbers, one new element per step; their union is infinite. -/

namespace OMA.E1110H3

theorem build (P : ℕ → Prop)
    (h2 : ∀ F : Finset ℕ, (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Nat.Coprime a b) → (∀ n ∈ F, P n) →
      ∃ n : ℕ, n ∉ F ∧ P n ∧ ∀ m ∈ F, Nat.Coprime n m) :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧ ∀ n ∈ A, P n := by
  classical
  let Good : Finset ℕ → Prop := fun F =>
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Nat.Coprime a b) ∧ (∀ n ∈ F, P n)
  have step : ∀ F : {F : Finset ℕ // Good F}, ∃ G : {F : Finset ℕ // Good F},
      F.1 ⊆ G.1 ∧ G.1.card = F.1.card + 1 := by
    rintro ⟨F, hF1, hF2⟩
    obtain ⟨n, hnF, hPn, hcop⟩ := h2 F hF1 hF2
    refine ⟨⟨insert n F, ?_, ?_⟩, Finset.subset_insert _ _, Finset.card_insert_of_notMem hnF⟩
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hcop b hb
      · exact (hcop a ha).symm
      · exact hF1 a ha b hb hab
    · intro m hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hPn
      · exact hF2 m hm
  choose f hf1 hf2 using step
  let s : ℕ → {F : Finset ℕ // Good F} := fun k => f^[k] ⟨∅, by simp [Good]⟩
  have hsucc : ∀ k, s (k + 1) = f (s k) := fun k => Function.iterate_succ_apply' f k _
  have hmono : Monotone (fun k => (s k).1) := by
    apply monotone_nat_of_le_succ
    intro k
    show (s k).1 ⊆ (s (k + 1)).1
    rw [hsucc]; exact hf1 _
  have hcard : ∀ k, (s k).1.card = k := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih => rw [hsucc, hf2, ih]
  refine ⟨⋃ k, ((s k).1 : Set ℕ), ?_, ?_, ?_⟩
  · intro hfin
    obtain ⟨T, hT⟩ := hfin.exists_finset_coe
    have hsub : ∀ k, (s k).1 ⊆ T := by
      intro k x hx
      have : x ∈ (⋃ k, ((s k).1 : Set ℕ)) := Set.mem_iUnion.mpr ⟨k, hx⟩
      rw [← hT] at this
      exact_mod_cast this
    have := Finset.card_le_card (hsub (T.card + 1))
    rw [hcard] at this
    omega
  · intro a ha b hb hab
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    have hai : a ∈ (s (max i j)).1 := hmono (le_max_left i j) hi
    have hbj : b ∈ (s (max i j)).1 := hmono (le_max_right i j) hj
    exact (s (max i j)).2.1 a hai b hbj hab
  · intro n hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    exact (s i).2.2 n hi

end OMA.E1110H3

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R2.H3 := by
  intro _ h2 p q hqp hq hpq hne
  exact OMA.E1110H3.build _ (h2 p q hqp hq hpq hne)
