import OMAStatements.S_mo_323325
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Finset.Card

open OMA.S_mo_323325

namespace KatetovProof

variable {I V : Type}

private theorem sparse (g : I → I) (s : Finset I) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j : I, ∀ k ∈ s, g k = i → k = j := by
  classical
  by_cases h : s ⊆ s.image g
  · have hinj := Finset.injOn_of_card_image_eq
      (Finset.card_image_le.antisymm (Finset.card_le_card h))
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (h hi)
    exact ⟨i, hi, j, fun k hk e => hinj hk hj (e.trans he.symm)⟩
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    exact ⟨i, hi, i, fun k hk e => (hn (Finset.mem_image.mpr ⟨k, hk, e⟩)).elim⟩

private theorem finiteColor (g : I → I) (s : Finset I) :
    ∃ c : I → Fin 3, ∀ i ∈ s, g i ≠ i → c (g i) ≠ c i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, j, hj⟩ := sparse g s hs
      obtain ⟨c, hc⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      have third : ∀ a b : Fin 3, ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by decide
      obtain ⟨d, ha, hb⟩ := third (c (g i)) (c j)
      refine ⟨fun k => if k = i then d else c k, ?_⟩
      intro k hk hne
      dsimp only
      by_cases e : k = i
      · subst k
        rw [if_neg hne, if_pos rfl]
        exact ha.symm
      · rw [if_neg e]
        by_cases f : g k = i
        · rw [if_pos f, hj k hk f]
          exact hb
        · rw [if_neg f]
          exact hc k (Finset.mem_erase.mpr ⟨e, hk⟩) hne
    · exact ⟨fun _ => 0, fun k hk => (hs ⟨k, hk⟩).elim⟩

private theorem color (g : I → I) :
    ∃ c : I → Fin 3, ∀ i : I, g i ≠ i → c (g i) ≠ c i := by
  classical
  choose f hf using finiteColor g
  obtain ⟨c, hc⟩ := Finset.rado_selection (β := fun _ : I => Fin 3) f
  refine ⟨c, fun i h => ?_⟩
  obtain ⟨s, hs, he⟩ := hc {i, g i}
  rw [he (g i) (by simp), he i (by simp)]
  exact hf s i (hs (by simp)) h

private theorem rigid (U : UltrafilterData I) (g : I → I)
    (hg : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) :
    U.U (fun i => g i = i) := by
  obtain ⟨c, hc⟩ := color g
  have large : ∃ a : Fin 3, U.U (fun i => c i = a) := by
    rcases U.ultra (fun i => c i = 0) with h | h
    · exact ⟨0, h⟩
    rcases U.ultra (fun i => c i = 1) with k | k
    · exact ⟨1, k⟩
    have last : ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a = 2 := by decide
    exact ⟨2, U.upward (fun i hi => last (c i) hi.1 hi.2) (U.inter h k)⟩
  obtain ⟨a, ha⟩ := large
  refine U.upward ?_ (U.inter (hg _ ha) ha)
  intro i hi
  exact Classical.byContradiction fun h => hc i h (hi.1.trans hi.2.symm)

private theorem fixed (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hp : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hf : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  have gen : kI (ultGen U) = ultGen U := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep (kI (ultGen U))
    rw [← hg]
    apply Quotient.sound
    apply rigid U g
    intro P hP
    obtain ⟨f, he, h⟩ := hp P (ultGen U) ⟨id, rfl, hP⟩
    have eq : U.U (fun i => f i = g i) := Quotient.exact (he.trans hg.symm)
    refine U.upward ?_ (U.inter eq h)
    intro i hi
    exact (congrArg P hi.1).mp hi.2
  refine ⟨gen, fun y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  exact (hf f (ultGen U)).trans (congrArg (ultFunc U f) gen)

end KatetovProof

open KatetovProof

theorem OMA.solution : type_of% @OMA.S_mo_323325.main := by
  exact ⟨fun g => color g, fun U g => rigid U g, fun U k kI => fixed U k kI,
    fun U e hp hf => (fixed U e e hp hf).2⟩
