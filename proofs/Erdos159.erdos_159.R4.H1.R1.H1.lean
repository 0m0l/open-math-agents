import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1
import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-!
`graphRamsey G H` is the infimum of the set `S(H)` of `N` such that every graph on `N` vertices
contains `G` or has `H` in its complement. For `m ≤ n`, `K_m ⊑ K_n`, so `S(K_n) ⊆ S(K_m)`, and
the infimum of `S(K_m)` is at most that of `S(K_n)` as soon as `S(K_n)` is nonempty.

Nonemptiness is the finite Ramsey theorem, proved here in the Erdős–Szekeres form inside one
graph (`ramsey_finset`): a set of at least `(s + t).choose s` vertices contains an `s`-clique or
an independent `t`-set (split off one vertex into neighbours and non-neighbours and use Pascal's
rule). With `s = 4`, a `4`-clique contains `C₄` (`cycleGraph 4 ≤ ⊤`), so
`(4 + n).choose 4 ∈ S(K_n)`.
-/

namespace OMA.Erdos159RamseyAux

open SimpleGraph

/-- Finite Ramsey bound inside one graph: every set of at least `(s + t).choose s` vertices
contains an `s`-clique of `G` or a `t`-clique of `Gᶜ`. -/
theorem ramsey_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (s t : ℕ) (X : Finset V), (s + t).choose s ≤ X.card →
      (∃ S ⊆ X, G.IsNClique s S) ∨ (∃ S ⊆ X, Gᶜ.IsNClique t S) := by
  intro s
  induction s with
  | zero =>
    intro t X _
    exact Or.inl ⟨∅, Finset.empty_subset _, isNClique_empty.mpr rfl⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      intro X _
      exact Or.inr ⟨∅, Finset.empty_subset _, isNClique_empty.mpr rfl⟩
    | succ t iht =>
      intro X hX
      have hpos : 0 < X.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hX
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      set A := (X.erase v).filter (fun w => G.Adj v w) with hA
      set B := (X.erase v).filter (fun w => ¬ G.Adj v w) with hB
      have hAB : A.card + B.card = (X.erase v).card :=
        Finset.card_filter_add_card_filter_not _
      rw [Finset.card_erase_of_mem hv] at hAB
      have hpascal : (s + 1 + (t + 1)).choose (s + 1) =
          (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        have e1 : s + 1 + (t + 1) = (s + 1 + t) + 1 := by omega
        have e2 : s + 1 + t = s + (t + 1) := by omega
        rw [e1, Nat.choose_succ_succ, e2]
      have hAX : ∀ x ∈ A, x ∈ X := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)
      have hBX : ∀ x ∈ B, x ∈ X := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)
      by_cases hAbig : (s + (t + 1)).choose s ≤ A.card
      · rcases ihs (t + 1) A hAbig with ⟨S, hSA, hS⟩ | ⟨S, hSA, hS⟩
        · left
          refine ⟨insert v S, ?_, hS.insert ?_⟩
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hv
            · exact hAX x (hSA hx)
          · intro b hb
            exact (Finset.mem_filter.mp (hSA hb)).2
        · right
          exact ⟨S, fun x hx => hAX x (hSA hx), hS⟩
      · have hBbig : (s + 1 + t).choose (s + 1) ≤ B.card := by omega
        rcases iht B hBbig with ⟨S, hSB, hS⟩ | ⟨S, hSB, hS⟩
        · left
          exact ⟨S, fun x hx => hBX x (hSB hx), hS⟩
        · right
          refine ⟨insert v S, ?_, hS.insert ?_⟩
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hv
            · exact hBX x (hSB hx)
          · intro b hb
            have hbB := Finset.mem_filter.mp (hSB hb)
            rw [compl_adj]
            exact ⟨fun h => (Finset.mem_erase.mp hbB.1).1 h.symm, hbB.2⟩

/-- A clique of size `n` gives a copy of `K_n`. -/
theorem isContained_of_isNClique {V : Type*} (G : SimpleGraph V) {n : ℕ} {S : Finset V}
    (hS : G.IsNClique n S) : (completeGraph (Fin n)).IsContained G := by
  have h : ¬ G.CliqueFree n := fun hf => hf S hS
  rw [cliqueFree_iff, not_isEmpty_iff] at h
  exact h

/-- `K_m` sits inside `K_n` for `m ≤ n`. -/
theorem complete_isContained {m n : ℕ} (hmn : m ≤ n) :
    (completeGraph (Fin m)).IsContained (completeGraph (Fin n)) :=
  ⟨⟨⟨Fin.castLE hmn, fun {a b} hab => by
      simp only [completeGraph, top_adj] at hab ⊢
      exact fun h => hab (Fin.castLE_injective hmn h)⟩, Fin.castLE_injective hmn⟩⟩

end OMA.Erdos159RamseyAux

open SimpleGraph OMA.Erdos159RamseyAux in
theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4_H1_R1.H1 := by
  intro m n hmn
  classical
  -- `R(C₄, Kₙ)` exists: `(4 + n).choose 4` vertices always suffice.
  have hne : ((4 + n).choose 4) ∈ {k : ℕ | ∀ C : SimpleGraph (Fin k),
      (cycleGraph 4).IsContained C ∨ (completeGraph (Fin n)).IsContained Cᶜ} := by
    intro C
    rcases ramsey_finset C 4 n Finset.univ (by simp) with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
    · left
      exact (IsContained.of_le le_top).trans (isContained_of_isNClique C hS)
    · right
      exact isContained_of_isNClique Cᶜ hS
  have hsub : ∀ k ∈ {k : ℕ | ∀ C : SimpleGraph (Fin k),
      (cycleGraph 4).IsContained C ∨ (completeGraph (Fin n)).IsContained Cᶜ},
      k ∈ {k : ℕ | ∀ C : SimpleGraph (Fin k),
        (cycleGraph 4).IsContained C ∨ (completeGraph (Fin m)).IsContained Cᶜ} := by
    intro k hk C
    rcases hk C with h | h
    · exact Or.inl h
    · exact Or.inr ((complete_isContained hmn).trans h)
  unfold graphRamsey
  exact Nat.sInf_le (hsub _ (Nat.sInf_mem ⟨_, hne⟩))
