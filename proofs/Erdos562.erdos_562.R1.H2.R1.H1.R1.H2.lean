import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1_H1_R1
import Mathlib

/-
Finite 2-color Ramsey theorem for 2-subsets (`ramsey2`) and 3-subsets (`ramsey3`),
proved by induction on `a + b` over `Finset V` subsets of a fixed ambient type `V : Type`.
-/

namespace Erdos562Ramsey3

private lemma exists_subset_of_le_card {V : Type} [DecidableEq V] (U : Finset V) {a : ℕ}
    (ha : a ≤ U.card) : ∃ S ⊆ U, S.card = a :=
  Finset.exists_subset_card_eq ha

private lemma ramsey2 (a b : ℕ) :
    ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] (U : Finset V), K ≤ U.card →
      ∀ c : Finset V → Bool,
        (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = 2 → c e = true) ∨
        (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = 2 → c e = false) := by
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] (U : Finset V), K ≤ U.card →
        ∀ c : Finset V → Bool,
          (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = 2 → c e = true) ∨
          (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = 2 → c e = false) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hab
      by_cases ha : a < 2
      · refine ⟨a, fun U hU c => Or.inl ?_⟩
        obtain ⟨S, hSU, hSc⟩ := exists_subset_of_le_card U hU
        refine ⟨S, hSU, hSc, fun e he he2 => ?_⟩
        have := Finset.card_le_card he
        omega
      · by_cases hb : b < 2
        · refine ⟨b, fun U hU c => Or.inr ?_⟩
          obtain ⟨S, hSU, hSc⟩ := exists_subset_of_le_card U hU
          refine ⟨S, hSU, hSc, fun e he he2 => ?_⟩
          have := Finset.card_le_card he
          omega
        · obtain ⟨K₁, hK₁⟩ := ih (a - 1 + b) (by omega) (a - 1) b rfl
          obtain ⟨K₂, hK₂⟩ := ih (a + (b - 1)) (by omega) a (b - 1) rfl
          refine ⟨K₁ + K₂ + 1, fun {V} _ U hU c => ?_⟩
          have hpos : 0 < U.card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          let U' := U.erase v
          have hU' : K₁ + K₂ ≤ U'.card := by
            dsimp [U']
            rw [Finset.card_erase_of_mem hv]
            omega
          let A := U'.filter (fun u => c ({v, u} : Finset V) = true)
          let B := U'.filter (fun u => c ({v, u} : Finset V) = false)
          have hAB : A.card + B.card = U'.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext u
              simp only [A, B, Finset.mem_union, Finset.mem_filter]
              cases c ({v, u} : Finset V) <;> simp
            · rw [Finset.disjoint_left]
              intro u huA huB
              have h1 := (Finset.mem_filter.mp huA).2
              have h2 := (Finset.mem_filter.mp huB).2
              simp [h1] at h2
          have hsplit : K₁ ≤ A.card ∨ K₂ ≤ B.card := by omega
          rcases hsplit with hA | hB
          · rcases hK₁ A hA c with ⟨S, hSA, hSc, hSe⟩ | ⟨S, hSA, hSc, hSe⟩
            · left
              have hvA : v ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
              have hvS : v ∉ S := fun h => hvA (hSA h)
              refine ⟨insert v S, Finset.insert_subset hv (hSA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
                by rw [Finset.card_insert_of_notMem hvS, hSc]; omega, fun e he he2 => ?_⟩
              by_cases hve : v ∈ e
              · have hev : (e.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, he2]
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hev
                have hu_mem : u ∈ e.erase v := hu ▸ Finset.mem_singleton_self u
                have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
                have huS : u ∈ S := by
                  rcases Finset.mem_insert.mp (he (Finset.erase_subset v e hu_mem)) with h | h
                  · exact (huv h).elim
                  · exact h
                have huA : c ({v, u} : Finset V) = true := (Finset.mem_filter.mp (hSA huS)).2
                have heq : e = {v, u} := by
                  rw [← Finset.insert_erase hve, hu]
                rwa [heq]
              · have heS : e ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he hx) with rfl | h
                  · exact (hve hx).elim
                  · exact h
                exact hSe e heS he2
            · right
              exact ⟨S, hSA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSe⟩
          · rcases hK₂ B hB c with ⟨S, hSB, hSc, hSe⟩ | ⟨S, hSB, hSc, hSe⟩
            · left
              exact ⟨S, hSB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSe⟩
            · right
              have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
              have hvS : v ∉ S := fun h => hvB (hSB h)
              refine ⟨insert v S, Finset.insert_subset hv (hSB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
                by rw [Finset.card_insert_of_notMem hvS, hSc]; omega, fun e he he2 => ?_⟩
              by_cases hve : v ∈ e
              · have hev : (e.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, he2]
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hev
                have hu_mem : u ∈ e.erase v := hu ▸ Finset.mem_singleton_self u
                have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
                have huS : u ∈ S := by
                  rcases Finset.mem_insert.mp (he (Finset.erase_subset v e hu_mem)) with h | h
                  · exact (huv h).elim
                  · exact h
                have huB : c ({v, u} : Finset V) = false := (Finset.mem_filter.mp (hSB huS)).2
                have heq : e = {v, u} := by
                  rw [← Finset.insert_erase hve, hu]
                rwa [heq]
              · have heS : e ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he hx) with rfl | h
                  · exact (hve hx).elim
                  · exact h
                exact hSe e heS he2
  exact hmain (a + b) a b rfl

private lemma ramsey3 (a b : ℕ) :
    ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] (U : Finset V), K ≤ U.card →
      ∀ c : Finset V → Bool,
        (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = 3 → c e = true) ∨
        (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = 3 → c e = false) := by
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] (U : Finset V), K ≤ U.card →
        ∀ c : Finset V → Bool,
          (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = 3 → c e = true) ∨
          (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = 3 → c e = false) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hab
      by_cases ha : a < 3
      · refine ⟨a, fun U hU c => Or.inl ?_⟩
        obtain ⟨S, hSU, hSc⟩ := exists_subset_of_le_card U hU
        refine ⟨S, hSU, hSc, fun e he he3 => ?_⟩
        have := Finset.card_le_card he
        omega
      · by_cases hb : b < 3
        · refine ⟨b, fun U hU c => Or.inr ?_⟩
          obtain ⟨S, hSU, hSc⟩ := exists_subset_of_le_card U hU
          refine ⟨S, hSU, hSc, fun e he he3 => ?_⟩
          have := Finset.card_le_card he
          omega
        · obtain ⟨K₁, hK₁⟩ := ih (a - 1 + b) (by omega) (a - 1) b rfl
          obtain ⟨K₂, hK₂⟩ := ih (a + (b - 1)) (by omega) a (b - 1) rfl
          obtain ⟨K₀, hK₀⟩ := ramsey2 K₁ K₂
          refine ⟨K₀ + 1, fun {V} _ U hU c => ?_⟩
          have hpos : 0 < U.card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          let U' := U.erase v
          have hU' : K₀ ≤ U'.card := by
            dsimp [U']
            rw [Finset.card_erase_of_mem hv]
            omega
          let c' : Finset V → Bool := fun p => c (insert v p)
          rcases hK₀ U' hU' c' with ⟨T, hTU', hTc, hTp⟩ | ⟨T, hTU', hTc, hTp⟩
          · rcases hK₁ T hTc.ge c with ⟨S, hST, hSc, hSe⟩ | ⟨S, hST, hSc, hSe⟩
            · left
              have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTU' h)).1 rfl
              have hvS : v ∉ S := fun h => hvT (hST h)
              refine ⟨insert v S, Finset.insert_subset hv (hST.trans (hTU'.trans (Finset.erase_subset _ _))),
                by rw [Finset.card_insert_of_notMem hvS, hSc]; omega, fun e he he3 => ?_⟩
              by_cases hve : v ∈ e
              · have he2 : (e.erase v).card = 2 := by
                  rw [Finset.card_erase_of_mem hve, he3]
                have heS : e.erase v ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he (Finset.erase_subset v e hx)) with h | h
                  · exact ((Finset.mem_erase.mp hx).1 h).elim
                  · exact h
                have h2 := hTp (e.erase v) (heS.trans hST) he2
                dsimp [c'] at h2
                rwa [Finset.insert_erase hve] at h2
              · have heS : e ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he hx) with rfl | h
                  · exact (hve hx).elim
                  · exact h
                exact hSe e heS he3
            · right
              exact ⟨S, hST.trans (hTU'.trans (Finset.erase_subset _ _)), hSc, hSe⟩
          · rcases hK₂ T hTc.ge c with ⟨S, hST, hSc, hSe⟩ | ⟨S, hST, hSc, hSe⟩
            · left
              exact ⟨S, hST.trans (hTU'.trans (Finset.erase_subset _ _)), hSc, hSe⟩
            · right
              have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTU' h)).1 rfl
              have hvS : v ∉ S := fun h => hvT (hST h)
              refine ⟨insert v S, Finset.insert_subset hv (hST.trans (hTU'.trans (Finset.erase_subset _ _))),
                by rw [Finset.card_insert_of_notMem hvS, hSc]; omega, fun e he he3 => ?_⟩
              by_cases hve : v ∈ e
              · have he2 : (e.erase v).card = 2 := by
                  rw [Finset.card_erase_of_mem hve, he3]
                have heS : e.erase v ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he (Finset.erase_subset v e hx)) with h | h
                  · exact ((Finset.mem_erase.mp hx).1 h).elim
                  · exact h
                have h2 := hTp (e.erase v) (heS.trans hST) he2
                dsimp [c'] at h2
                rwa [Finset.insert_erase hve] at h2
              · have heS : e ⊆ S := by
                  intro x hx
                  rcases Finset.mem_insert.mp (he hx) with rfl | h
                  · exact (hve hx).elim
                  · exact h
                exact hSe e heS he3
  exact hmain (a + b) a b rfl

end Erdos562Ramsey3

open Erdos562Ramsey3 in
theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1.H2 := by
  intro n
  obtain ⟨K, hK⟩ := ramsey3 n n
  refine ⟨K, fun c => ?_⟩
  rcases hK (Finset.univ : Finset (Fin K)) (by simp) c with
    ⟨S, _, hSc, hSe⟩ | ⟨S, _, hSc, hSe⟩
  · exact ⟨S, hSc, true, hSe⟩
  · exact ⟨S, hSc, false, hSe⟩
