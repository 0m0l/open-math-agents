import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1`:
Extracts a maximal High-Slack core `E* ⊆ L_2` and splits `R1.H2.R1.H2.R1.H3.R1.H2` into:
- `H1`: Bipartite-Cut Subcubic-Inside + Galvin-Crossing (`E* = E_in ∪ E_cr`, `Δ(E_in) ≤ 3`,
  `Δ(E_cr) + deg_{E_in}(u) + deg_{E_in}(v) + t(u) + t(v) ≤ n`), OR Disjoint-Palette König
  (`E*` bipartite, `(k - 1)`-degenerate `L_{≥3}`, `k + Δ(E*) ≤ n`).
- `H2`: Narrowed open leaf excluding both Bipartite-Cut Subcubic+Galvin and Disjoint-Palette König. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `(n - 1)`-degenerate `L_{≥3}` with maximal High-Slack core `E*` solvable via Bipartite-Cut Subcubic+Galvin or Disjoint-Palette König. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2,
      (∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
        ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
          (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1) ∧
      ((∃ A : Finset (Fin n),
          let Ein := E0.filter (fun e => (e ∩ A).card ≠ 1)
          let Ecr := E0.filter (fun e => (e ∩ A).card = 1)
          (∀ v : Fin n, (Ein.filter fun e => v ∈ e).card ≤ 3) ∧
          ∃ D : ℕ, (∀ v : Fin n, (Ecr.filter fun e => v ∈ e).card ≤ D) ∧
            ∀ e ∈ Ecr, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              D + (Ein.filter fun f => u ∈ f).card + (Ein.filter fun f => v ∈ f).card +
                (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n) ∨
       (∃ A : Finset (Fin n), (∀ e ∈ E0, (e ∩ A).card = 1) ∧
          ∃ k D : ℕ, 1 ≤ k ∧ k + D ≤ n ∧
            (∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D) ∧
            (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < k)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed open leaf with maximal nonempty High-Slack core `E*` excluding Bipartite-Cut Subcubic+Galvin and Disjoint-Palette König. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
    (∀ b ∈ L, 2 * b.card < n) →
    n < (L.filter fun a => 3 ≤ a.card).card →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2, E0.Nonempty ∧
      (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        n + 2 ≤ (E0.filter fun f => u ∈ f).card + (E0.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card) ∧
      (∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card) ∧
      ¬ (∃ A : Finset (Fin n),
          let Ein := E0.filter (fun e => (e ∩ A).card ≠ 1)
          let Ecr := E0.filter (fun e => (e ∩ A).card = 1)
          (∀ v : Fin n, (Ein.filter fun e => v ∈ e).card ≤ 3) ∧
          ∃ D : ℕ, (∀ v : Fin n, (Ecr.filter fun e => v ∈ e).card ≤ D) ∧
            ∀ e ∈ Ecr, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              D + (Ein.filter fun f => u ∈ f).card + (Ein.filter fun f => v ∈ f).card +
                (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n) ∧
      ¬ (∃ A : Finset (Fin n), (∀ e ∈ E0, (e ∩ A).card = 1) ∧
          ∃ k D : ℕ, 1 ≤ k ∧ k + D ≤ n ∧
            (∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D) ∧
            (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < k))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hdense
  dsimp only
  intro hdeg3 ⟨E_init, hEiL2, hEi_ne, hEi_core, _, _, _⟩
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  let isCore (E : Finset (Finset (Fin n))) : Prop :=
    ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
        (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card
  let cores := L2.powerset.filter isCore
  have hEi_mem : E_init ∈ cores := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEiL2, hEi_core⟩
  obtain ⟨E0, hE0_mem, hE0_max_card⟩ := Finset.exists_max_image cores Finset.card ⟨E_init, hEi_mem⟩
  obtain ⟨hE0_pow, hE0_core⟩ := Finset.mem_filter.mp hE0_mem
  have hE0L2 : E0 ⊆ L2 := Finset.mem_powerset.mp hE0_pow
  have hE0_ne : E0.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hEi_ne) (hE0_max_card E_init hEi_mem))
  have hE0_peel : ∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
      ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
        (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1 := by
    intro F hFL2 hE0F hne
    have hlt : E0.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE0F, hne⟩)
    have hF_not : ¬ isCore F := fun hFc => by
      have hle := hE0_max_card F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFL2, hFc⟩); omega
    dsimp only [isCore] at hF_not; push Not at hF_not
    obtain ⟨e, heF, u, hu, v, hv, huv, hle⟩ := hF_not
    have he_not0 : e ∉ E0 := fun he0 => by
      have hc := hE0_core e he0 u hu v hv huv
      have h1 : (E0.filter fun f => u ∈ f).card ≤ (F.filter fun f => u ∈ f).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
      have h2 : (E0.filter fun f => v ∈ f).card ≤ (F.filter fun f => v ∈ f).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
      omega
    exact ⟨e, Finset.mem_sdiff.mpr ⟨heF, he_not0⟩, u, hu, v, hv, huv, by omega⟩
  by_cases hC1 : ∃ A : Finset (Fin n),
      (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun e => v ∈ e).card ≤ 3) ∧
      ∃ D : ℕ,
        (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card = 1)).filter fun e => v ∈ e).card ≤ D) ∧
        ∀ e ∈ E0.filter (fun e => (e ∩ A).card = 1), ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
          D + ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => u ∈ f).card +
            ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => v ∈ f).card +
            (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n
  · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, Or.inl hC1⟩
  · by_cases hC2 : ∃ A : Finset (Fin n), (∀ e ∈ E0, (e ∩ A).card = 1) ∧
        ∃ k D : ℕ, 1 ≤ k ∧ k + D ≤ n ∧
          (∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D) ∧
          (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < k)
    · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, Or.inr hC2⟩
    · have hv4 : ∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card := by
        by_contra hno4; push Not at hno4
        refine hC1 ⟨∅, fun v => ?_, 0, fun v => ?_, fun e he => by simp at he⟩
        · have heq : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext e; simp
          rw [heq]; have := hno4 v; omega
        · have heq : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext e; simp
          rw [heq]; simp
      exact h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hdense hdeg3
        ⟨E0, hE0L2, hE0_ne, hE0_core, hv4, hC1, hC2⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
