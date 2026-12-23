import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1`:
Extracts a maximal `L_{≥3}` `n`-core `S3*` (`|S3*| ≥ n + 2`) and maximal High-Slack core `E* ⊆ L_2`,
and splits `R1.H2.R1.H2.R1.H2.R1.H3` into:
- `H1`: `|S3*| = n + 2` (unconditionally `n`-colorable via Non-Uniform Fisher) with `E*` solvable via
  Bipartite-Cut Subcubic-Inside + Galvin-Crossing (`Δ(E_in) ≤ 3`, `Δ(E_cr) + deg_{E_in}(u) + deg_{E_in}(v) + t(u) + t(v) ≤ n`).
- `H2`: Strictly denser `L_{≥3}` `n`-core (`n + 3 ≤ |S3*|`).
- `H3`: `|S3*| = n + 2` with nonempty `E*` failing Bipartite-Cut Subcubic+Galvin. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- H1: Exact `|S3*| = n + 2` maximal `L_{≥3}` `n`-core with `E*` solvable via Bipartite-Cut Subcubic+Galvin. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∃ S3 ⊆ L3, S3.card = n + 2 ∧
      (∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T → ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n)) →
    (∃ E0 ⊆ L2,
      (∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
        ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
          (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1) ∧
      ∃ A : Finset (Fin n),
        (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun e => v ∈ e).card ≤ 3) ∧
        ∃ D : ℕ,
          (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card = 1)).filter fun e => v ∈ e).card ≤ D) ∧
          ∀ e ∈ E0.filter (fun e => (e ∩ A).card = 1), ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
            D + ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => u ∈ f).card +
              ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => v ∈ f).card +
              (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Denser `L_{≥3}` `n`-core (`n + 3 ≤ |S3*|`). -/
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
    (∃ S3 ⊆ L.filter (fun a => 3 ≤ a.card), n + 3 ≤ S3.card ∧
      ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Exact `|S3*| = n + 2` core with nonempty `E*` failing Bipartite-Cut Subcubic+Galvin. -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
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
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∃ S3 ⊆ L3, S3.card = n + 2 ∧
      ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∃ E0 ⊆ L2, E0.Nonempty ∧
      (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        n + 2 ≤ (E0.filter fun f => u ∈ f).card + (E0.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card) ∧
      (∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card) ∧
      ¬ (∃ A : Finset (Fin n),
          (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun e => v ∈ e).card ≤ 3) ∧
          ∃ D : ℕ,
            (∀ v : Fin n, ((E0.filter (fun e => (e ∩ A).card = 1)).filter fun e => v ∈ e).card ≤ D) ∧
            ∀ e ∈ E0.filter (fun e => (e ∩ A).card = 1), ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              D + ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => u ∈ f).card +
                ((E0.filter (fun e => (e ∩ A).card ≠ 1)).filter fun f => v ∈ f).card +
                (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall
  dsimp only
  intro ⟨S_init, hSiL3, hSi_eq, hSi_deg⟩ ⟨E_init, hEiL2, hEi_ne, hEi_core, _, _⟩
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  let isCore3 (S : Finset (Finset (Fin n))) : Prop :=
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  let cores3 := L3.powerset.filter isCore3
  have hSi_mem : S_init ∈ cores3 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSiL3, hSi_deg⟩
  obtain ⟨S3, hS3_mem, hS3_max_card⟩ := Finset.exists_max_image cores3 Finset.card ⟨S_init, hSi_mem⟩
  obtain ⟨hS3_pow, hS3_deg⟩ := Finset.mem_filter.mp hS3_mem
  have hS3L3 : S3 ⊆ L3 := Finset.mem_powerset.mp hS3_pow
  have hS3_ge : n + 2 ≤ S3.card := by have := hS3_max_card S_init hSi_mem; omega
  by_cases hge3 : n + 3 ≤ S3.card
  · exact h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall ⟨S3, hS3L3, hge3, hS3_deg⟩
  · have hS3_eq : S3.card = n + 2 := by omega
    have hS3_peel : ∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T →
        ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n := by
      intro T hTL3 hS3T hne
      have hlt : S3.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS3T, hne⟩)
      have hT_not : ¬ isCore3 T := fun hTc => by
        have hle := hS3_max_card T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTL3, hTc⟩); omega
      dsimp only [isCore3] at hT_not; push Not at hT_not
      obtain ⟨a, haT, ha_lt⟩ := hT_not
      have ha_not : a ∉ S3 := fun haS => by
        have hdeg := hS3_deg a haS
        have hsub : (S3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆ (T.erase a).filter (fun b => (a ∩ b).Nonempty) :=
          Finset.filter_subset_filter _ (Finset.erase_subset_erase a hS3T)
        have := Finset.card_le_card hsub; omega
      exact ⟨a, Finset.mem_sdiff.mpr ⟨haT, ha_not⟩, ha_lt⟩
    let isCore2 (E : Finset (Finset (Fin n))) : Prop :=
      ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        n + 2 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card
    let cores2 := L2.powerset.filter isCore2
    have hEi_mem : E_init ∈ cores2 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEiL2, hEi_core⟩
    obtain ⟨E0, hE0_mem, hE0_max_card⟩ := Finset.exists_max_image cores2 Finset.card ⟨E_init, hEi_mem⟩
    obtain ⟨hE0_pow, hE0_core⟩ := Finset.mem_filter.mp hE0_mem
    have hE0L2 : E0 ⊆ L2 := Finset.mem_powerset.mp hE0_pow
    have hE0_ne : E0.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hEi_ne) (hE0_max_card E_init hEi_mem))
    have hE0_peel : ∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
        ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
          (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1 := by
      intro F hFL2 hE0F hne
      have hlt : E0.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE0F, hne⟩)
      have hF_not : ¬ isCore2 F := fun hFc => by
        have hle := hE0_max_card F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFL2, hFc⟩); omega
      dsimp only [isCore2] at hF_not; push Not at hF_not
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
    · exact h1 n L hn13 hsize hlin hcov ⟨S3, hS3L3, hS3_eq, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hC1⟩
    · have hv4 : ∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card := by
        by_contra hno4; push Not at hno4
        refine hC1 ⟨∅, fun v => ?_, 0, fun v => ?_, fun e he => by simp at he⟩
        · have heq : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext e; simp
          rw [heq]; have := hno4 v; omega
        · have heq : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext e; simp
          rw [heq]; simp
      exact h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall ⟨S3, hS3L3, hS3_eq, hS3_deg⟩
        ⟨E0, hE0L2, hE0_ne, hE0_core, hv4, hC1⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
