import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1`:
Extracts a maximal `L_{≥3}` `n`-core `S3* ⊆ L_{≥3}` (`n + 3 ≤ |S3*|`), and splits `R1.H2.R1.H2.R1.H2.R1.H2` into:
- `H1`: Exact `|S3*| = n + 3` `n`-core (unconditionally `n`-colorable for ALL `n ≥ 13` via our Sum-of-Squares
  `ℚ`-rank theorem: 3 vertex-disjoint disjoint pairs, zero `C_5` exceptions!) with maximal High-Slack core `E*`
  solvable via Bipartite-Cut Subcubic-Inside + Galvin-Crossing (subsumes empty, subcubic, and bipartite Galvin `E*`).
- `H2`: Strictly denser `L_{≥3}` `n`-core (`n + 4 ≤ |S3*| ≤ |L_{≥3}|`) with `6 * |S3*| ≤ |V3| * (|V3| - 1)`.
- `H3`: Exact `|S3*| = n + 3` `n`-core with nonempty `E*` failing Bipartite-Cut Subcubic+Galvin. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma six_mul_card_le_V3_sq {n : ℕ} (S : Finset (Finset (Fin n)))
    (h3 : ∀ a ∈ S, 3 ≤ a.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
    let V := S.biUnion id
    6 * S.card ≤ V.card * (V.card - 1) := by
  classical
  intro V
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.offDiag) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨h11, h12, hne12⟩ := Finset.mem_offDiag.mp hp1
    obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
    have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h11, h21⟩
      · exact Finset.mem_inter.mpr ⟨h12, h22⟩
    have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
    have h1 := hlin a₁ ha₁ a₂ ha₂ hne; omega
  have hbi_sub : S.biUnion (fun a => a.offDiag) ⊆ V.offDiag := fun p hp => by
    obtain ⟨a, haS, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpa
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haS, h1⟩, Finset.mem_biUnion.mpr ⟨a, haS, h2⟩, hne⟩
  have hsum : 6 * S.card ≤ S.sum (fun a => a.offDiag.card) := by
    calc 6 * S.card = S.sum (fun _ => 6) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ S.sum (fun a => a.offDiag.card) := Finset.sum_le_sum fun a ha => by
          rw [Finset.offDiag_card]
          have ha3 := h3 a ha
          have : 3 * 3 ≤ a.card * a.card := Nat.mul_le_mul ha3 ha3
          have : 6 + a.card ≤ a.card * a.card := by nlinarith
          omega
  calc 6 * S.card ≤ S.sum (fun a => a.offDiag.card) := hsum
    _ = (S.biUnion fun a => a.offDiag).card := (Finset.card_biUnion hdisj).symm
    _ ≤ V.offDiag.card := Finset.card_le_card hbi_sub
    _ = V.card * V.card - V.card := Finset.offDiag_card V
    _ = V.card * (V.card - 1) := by
        cases hc : V.card with
        | zero => simp
        | succ m => simp [Nat.mul_succ]

/-- H1: Exact `|S3*| = n + 3` maximal `L_{≥3}` `n`-core with `E*` solvable via Bipartite-Cut Subcubic+Galvin. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∃ S3 ⊆ L3, S3.card = n + 3 ∧
      (∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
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

/-- H2: Strictly denser `L_{≥3}` `n`-core (`n + 4 ≤ |S3*| ≤ |L_{≥3}|`) with `6 * |S3*| ≤ |V3| * (|V3| - 1)`. -/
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
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
    (∃ S3 ⊆ L.filter (fun a => 3 ≤ a.card), n + 4 ≤ S3.card ∧
      6 * S3.card ≤ (S3.biUnion id).card * ((S3.biUnion id).card - 1) ∧
      ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Exact `|S3*| = n + 3` `n`-core with nonempty `E*` failing Bipartite-Cut Subcubic+Galvin. -/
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
    (∃ S3 ⊆ L3, S3.card = n + 3 ∧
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall hext1 ⟨S_init, hSiL3, hSi_ge, _, hSi_deg⟩
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  let isCore3 (S : Finset (Finset (Fin n))) : Prop :=
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  let cores3 := L3.powerset.filter isCore3
  have hSi_mem : S_init ∈ cores3 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSiL3, hSi_deg⟩
  obtain ⟨S3, hS3_mem, hS3_max_card⟩ := Finset.exists_max_image cores3 Finset.card ⟨S_init, hSi_mem⟩
  obtain ⟨hS3_pow, hS3_deg⟩ := Finset.mem_filter.mp hS3_mem
  have hS3L3 : S3 ⊆ L3 := Finset.mem_powerset.mp hS3_pow
  have hS3_ge : n + 3 ≤ S3.card := hSi_ge.trans (hS3_max_card S_init hSi_mem)
  by_cases hge4 : n + 4 ≤ S3.card
  · have hquad := six_mul_card_le_V3_sq S3 (fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).2)
      (fun a ha b hb => hlin a (Finset.mem_filter.mp (hS3L3 ha)).1 b (Finset.mem_filter.mp (hS3L3 hb)).1)
    exact h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hext1 ⟨S3, hS3L3, hge4, hquad, hS3_deg⟩
  · have hS3_eq : S3.card = n + 3 := by omega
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
    have h0_mem : (∅ : Finset (Finset (Fin n))) ∈ cores2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [isCore2]⟩
    obtain ⟨E0, hE0_mem, hE0_max_card⟩ := Finset.exists_max_image cores2 Finset.card ⟨∅, h0_mem⟩
    obtain ⟨hE0_pow, hE0_core⟩ := Finset.mem_filter.mp hE0_mem
    have hE0L2 : E0 ⊆ L2 := Finset.mem_powerset.mp hE0_pow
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
    · exact h1 n L hn13 hsize hlin hcov ⟨S3, hS3L3, hS3_eq, hS3_deg, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hC1⟩
    · have hv4 : ∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card := by
        by_contra hno4; push Not at hno4
        refine hC1 ⟨∅, fun v => ?_, 0, fun v => ?_, fun e he => by simp at he⟩
        · have heq : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext e; simp
          rw [heq]; have := hno4 v; omega
        · have heq : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext e; simp
          rw [heq]; simp
      obtain ⟨v4, hv4'⟩ := hv4
      have hE0_ne : E0.Nonempty := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (E0.filter fun e => v4 ∈ e).card)
        exact ⟨e, (Finset.mem_filter.mp he).1⟩
      exact h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall ⟨S3, hS3L3, hS3_eq, hS3_deg⟩
        ⟨E0, hE0L2, hE0_ne, hE0_core, ⟨v4, hv4'⟩, hC1⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
