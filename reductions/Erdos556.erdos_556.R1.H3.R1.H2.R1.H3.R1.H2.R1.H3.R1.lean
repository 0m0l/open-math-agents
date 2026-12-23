import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3.R1`

Clean 2-way split of Theorem 4.1 (`H3`) into Outcome A (`H1`) and Outcome B (`H2`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

/-- Outcome A of Theorem 4.1 (`k >= 13`): every pair `u, v ∈ S` and distinct `x1, x2 ∈ X`
admit an `X`-spanning Red path in `X ∪ ((S.erase u).erase v)`. -/
def H1 : Prop :=
  ∀ (N k h : ℕ), 13 ≤ k → h ≤ 1 →
    ∀ (R B G : SimpleGraph (Fin N)) (S M X : Finset (Fin N)),
      (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
      (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
      Disjoint S M → X ⊆ M → X.card = k →
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
      (∀ x ∈ X, (S.card - h + 1) / 2 ≤ (S.filter (R.Adj x)).card) →
      2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
      ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨
       (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
       (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨
       (k = 13 ∧ S.card = 38 ∧ M.card = 29)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ R) →
      ¬ (cycleGraph (2 * k + 1) ⊑ B) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
        ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
          (∀ z ∈ l, z ∈ X ∪ ((S.erase u).erase v)) ∧ l.IsChain R.Adj ∧
          ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2) →
      ∃ V1 V2 : Finset (Fin N),
        V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
        S.card ≤ V1.card + V2.card + 2 ∧
        V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

/-- Outcome B of Theorem 4.1 (`k >= 13`): some `u, v ∈ S` and distinct `x1, x2 ∈ X`
lack an `X`-spanning Red path in `X ∪ ((S.erase u).erase v)`. -/
def H2 : Prop :=
  ∀ (N k h : ℕ), 13 ≤ k → h ≤ 1 →
    ∀ (R B G : SimpleGraph (Fin N)) (S M X : Finset (Fin N)),
      (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
      (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
      Disjoint S M → X ⊆ M → X.card = k →
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
      (∀ x ∈ X, (S.card - h + 1) / 2 ≤ (S.filter (R.Adj x)).card) →
      2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
      ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨
       (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
       (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨
       (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧
          ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧ ∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ R) →
      ¬ (cycleGraph (2 * k + 1) ⊑ B) →
      (∃ u ∈ S, ∃ v ∈ S, ∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧
        ¬ ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
          (∀ z ∈ l, z ∈ X ∪ ((S.erase u).erase v)) ∧ l.IsChain R.Adj ∧
          ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2) →
      ∃ V1 V2 : Finset (Fin N),
        V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
        S.card ≤ V1.card + V2.card + 2 ∧
        V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro hOA hOB N k hk13 R B G S M hcov hdisjRB hdisjRG hdisjBG hdisjSM hS_ind hG_le1 hbr hnoR hnoB
  classical
  have hG_card : ∀ x ∈ M, (S.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    Finset.card_le_one.mpr (fun u hu v hv => hG_le1 x hx u (Finset.mem_filter.mp hu).1
      v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  -- Extract `h`, bounds, and branch condition!
  have hparams : ∃ h : ℕ, h ≤ 1 ∧ (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) ∧
      2 * k + 3 ≤ S.card ∧ S.card ≤ 3 * k ∧ 2 * k + 1 ≤ M.card ∧
      ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨
       (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
       (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨
       (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧
          ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧ ∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v)) := by
    rcases hbr with ⟨hk17, a, ha_gt, ha_le, hs_le, hm_eq, hdens⟩ | ⟨rfl, hs37, hm29, hnoG⟩ | ⟨hk_in, hs3k, hm_ge⟩ | ⟨rfl, hs38, hm29, M0, hM0sub, hM0card, hM0noG⟩
    · have ha_sum : a + S.card ≤ 8 * k + 1 := by omega
      have h29 : 29 * k + 1 ≤ 10 * S.card := by
        by_contra hlt; push Not at hlt
        have h1 : (8 * k + 1) * (8 * k) ≤ 6 * (S.card * S.card + k * (8 * k + 1 - 2 * S.card)) := by
          have hstep : a * S.card + k * (8 * k + 1 - (a + S.card)) ≤ S.card * S.card + k * (8 * k + 1 - 2 * S.card) := by
            zify [ha_sum, show 2 * S.card ≤ 8 * k + 1 by omega]
            have hka : (k : ℤ) ≤ (S.card : ℤ) := by omega
            have has : (a : ℤ) ≤ (S.card : ℤ) := by omega
            nlinarith
          rw [hm_eq] at hdens; omega
        zify [show 2 * S.card ≤ 8 * k + 1 by omega] at h1
        have hltZ : 10 * (S.card : ℤ) ≤ 29 * (k : ℤ) := by omega
        have hkZ : (17 : ℤ) ≤ (k : ℤ) := by omega
        have hsZ : (2 * k + 2 : ℤ) ≤ (S.card : ℤ) := by omega
        nlinarith
      exact ⟨1, le_rfl, hG_card, by omega, hs_le, by omega, Or.inl ⟨hk17, rfl, h29⟩⟩
    · exact ⟨0, by omega, fun x hx => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => hnoG x hx v hv)) |>.le,
        by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl, hs37, hm29, rfl⟩)⟩
    · have hks : k = 14 ∨ k = 15 ∨ k = 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in; exact hk_in
      exact ⟨1, le_rfl, hG_card, by omega, by omega, hm_ge, Or.inr (Or.inr (Or.inl ⟨hk_in, hs3k, rfl⟩))⟩
    · exact ⟨1, le_rfl, hG_card, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, hs38, hm29, M0, hM0sub, hM0card, hM0noG⟩))⟩
  obtain ⟨h, hh1, hG_h, hS_ge, hS_le, hM_ge, hbr'⟩ := hparams
  -- Majority colour split on `M`!
  let d0 := (S.card - h + 1) / 2
  let MR := M.filter (fun x => d0 ≤ (S.filter (R.Adj x)).card)
  let MB := M.filter (fun x => d0 ≤ (S.filter (B.Adj x)).card)
  have hM_cov : M ⊆ MR ∪ MB := by
    intro x hx
    have hS_split : S ⊆ S.filter (R.Adj x) ∪ S.filter (B.Adj x) ∪ S.filter (G.Adj x) := by
      intro v hv
      have hne : x ≠ v := fun heq => Finset.disjoint_left.mp hdisjSM (heq ▸ hv) hx
      rcases hcov x v hne with hR | hB | hG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hR⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hG⟩)
    have h1 := (Finset.card_le_card hS_split).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := hG_h x hx
    by_cases hR : d0 ≤ (S.filter (R.Adj x)).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hR⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by dsimp only [d0] at *; omega⟩)
  have hMR_MB : M.card ≤ MR.card + MB.card := (Finset.card_le_card hM_cov).trans (Finset.card_union_le _ _)
  have hdisp : ∀ (R' B' : SimpleGraph (Fin N)) (Mmaj : Finset (Fin N)),
      (∀ u v, u ≠ v → R'.Adj u v ∨ B'.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (R'.Adj u v ∧ B'.Adj u v)) →
      (∀ u v, ¬ (R'.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (B'.Adj u v ∧ G.Adj u v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ R') →
      ¬ (cycleGraph (2 * k + 1) ⊑ B') →
      Mmaj ⊆ M → k ≤ Mmaj.card →
      (∀ x ∈ Mmaj, d0 ≤ (S.filter (R'.Adj x)).card) →
      ∃ V1 V2 : Finset (Fin N),
        V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
        S.card ≤ V1.card + V2.card + 2 ∧
        V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
        (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B'.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B'.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, R'.Adj u v)) ∨
         ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R'.Adj u v) ∧
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R'.Adj u v) ∧
          (∀ u ∈ V1, ∀ v ∈ V2, B'.Adj u v))) := by
    intro R' B' Mmaj hcov' hRB' hRG' hBG' hnoR' hnoB' hMsub hMk hMdeg
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hMk
    by_cases hA : ∀ u ∈ S, ∀ v ∈ S, ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
        ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
          (∀ z ∈ l, z ∈ X ∪ ((S.erase u).erase v)) ∧ l.IsChain R'.Adj ∧
          ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2
    · exact hOA N k h hk13 hh1 R' B' G S M X hcov' hRB' hRG' hBG' hdisjSM (hXsub.trans hMsub) hXcard
        hS_ind hG_h (fun x hx => hMdeg x (hXsub hx)) hS_ge hS_le hM_ge
        (hbr'.imp_right (fun h1 => h1.imp_right (fun h2 => h2.imp_right (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩))))
        hnoR' hnoB' hA
    · have hOB_ex : ∃ u ∈ S, ∃ v ∈ S, ∃ x1 ∈ X, ∃ x2 ∈ X, x1 ≠ x2 ∧
          ¬ ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
            (∀ z ∈ l, z ∈ X ∪ ((S.erase u).erase v)) ∧ l.IsChain R'.Adj ∧
            ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
        simpa only [not_forall, exists_prop] using hA
      exact hOB N k h hk13 hh1 R' B' G S M X hcov' hRB' hRG' hBG' hdisjSM (hXsub.trans hMsub) hXcard
        hS_ind hG_h (fun x hx => hMdeg x (hXsub hx)) hS_ge hS_le hM_ge hbr' hnoR' hnoB' hOB_ex
  by_cases hRmaj : k ≤ MR.card
  · exact hdisp R B MR hcov hdisjRB hdisjRG hdisjBG hnoR hnoB (Finset.filter_subset _ _) hRmaj
      (fun x hx => (Finset.mem_filter.mp hx).2)
  · obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hdisp B R MB (fun u v hne => by rcases hcov u v hne with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
        (fun u v ⟨h1, h2⟩ => hdisjRB u v ⟨h2, h1⟩) hdisjBG hdisjRG hnoB hnoR
        (Finset.filter_subset _ _) (by omega) (fun x hx => (Finset.mem_filter.mp hx).2)
    exact ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7.symm⟩

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
