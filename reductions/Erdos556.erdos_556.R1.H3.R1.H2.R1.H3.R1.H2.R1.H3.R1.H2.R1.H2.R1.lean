import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (N k h eA : ℕ), 13 ≤ k → h ≤ 1 →
  ∀ (R B G : SimpleGraph (Fin N)) (S M W A B0 M1 M2 : Finset (Fin N)) (z0 y0 : Fin N),
  let dW := (S.card - h + 1) / 2 - 2
  let g := W.card - 2 * dW
  (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
  (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
  Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
  2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
  W ⊆ S → W.card = S.card - 2 → A = W.filter (R.Adj z0) → B0 = W \ A →
  A.card = dW + eA → eA ≤ g + 2 → z0 ∈ M1 → y0 ∈ M2 →
  (A.filter (R.Adj y0)).card ≤ 2 → dW ≤ (W.filter (R.Adj y0)).card →
  M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card) →
  M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
    (B0.filter (B.Adj y)).card ≤ if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) →
  (((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
    (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1)) ∧ (k ≤ M1.card ∨ k ≤ M2.card) ∨
   (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧ ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧
    (∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v) ∧ (13 ≤ (M1 ∩ M0).card ∨ 13 ≤ (M2 ∩ M0).card))) →
  ¬ (cycleGraph (2 * k + 1) ⊑ R) → ¬ (cycleGraph (2 * k + 1) ⊑ B) →
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
  V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
  (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
   ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

def H2 : Prop :=
  ∀ (N h eA : ℕ), h ≤ 1 →
  ∀ (R B G : SimpleGraph (Fin N)) (S M M0 W A B0 M1 M2 : Finset (Fin N)) (z0 y0 : Fin N),
  (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
  (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
  Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
  S.card = 38 → M.card = 29 → M0 ⊆ M → 15 ≤ M0.card → (∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v) →
  W ⊆ S → W.card = 36 → A = W.filter (R.Adj z0) → B0 = W \ A →
  A.card = 17 + eA → eA ≤ 4 → z0 ∈ M1 → y0 ∈ M2 →
  (A.filter (R.Adj y0)).card ≤ 2 → 17 ≤ (W.filter (R.Adj y0)).card →
  M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ 6 - eA ∧ A.card - 6 ≤ (A.filter (R.Adj x)).card) →
  M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min 6 (max 3 (2 + h + eA)) ∧
    (B0.filter (B.Adj y)).card ≤ if eA = 4 ∧ h = 1 then 2 else 5 - eA) →
  M ⊆ M1 ∪ M2 → (M1 ∩ M0).card ≤ 12 → (M2 ∩ M0).card ≤ 12 →
  ¬ (cycleGraph 27 ⊑ R) → ¬ (cycleGraph 27 ⊑ B) →
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
  V1.card ≤ 26 ∧ V2.card ≤ 26 ∧
  (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
   ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 N k h eA hk13 hh1 R B G S M W A B0 M1 M2 z0 y0 dW g hcov hdisj hSM hSind hGh
    hSge hSle hMge hWS hWcard hA hB0 hAcard heA hz0 hy0 hyA hyW hM1 hM2 hbr hnoR hnoB
  rcases hbr with hbr1 | ⟨hk13', hS38, hM29, M0, hM0M, hM0card, hM0G, hcases⟩
  · exact h1 N k h eA hk13 hh1 R B G S M W A B0 M1 M2 z0 y0 hcov hdisj hSM hSind hGh
      hSge hSle hMge hWS hWcard hA hB0 hAcard heA hz0 hy0 hyA hyW hM1 hM2 (Or.inl hbr1) hnoR hnoB
  · by_cases h13 : 13 ≤ (M1 ∩ M0).card ∨ 13 ≤ (M2 ∩ M0).card
    · exact h1 N k h eA hk13 hh1 R B G S M W A B0 M1 M2 z0 y0 hcov hdisj hSM hSind hGh
        hSge hSle hMge hWS hWcard hA hB0 hAcard heA hz0 hy0 hyA hyW hM1 hM2
        (Or.inr ⟨hk13', hS38, hM29, M0, hM0M, hM0card, hM0G, h13⟩) hnoR hnoB
    · push Not at h13
      have hsub : M ⊆ M1 ∪ M2 := (hcases.resolve_left (fun h' => by omega)).resolve_left (fun h' => by omega)
      subst hk13'
      have hdW : dW = 17 := by dsimp only [dW]; omega
      have hW36 : W.card = 36 := by omega
      have hg : g = 2 := by dsimp only [g]; omega
      rw [hdW] at hAcard hyW
      rw [hg] at heA hM1 hM2
      exact h2 N h eA hh1 R B G S M M0 W A B0 M1 M2 z0 y0 hcov hdisj hSM hSind hGh
        hS38 hM29 hM0M hM0card hM0G hWS hW36 hA hB0 hAcard heA hz0 hy0 hyA hyW hM1 hM2
        hsub (by omega) (by omega) hnoR hnoB

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
