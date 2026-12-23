import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Removing the two-dodecagon permutation-label family from the girth-twelve branch

H2 gives a C32 from three proper involutory graph labels and the two incident
sixth-power relations. The permutation action may have point stabilizers.
H1 retains every original girth-twelve premise and excludes this presentation.
The original parent geometry and its attribution are retained from merged PR #174580.
This reduction does not assert that its remaining H1 or the original problem is solved.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset Function

/-- The exact girth-twelve branch without a proper two-dodecagon permutation labeling. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (¬ ∃ g : Fin 3 → Equiv.Perm V,
      (∀ i, g i * g i = 1) ∧ (∀ x, Injective (fun i => g i x)) ∧
      (g 0 * g 1) ^ 6 = 1 ∧ (g 1 * g 2) ^ 6 = 1 ∧
      (∀ x y, G.Adj x y ↔ ∃ i, y = g i x)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The C32 theorem for proper involutory permutation labels, with an explicit basepoint. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (g : Fin 3 → Equiv.Perm V) (x : V),
    (∀ i, g i * g i = 1) →
    (∀ y, Injective (fun i => g i y)) →
    (g 0 * g 1) ^ 6 = 1 →
    (g 1 * g 2) ^ 6 = 1 →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ y i, G.Adj y (g i y)) →
    cycleGraph 32 ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro hrest h66 V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  by_cases hpresentation : ∃ g : Fin 3 → Equiv.Perm V,
      (∀ i, g i * g i = 1) ∧ (∀ x, Injective (fun i => g i x)) ∧
      (g 0 * g 1) ^ 6 = 1 ∧ (g 1 * g 2) ^ 6 = 1 ∧
      (∀ x y, G.Adj x y ↔ ∃ i, y = g i x)
  · rcases hpresentation with ⟨g, hgi, hginj, h01, h12pair, hge⟩
    obtain ⟨x⟩ := hconn.nonempty
    have hstep : ∀ y i, G.Adj y (g i y) := by
      intro y i
      exact (hge y (g i y)).mpr ⟨i, rfl⟩
    have hc32 := h66 V G g x hgi hginj h01 h12pair hbip h4 h6 h8 h10 hstep
    exact ⟨5, by decide, by simpa using hc32⟩
  · exact hrest V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
      hcollar hoverlap heven hsize hpow hprime hinvol hpresentation

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R1
