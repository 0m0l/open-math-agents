import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Unique and repeated decagon supports in the girth-ten branch

H1 is the direct natural theorem for a finite cubic graph whose C10 vertex
supports cover the vertices uniquely, with no odd cycle and no C4, C6 or C8.
H2 retains every original girth-ten parent premise and adds two distinct C10
supports through one vertex. The reduction splits on support uniqueness.
No hypothesis of H1 excludes C10 itself.

The original girth-ten parent geometry and attribution are preserved from
merged PR #174580 by RocketGorilla. The separate H1 proof adapts Jonas Jakob
Gebendorfer's dodecagonal first-return mechanism to decagons, using a new
period-three turn schedule and decagonal arithmetic.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2

open SimpleGraph Finset Function

/-- Unique C10 supports force a dyadic cycle under the actual graph hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (_x : V),
    (∀ v : V, ∃ c : (cycleGraph 10).Copy G, v ∈ Set.range c) →
    (∀ (c d : (cycleGraph 10).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d) →
    (∀ v, G.degree v = 3) →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The entire original girth-ten branch with repeated C10 support at one vertex. -/
def H2 : Prop :=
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
    cycleGraph 10 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 10).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 10).Copy G, ∃ w : Fin 10 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 10, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 10, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 10).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 →
      c1 3 = c2 3 ∨ c1 9 = c2 9) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ v : V, ∃ c d : (cycleGraph 10).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ Set.range c ≠ Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro hq1 hpair V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  by_cases hunique : ∀ (c d : (cycleGraph 10).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d
  · obtain ⟨x⟩ := hconn.nonempty
    have hcover' : ∀ v : V, ∃ c : (cycleGraph 10).Copy G, v ∈ Set.range c := by
      intro v
      obtain ⟨c, hc⟩ := hcover v
      exact ⟨c, 0, hc⟩
    exact hq1 V G x hcover' hunique hdeg hodd h4 h6 h8
  · push Not at hunique
    obtain ⟨c, d, v, hc, hd, hne⟩ := hunique
    exact hpair V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h16 hcover
      hcollar hoverlap heven hsize hpow hprime hinvol ⟨v, c, d, hc, hd, hne⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2
