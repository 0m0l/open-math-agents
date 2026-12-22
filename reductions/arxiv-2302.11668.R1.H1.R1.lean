import OMAReductions.R_arxiv_2302_11668_R1

-- Reduction arxiv-2302.11668.R1.H1.R1 of step H1 of arxiv-2302.11668.R1
-- Credit: @auto-network
-- H1: the small-graph table. Every connected graph on 2 to 7 vertices is one of the eight graphs of
--     the family B of arXiv 2508.19617 (as lex edge masks) or has a 2/5-colouring with demand 4/5 at
--     leaves and 1 elsewhere. H2: the base lemma (Lemma 5/2 of the paper, in hammock form).
-- H3: the induction for graphs on at least 8 vertices, stated as the implication from H1 and H2.

namespace OMA.R_arxiv_2302_11668_R1_H1_R1
open OMA.S_arxiv_2302_11668

open Classical in
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), G.Connected →
    2 ≤ Fintype.card W → Fintype.card W ≤ 7 →
    (∃ p ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ)),
      Nonempty (SimpleGraph.fromRel (fun a b : Fin p.1 => a.1 < b.1 ∧
        p.2.testBit (a.1 * (2 * p.1 - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) ≃g G)) ∨
    ∃ w : Finset W → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ v, ∑ S, (if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, (if G.degree v = 1 then (4 / 5 : ℝ) else 1) ≤
        ∑ S, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0

open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∀ v, (∑ S, if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, 1 ≤ ∑ S, if v ∈ S ∨ (∃ u ∈ S, G.Adj u v) then w S else 0

open Classical in
def H3 : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), G.Connected →
    2 ≤ Fintype.card W → Fintype.card W ≤ 7 →
    (∃ p ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ)),
      Nonempty (SimpleGraph.fromRel (fun a b : Fin p.1 => a.1 < b.1 ∧
        p.2.testBit (a.1 * (2 * p.1 - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) ≃g G)) ∨
    ∃ w : Finset W → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ v, ∑ S, (if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, (if G.degree v = 1 then (4 / 5 : ℝ) else 1) ≤
        ∑ S, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0) →
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∀ v, (∑ S, if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, 1 ≤ ∑ S, if v ∈ S ∨ (∃ u ∈ S, G.Adj u v) then w S else 0) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → fdn G < 5 / 2 → Fintype.card V ≤ 7

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2302_11668_R1.H1 := fun h1 h2 h3 => h3 h1 h2

end OMA.R_arxiv_2302_11668_R1_H1_R1
