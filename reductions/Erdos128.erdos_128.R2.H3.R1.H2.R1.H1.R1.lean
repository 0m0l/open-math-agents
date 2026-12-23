import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1

/-!
# Reduction Erdos128.erdos_128.R2.H3.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R2.H3.R1.H2.R1.H1

Splits the saturated high-minimum-degree (`3 * δ(G) > n`) non-3-colorable step
`Erdos128.erdos_128.R2.H3.R1.H2.R1.H1` into the two structural halves of the
Brandt–Thomassé Vega-graph classification and blowup refutation:

- `H1`: Any finite triangle-free graph `M` (`|V| > 0`) with `5 * α(M) < 2 * |V|`,
  `3 * δ(M) > |V|`, and `50 * e(M[V']) > |V|^2` for every half-sized `V'`, cannot
  admit a surjective edge-reflecting map onto an active Vega graph `V_i(dy, de)` (`i ≥ 2`).
- `H2`: Every maximal triangle-free non-3-colorable graph `M` with `3 * δ(M) > |V|`
  admits a surjective edge-reflecting map onto an active Vega graph `V_i(dy, de)` (`i ≥ 2`).

Since the target already provides `saturated G` (maximal triangle-free), `¬ G.Colorable 3`,
`5 * α(G) < 2 * n`, `3 * δ(G) > n`, `12 ≤ n`, and the sparse-half negation, `main` directly
composes `H2` with `H1`.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V),
    0 < Fintype.card V → M.CliqueFree 3 →
    (∀ I : Set V, M.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (M.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    (∃ (i : ℕ) (dy de : Bool) (ψ : V → Fin (3 * i - 1) ⊕ Fin 8),
      2 ≤ i ∧
      let act : Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun v => match v with
        | .inl k => ¬ (de = true ∧ k.val = 2 * i - 1)
        | .inr j => ¬ (dy = true ∧ j.val = 1)
      let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun a b => match a, b with
        | .inl p, .inl q => let N := 3 * i - 1; let d := (q.val + N - p.val) % N; i ≤ d ∧ d ≤ 2 * i - 1
        | .inl p, .inr q | .inr q, .inl p =>
            (p.val < i ∧ (q.val = 2 ∨ q.val = 5)) ∨
            (i ≤ p.val ∧ p.val < 2 * i ∧ (q.val = 3 ∨ q.val = 6)) ∨
            (2 * i ≤ p.val ∧ (q.val = 4 ∨ q.val = 7))
        | .inr p, .inr q =>
            (p.val = 0 ∧ (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4)) ∨
            (q.val = 0 ∧ (p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4)) ∨
            (p.val = 1 ∧ (q.val = 5 ∨ q.val = 6 ∨ q.val = 7)) ∨
            (q.val = 1 ∧ (p.val = 5 ∨ p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 2 ∧ (q.val = 6 ∨ q.val = 7)) ∨ (q.val = 2 ∧ (p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 3 ∧ (q.val = 5 ∨ q.val = 7)) ∨ (q.val = 3 ∧ (p.val = 5 ∨ p.val = 7)) ∨
            (p.val = 4 ∧ (q.val = 5 ∨ q.val = 6)) ∨ (q.val = 4 ∧ (p.val = 5 ∨ p.val = 6))
      (∀ v, act (ψ v)) ∧ (∀ w, act w → ∃ v, ψ v = w) ∧ ∀ u v, M.Adj u v ↔ adj (ψ u) (ψ v)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V),
    M.CliqueFree 3 →
    (∀ u v : V, u ≠ v → ¬ M.Adj u v → ∃ w : V, M.Adj u w ∧ M.Adj v w) →
    (∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard) →
    ¬ M.Colorable 3 →
    (∃ (i : ℕ) (dy de : Bool) (ψ : V → Fin (3 * i - 1) ⊕ Fin 8),
      2 ≤ i ∧
      let act : Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun v => match v with
        | .inl k => ¬ (de = true ∧ k.val = 2 * i - 1)
        | .inr j => ¬ (dy = true ∧ j.val = 1)
      let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun a b => match a, b with
        | .inl p, .inl q => let N := 3 * i - 1; let d := (q.val + N - p.val) % N; i ≤ d ∧ d ≤ 2 * i - 1
        | .inl p, .inr q | .inr q, .inl p =>
            (p.val < i ∧ (q.val = 2 ∨ q.val = 5)) ∨
            (i ≤ p.val ∧ p.val < 2 * i ∧ (q.val = 3 ∨ q.val = 6)) ∨
            (2 * i ≤ p.val ∧ (q.val = 4 ∨ q.val = 7))
        | .inr p, .inr q =>
            (p.val = 0 ∧ (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4)) ∨
            (q.val = 0 ∧ (p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4)) ∨
            (p.val = 1 ∧ (q.val = 5 ∨ q.val = 6 ∨ q.val = 7)) ∨
            (q.val = 1 ∧ (p.val = 5 ∨ p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 2 ∧ (q.val = 6 ∨ q.val = 7)) ∨ (q.val = 2 ∧ (p.val = 6 ∨ p.val = 7)) ∨
            (p.val = 3 ∧ (q.val = 5 ∨ q.val = 7)) ∨ (q.val = 3 ∧ (p.val = 5 ∨ p.val = 7)) ∨
            (p.val = 4 ∧ (q.val = 5 ∨ q.val = 6)) ∨ (q.val = 4 ∧ (p.val = 5 ∨ p.val = 6))
      (∀ v, act (ψ v)) ∧ (∀ w, act w → ∃ v, ψ v = w) ∧ ∀ u v, M.Adj u v ↔ adj (ψ u) (ψ v))

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 V _ G hmid hsat hδ hcf
  rcases hmid with ⟨hn12, _, _, hα, _, _, _, hnot3, _, h50⟩
  exact h1 V G (by omega) hcf hα hδ h50 (h2 V G hcf hsat hδ hnot3)

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H1_R1
