import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1

open Finset

/-- Under the critical-graph density bound, a minimum counterexample admits
a partition with no critical four-coloring obstruction in either shore. -/
def H1 : Prop :=
  ( ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
    ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) → ¬ (∀ P : (W : Type) → SimpleGraph W → Prop,
    (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
    (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
    (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
    (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
    (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) →
    P U J) →
    18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4 ) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 9) → G.CliqueFree 9 → ¬ G.Colorable 8 →
    (∀ (W : Type) [Fintype W] (K : SimpleGraph W), Fintype.card W < Fintype.card V →
      (∀ v, (K.neighborSet v).ncard ≤ 9) → K.CliqueFree 9 → K.Colorable 8) →
    let colorable (J : SimpleGraph V) (S : Finset V) :=
      ∃ c : V → Fin 4, ∀ a ∈ S, ∀ b ∈ S, J.Adj a b → c a ≠ c b
    let critical (J : SimpleGraph V) (S : Finset V) :=
      ¬ colorable J S ∧ (∀ A ⊂ S, colorable J A) ∧
        ∀ K ≤ J, (∃ a ∈ S, ∃ b ∈ S, J.Adj a b ∧ ¬ K.Adj a b) → colorable K S
    ∃ S : Finset V, ∀ J ≤ G, ∀ A : Finset V, (A ⊆ S ∨ A ⊆ univ \ S) → ¬ critical J A

/-- A shore without a proper four-coloring contains a vertex-minimal and
edge-minimal obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V),
    let colorable (J : SimpleGraph V) (S : Finset V) :=
      ∃ c : V → Fin 4, ∀ a ∈ S, ∀ b ∈ S, J.Adj a b → c a ≠ c b
    let critical (J : SimpleGraph V) (S : Finset V) :=
      ¬ colorable J S ∧ (∀ A ⊂ S, colorable J A) ∧
        ∀ K ≤ J, (∃ a ∈ S, ∃ b ∈ S, J.Adj a b ∧ ¬ K.Adj a b) → colorable K S
    ¬ colorable G X → ∃ J ≤ G, ∃ S ⊆ X, critical J S

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3.H2 := by
  intro shores witness V _ G deg clique noColor minimal
  classical
  by_contra noSparse
  have density : OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1 := by
    intro U i J no4 proper nonOre
    by_contra! sparse
    exact noSparse ⟨U, i, J, no4, proper, nonOre, sparse⟩
  obtain ⟨S, noWitness⟩ := shores density V G deg clique noColor minimal
  have left : ∃ c : V → Fin 4, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b := by
    by_contra hn
    obtain ⟨J, hJG, A, hA, hCrit⟩ := witness V G S hn
    exact noWitness J hJG A (Or.inl hA) hCrit
  have right : ∃ c : V → Fin 4, ∀ a ∈ univ \ S, ∀ b ∈ univ \ S, G.Adj a b → c a ≠ c b := by
    by_contra hn
    obtain ⟨J, hJG, A, hA, hCrit⟩ := witness V G (univ \ S) hn
    exact noWitness J hJG A (Or.inr hA) hCrit
  obtain ⟨c, hc⟩ := left
  obtain ⟨d, hd⟩ := right
  let e (v : V) : Fin 8 :=
    if v ∈ S then ⟨(c v).val, by have := (c v).isLt; omega⟩
    else ⟨(d v).val + 4, by have := (d v).isLt; omega⟩
  apply noColor
  refine ⟨SimpleGraph.Coloring.mk e (fun {u v} huv he => ?_)⟩
  have h := congrArg Fin.val he
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact hc u hu v hv huv (Fin.ext (by simpa [e, hu, hv] using h))
  · have := (c u).isLt
    simp [e, hu, hv] at h
    omega
  · have := (c v).isLt
    simp [e, hu, hv] at h
    omega
  · exact hd u (by simp [hu]) v (by simp [hv]) huv (Fin.ext (by simpa [e, hu, hv] using h))

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1
