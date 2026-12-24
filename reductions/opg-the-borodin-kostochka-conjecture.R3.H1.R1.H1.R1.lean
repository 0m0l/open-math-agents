import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1

/-- Potential bounds for the complete graph on five vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5))) →
    18 * Fintype.card V = 8 * G.edgeSet.ncard + 10 ∧
    ∀ S : Set V, S.Nonempty → S ≠ Set.univ →
      (18 : ℤ) ≤ 18 * (S.ncard : ℤ) - 8 * ((G.induce S).edgeSet.ncard : ℤ)

/-- Ore composition preserves the full and proper-set potential bounds. -/
def H2 : Prop :=
  let bounds (V : Type) [Fintype V] (G : SimpleGraph V) :=
    18 * Fintype.card V = 8 * G.edgeSet.ncard + 10 ∧
    ∀ S : Set V, S.Nonempty → S ≠ Set.univ →
      (18 : ℤ) ≤ 18 * (S.ncard : ℤ) - 8 * ((G.induce S).edgeSet.ncard : ℤ)
  ∀ (M N W : Type) [Fintype M] [Fintype N] [Fintype W]
    (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
    bounds M A → bounds N B → A.Adj x y →
    (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
    (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
    (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
    (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
      B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) →
    bounds W K

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1.H1 := by
  classical
  intro base step U _ G hOre
  let P (V : Type) (J : SimpleGraph V) : Prop :=
    ∀ [Fintype V], 18 * Fintype.card V = 8 * J.edgeSet.ncard + 10 ∧
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ →
        (18 : ℤ) ≤ 18 * (S.ncard : ℤ) - 8 * ((J.induce S).edgeSet.ncard : ℤ)
  have hb : ∀ V (J : SimpleGraph V), Nonempty (J ≃g (⊤ : SimpleGraph (Fin 5))) → P V J :=
    fun V J h _ => base V J h
  have hs : ∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
      (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
      (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
      (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
        B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K := by
    intro M N W A B K x y z S e hA hB hxy hS hSc hLeft hRight hCross _
    letI : Fintype M := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
    letI : Fintype {n : N // n ≠ z} :=
      Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
    let f (n : N) : Option {n : N // n ≠ z} := if h : n ≠ z then some ⟨n, h⟩ else none
    have hf : Function.LeftInverse (fun o => o.elim z Subtype.val) f := by
      intro n
      by_cases hn : n = z <;> simp [f, hn]
    letI : Fintype N := Fintype.ofInjective f hf.injective
    exact step M N W A B K x y z S e (@hA ‹Fintype M›) (@hB ‹Fintype N›)
      hxy hS hSc hLeft hRight hCross
  exact hOre P hb hs

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1
