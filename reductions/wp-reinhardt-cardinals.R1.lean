import OMAStatements.S_wp_reinhardt_cardinals

/-!
# Relative-consistency split (`Con(ZF)` vs `ZF(j)` with nontrivial elementary embedding) and foundation/empty-set uniqueness for Reinhardt cardinals

Reduces `OMA.S_wp_reinhardt_cardinals.main` by proving unconditionally for any countable model
`E : Membership` of `ModelsZFWithEmbedding E id`:
1. **Irreflexivity (`∀ a, ¬ E a a`)** and **asymmetry (`∀ a b, E a b → ¬ E b a`)** of internal
   membership, derived from pairing and foundation.
2. **Existence and uniqueness of the empty set** (`∃! e, IsEmptySet E e`), from the empty-set and
   extensionality axioms.
3. **Elementary embedding of the identity** (`IsElementaryEmbedding E id`).
4. Splits the consistency of Reinhardt cardinals into:
   * `H1`: Existence of a countable model of `ZF` (`∃ E₀, ModelsZFWithEmbedding E₀ id`).
   * `H2`: Relative consistency: from any countable model `E₀` of `ZF` (carrying irreflexivity,
     asymmetry, and unique empty set), there exist `E` and `j` satisfying
     `ModelsZFWithEmbedding E j ∧ IsElementaryEmbedding E j ∧ IsNontrivial j`.
-/

namespace OMA.R_wp_reinhardt_cardinals_R1

open OMA.S_wp_reinhardt_cardinals

private lemma mem_irrefl_of_zf {E : Membership} {j : ℕ → ℕ}
    (hE : ModelsZFWithEmbedding E j) (a : ℕ) : ¬ E a a := by
  intro haa
  obtain ⟨p, hp⟩ := hE.2.2.1 a a
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  have hma : m = a := by
    rcases (hp m).mp hm_mem with rfl | rfl <;> rfl
  subst hma
  exact hm_min m hm_mem haa

private lemma mem_asymm_of_zf {E : Membership} {j : ℕ → ℕ}
    (hE : ModelsZFWithEmbedding E j) {a b : ℕ} (hab : E a b) : ¬ E b a := by
  intro hba
  obtain ⟨p, hp⟩ := hE.2.2.1 a b
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  rcases (hp m).mp hm_mem with rfl | rfl
  · exact hm_min b ((hp b).mpr (Or.inr rfl)) hba
  · exact hm_min a ((hp a).mpr (Or.inl rfl)) hab

private lemma exists_unique_empty_of_zf {E : Membership} {j : ℕ → ℕ}
    (hE : ModelsZFWithEmbedding E j) : ∃! e : ℕ, IsEmptySet E e := by
  obtain ⟨e, he⟩ := hE.2.1
  refine ⟨e, he, fun e' he' => ?_⟩
  exact hE.1 e' e (fun x => ⟨fun h => (he' x h).elim, fun h => (he x h).elim⟩)

private lemma id_isElementaryEmbedding (E : Membership) : IsElementaryEmbedding E id := by
  intro n φ v
  rfl

/-- Countable ground model of ZF (with trivial identity embedding `id`). -/
def H1 : Prop :=
  ∃ E₀ : Membership, ModelsZFWithEmbedding E₀ id

/-- Relative consistency of a Reinhardt cardinal over ZF: from any countable model `E₀` of ZF
(with irreflexive, asymmetric membership, unique empty set, and trivial elementary embedding `id`),
there exists a countable model `(E, j)` of `ZF(j)` with nontrivial elementary embedding `j`. -/
def H2 : Prop :=
  ∀ E₀ : Membership, ModelsZFWithEmbedding E₀ id →
    IsElementaryEmbedding E₀ id →
    (∀ a, ¬ E₀ a a) →
    (∀ a b, E₀ a b → ¬ E₀ b a) →
    (∃! e : ℕ, IsEmptySet E₀ e) →
    ∃ (E : Membership) (j : ℕ → ℕ),
      ModelsZFWithEmbedding E j ∧ IsElementaryEmbedding E j ∧ IsNontrivial j

theorem main : H1 → H2 → type_of% @OMA.S_wp_reinhardt_cardinals.main := by
  intro h1 h2
  obtain ⟨E₀, hE₀⟩ := h1
  exact h2 E₀ hE₀ (id_isElementaryEmbedding E₀) (mem_irrefl_of_zf hE₀)
    (fun _ _ h => mem_asymm_of_zf hE₀ h) (exists_unique_empty_of_zf hE₀)

end OMA.R_wp_reinhardt_cardinals_R1
