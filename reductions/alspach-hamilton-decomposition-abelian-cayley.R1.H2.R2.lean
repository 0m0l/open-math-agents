import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1
import Mathlib

/-!
# Alspach's conjecture: splitting the connection set

Reduction of `alspach-hamilton-decomposition-abelian-cayley.R1.H2` (connected `2k`-valent
Cayley graphs, `3 ≤ k`, on finite products of prime-power cyclic groups).

Credit: @zxcipo753

Following the splitting technique of Bermond, Favaron and Maheo (J. Combin. Theory Ser. B 46,
1989), we prove unconditionally:

* If `S` is the disjoint union of two symmetric connection sets `S₁` and `S \ S₁`, each
  generating the group, then Hamilton decompositions of `Cay(A, S₁)` and `Cay(A, S \ S₁)`
  combine into one of `Cay(A, S)`: the cycles are transported along the subgraph inclusions,
  the two families are edge-disjoint because every edge `{x, y}` has its difference `y - x`
  in exactly one part, and together they cover all edges.
* By strong induction on the valency, the conjecture for `3 ≤ k` therefore follows from

  - `H1`: the base valencies `6`, `8`, `10` (`3 ≤ k ≤ 5`), and
  - `H2`: valency `2k ≥ 12` for *indecomposable* connection sets, i.e. those with no
    split `S = S₁ ⊔ (S \ S₁)` into symmetric generating parts of even sizes at least `6`.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R2

open OMA.S_alspach_hamilton_decomposition_abelian_cayley SimpleGraph

/-- Base valencies `6`, `8` and `10`. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      3 ≤ k → k ≤ 5 →
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 2 * k →
      (cayley S).Connected →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

/-- Valency at least `12` with an indecomposable connection set. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      6 ≤ k →
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 2 * k →
      (cayley S).Connected →
      (¬ ∃ S₁ : Finset (∀ i : Fin r, ZMod (d i)), S₁ ⊆ S ∧ (∀ s ∈ S₁, -s ∈ S₁) ∧
        6 ≤ S₁.card ∧ 6 ≤ (S \ S₁).card ∧ Even S₁.card ∧
        (cayley S₁).Connected ∧ (cayley (S \ S₁)).Connected) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

section Walks
variable {V : Type} {G G' : SimpleGraph V}

theorem support_mapLe_eq (h : G ≤ G') {u v : V} (p : G.Walk u v) :
    (p.mapLe h).support = p.support := by
  simp [Walk.mapLe, Walk.support_map]

theorem edges_mapLe_eq (h : G ≤ G') {u v : V} (p : G.Walk u v) :
    (p.mapLe h).edges = p.edges := by
  simp [Walk.mapLe, Walk.edges_map]

theorem isHamiltonianCycle_mapLe [DecidableEq V] (h : G ≤ G') {u : V} {p : G.Walk u u}
    (hp : p.IsHamiltonianCycle) : (p.mapLe h).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one] at hp ⊢
  exact ⟨hp.1.mapLe h, by rw [support_mapLe_eq]; exact hp.2⟩

end Walks

section Cayley
variable {A : Type} [AddCommGroup A]

theorem cayley_mono {S T : Finset A} (h : S ⊆ T) : cayley S ≤ cayley T := by
  intro x y hxy
  unfold cayley at hxy ⊢
  rw [SimpleGraph.fromRel_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.imp (fun a => h a) (fun a => h a)⟩

theorem not_mem_both {S₁ S₂ : Finset A} (h₁ : (0 : A) ∉ S₁) (s₁ : ∀ s ∈ S₁, -s ∈ S₁)
    (h₂ : (0 : A) ∉ S₂) (s₂ : ∀ s ∈ S₂, -s ∈ S₂) (hd : Disjoint S₁ S₂) (e : Sym2 A)
    (e₁ : e ∈ (cayley S₁).edgeSet) (e₂ : e ∈ (cayley S₂).edgeSet) : False := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet,
      OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_adj_iff h₁ s₁] at e₁
    rw [SimpleGraph.mem_edgeSet,
      OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_adj_iff h₂ s₂] at e₂
    exact Finset.disjoint_left.mp hd e₁ e₂

theorem sdiff_symm [DecidableEq A] {S S₁ : Finset A} (hs : ∀ s ∈ S, -s ∈ S)
    (s₁ : ∀ s ∈ S₁, -s ∈ S₁) : ∀ s ∈ S \ S₁, -s ∈ S \ S₁ := by
  intro s hs'
  rw [Finset.mem_sdiff] at hs' ⊢
  exact ⟨hs _ hs'.1, fun h => hs'.2 (by simpa using s₁ _ h)⟩

theorem mem_split [DecidableEq A] {S S₁ : Finset A} (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    (hsub : S₁ ⊆ S) (s₁ : ∀ s ∈ S₁, -s ∈ S₁) (e : Sym2 A) (he : e ∈ (cayley S).edgeSet) :
    e ∈ (cayley S₁).edgeSet ∨ e ∈ (cayley (S \ S₁)).edgeSet := by
  have h₁ : (0 : A) ∉ S₁ := fun h => h0 (hsub h)
  have h₂ : (0 : A) ∉ S \ S₁ := fun h => h0 (Finset.mem_sdiff.mp h).1
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet,
      OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_adj_iff h0 hs] at he
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
      OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_adj_iff h₁ s₁,
      OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_adj_iff h₂
        (sdiff_symm hs s₁), Finset.mem_sdiff]
    by_cases hm : y - x ∈ S₁
    · exact Or.inl hm
    · exact Or.inr ⟨he, hm⟩

/-- Hamilton decompositions of the two parts of a symmetric split combine. -/
theorem combine [DecidableEq A] {S S₁ : Finset A} (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    (hsub : S₁ ⊆ S) (s₁ : ∀ s ∈ S₁, -s ∈ S₁) {k₁ k₂ : ℕ}
    (d₁ : ∃ (u : Fin k₁ → A) (c : ∀ j, (cayley S₁).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S₁).edgeSet, ∃ j, e ∈ (c j).edges))
    (d₂ : ∃ (u : Fin k₂ → A) (c : ∀ j, (cayley (S \ S₁)).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley (S \ S₁)).edgeSet, ∃ j, e ∈ (c j).edges)) :
    ∃ (u : Fin (k₁ + k₂) → A) (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges) := by
  obtain ⟨u₁, c₁, ham₁, dis₁, cov₁⟩ := d₁
  obtain ⟨u₂, c₂, ham₂, dis₂, cov₂⟩ := d₂
  have m₁ : cayley S₁ ≤ cayley S := cayley_mono hsub
  have m₂ : cayley (S \ S₁) ≤ cayley S := cayley_mono Finset.sdiff_subset
  have h₁ : (0 : A) ∉ S₁ := fun h => h0 (hsub h)
  have h₂ : (0 : A) ∉ S \ S₁ := fun h => h0 (Finset.mem_sdiff.mp h).1
  have hd : Disjoint S₁ (S \ S₁) := Finset.disjoint_sdiff
  let σ : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
  let U : Fin k₁ ⊕ Fin k₂ → A := Sum.elim u₁ u₂
  let C : ∀ i, (cayley S).Walk (U i) (U i) := fun i =>
    match i with
    | .inl a => (c₁ a).mapLe m₁
    | .inr b => (c₂ b).mapLe m₂
  have ham (i) : (C i).IsHamiltonianCycle := by
    cases i with
    | inl a => exact isHamiltonianCycle_mapLe m₁ (ham₁ a)
    | inr b => exact isHamiltonianCycle_mapLe m₂ (ham₂ b)
  have E₁ (a : Fin k₁) : (C (.inl a)).edges = (c₁ a).edges := edges_mapLe_eq m₁ (c₁ a)
  have E₂ (b : Fin k₂) : (C (.inr b)).edges = (c₂ b).edges := edges_mapLe_eq m₂ (c₂ b)
  have dis (i i' : Fin k₁ ⊕ Fin k₂) (hne : i ≠ i') :
      ∀ e ∈ (C i).edges, e ∉ (C i').edges := by
    intro e he he'
    cases i with
    | inl a =>
      cases i' with
      | inl a' =>
        exact dis₁ a a' (fun h => hne (by rw [h])) e
          (E₁ a ▸ he) (E₁ a' ▸ he')
      | inr b' =>
        have e₁ : e ∈ (c₁ a).edges := E₁ a ▸ he
        have e₂ : e ∈ (c₂ b').edges := E₂ b' ▸ he'
        exact not_mem_both h₁ s₁ h₂ (sdiff_symm hs s₁) hd e
          ((c₁ a).edges_subset_edgeSet e₁) ((c₂ b').edges_subset_edgeSet e₂)
    | inr b =>
      cases i' with
      | inl a' =>
        have e₁ : e ∈ (c₁ a').edges := E₁ a' ▸ he'
        have e₂ : e ∈ (c₂ b).edges := E₂ b ▸ he
        exact not_mem_both h₁ s₁ h₂ (sdiff_symm hs s₁) hd e
          ((c₁ a').edges_subset_edgeSet e₁) ((c₂ b).edges_subset_edgeSet e₂)
      | inr b' =>
        exact dis₂ b b' (fun h => hne (by rw [h])) e
          (E₂ b ▸ he) (E₂ b' ▸ he')
  refine ⟨fun j => U (σ j), fun j => C (σ j), fun j => ham (σ j),
    fun j j' hne => dis (σ j) (σ j') (fun h => hne (σ.injective h)), ?_⟩
  intro e he
  rcases mem_split h0 hs hsub s₁ e he with he | he
  · obtain ⟨a, ha⟩ := cov₁ e he
    refine ⟨σ.symm (.inl a), ?_⟩
    change e ∈ (C (σ (σ.symm (.inl a)))).edges
    rw [Equiv.apply_symm_apply, E₁]
    exact ha
  · obtain ⟨b, hb⟩ := cov₂ e he
    refine ⟨σ.symm (.inr b), ?_⟩
    change e ∈ (C (σ (σ.symm (.inr b)))).edges
    rw [Equiv.apply_symm_apply, E₂]
    exact hb

end Cayley

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H2 := by
  intro h1 h2 r d _ hpp S k
  induction k using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hk h0 hsym hcard hconn
    by_cases hsplit : ∃ S₁ : Finset (∀ i : Fin r, ZMod (d i)), S₁ ⊆ S ∧ (∀ s ∈ S₁, -s ∈ S₁) ∧
        6 ≤ S₁.card ∧ 6 ≤ (S \ S₁).card ∧ Even S₁.card ∧
        (cayley S₁).Connected ∧ (cayley (S \ S₁)).Connected
    · obtain ⟨S₁, hsub, s₁, c₁, c₂, ⟨m, hm⟩, con₁, con₂⟩ := hsplit
      have hc2 : (S \ S₁).card = S.card - S₁.card := Finset.card_sdiff_of_subset hsub
      have d₁ := ih m (by omega) S₁ (by omega) (fun h => h0 (hsub h)) s₁ (by omega) con₁
      have d₂ := ih (k - m) (by omega) (S \ S₁) (by omega)
        (fun h => h0 (Finset.mem_sdiff.mp h).1) (sdiff_symm hsym s₁) (by omega) con₂
      have hk' : m + (k - m) = k := by omega
      have res := combine h0 hsym hsub s₁ d₁ d₂
      rw [hk'] at res
      exact res
    · by_cases hk5 : k ≤ 5
      · exact h1 r d hpp S k hk hk5 h0 hsym hcard hconn
      · exact h2 r d hpp S k (by omega) h0 hsym hcard hconn hsplit

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R2
