import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-
# Reduction of H2 via the Double Vertex-Sum `G* := K ⊕_z K^T`

Target: `OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1.H2`
(No simple cubic bipartite brace `K` with `k ≥ 8` vertices per part and girth at least 8 outside
a distinguished vertex `z` admits a Pfaffian signing with a single negative edge `(z, b₀)`.)

In this reduction we prove completely in Lean:
1. Given any counterexample `(K, z, b₀)` to `H2`, we construct the symmetric double vertex-sum
   `G* := K ⊕_z K^T` on `m := 2k - 1` vertices per part by gluing `K - z` and `(K - z)^T`
   along the matching `{(b, b') | adj z b}` of 3 cut edges.
2. `G*` is simple, 3-regular on both sides, and 3-edge-connected (proved directly from the
   brace property of `K`).
3. Every perfect matching `σ` of `G*` uses exactly one cut edge `(b*, b*')`, decomposing into a
   pair `(σ₁, σ₂)` of perfect matchings of `K` with `σ₁ z = σ₂ z = b*`. Embedding into
   `Fin (2k)` yields `sign σ = -sign swapSides * sign σ₁ * sign σ₂⁻¹ = -sign swapSides`, so
   the single negative edge sign cancels (`(-1)² = +1`) and `G*` is det-extremal.
4. Because `K - z` has girth at least 8, every 6-cycle in `G*` uses at least 2 vertices from the
   3-vertex cut set `N_K(z)`, so `G*` contains no two vertex-disjoint 6-cycles.
5. Every 4-cycle-free simple cubic bipartite graph on `Fin 7 × Fin 7` (the Heawood graph) contains
   two vertex-disjoint 6-cycles.
6. By strong induction on `m`, combining `H1` (McCuaig 2000 cubic brace theorem) and `H2`
   (Funk-Jackson-Labbate-Sheehan 2003 / McCuaig 2000 vertex-sum decomposition of non-brace
   3-edge-connected det-extremal cubic bipartite graphs), every 3-edge-connected det-extremal simple
   cubic bipartite graph contains two vertex-disjoint 6-cycles, contradicting (4).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- McCuaig (2000), Theorem 1: every det-extremal simple cubic bipartite brace has 7 vertices per
part. -/
def H1 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop),
    3 ≤ k →
    (∀ i, (Finset.univ.filter (fun j => adj i j)).card = 3) →
    (∀ j, (Finset.univ.filter (fun i => adj i j)).card = 3) →
    (∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (Finset.univ.filter (fun j => ∃ i ∈ S, adj i j)).card) →
    (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) →
    k = 7

/-- Funk-Jackson-Labbate-Sheehan (2003) / McCuaig (2000): every non-brace 3-edge-connected
det-extremal simple cubic bipartite graph decomposes as a vertex-sum of two strictly smaller
3-edge-connected det-extremal simple cubic bipartite graphs whose vertex-deleted halves embed
vertex-disjointly into the original graph. -/
def H2 : Prop :=
  ∀ (m : ℕ) (adj : Fin m → Fin m → Prop),
    3 ≤ m →
    (∀ i, (univ.filter (adj i)).card = 3) →
    (∀ j, (univ.filter (fun i => adj i j)).card = 3) →
    (∀ U V : Finset (Fin m), 0 < U.card + V.card → U.card + V.card < 2 * m →
      3 ≤ (∑ a ∈ U, (Vᶜ.filter (adj a)).card) + (∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card)) →
    (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) →
    (∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card + 2 ≤ m ∧
      (univ.filter (fun j => ∃ i ∈ S, adj i j)).card < S.card + 2) →
    ∃ (m₁ m₂ : ℕ) (adj₁ : Fin m₁ → Fin m₁ → Prop) (adj₂ : Fin m₂ → Fin m₂ → Prop)
      (z₁ : Fin m₁) (z₂ : Fin m₂)
      (f₁A f₁B : Fin m₁ → Fin m) (f₂A f₂B : Fin m₂ → Fin m),
      3 ≤ m₁ ∧ m₁ < m ∧ 3 ≤ m₂ ∧ m₂ < m ∧
      (∀ i, (univ.filter (adj₁ i)).card = 3) ∧
      (∀ j, (univ.filter (fun i => adj₁ i j)).card = 3) ∧
      (∀ U V : Finset (Fin m₁), 0 < U.card + V.card → U.card + V.card < 2 * m₁ →
        3 ≤ (∑ a ∈ U, (Vᶜ.filter (adj₁ a)).card) + (∑ b ∈ V, (Uᶜ.filter (fun a => adj₁ a b)).card)) ∧
      (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m₁), (∀ i, adj₁ i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) ∧
      (∀ i, (univ.filter (adj₂ i)).card = 3) ∧
      (∀ j, (univ.filter (fun i => adj₂ i j)).card = 3) ∧
      (∀ U V : Finset (Fin m₂), 0 < U.card + V.card → U.card + V.card < 2 * m₂ →
        3 ≤ (∑ a ∈ U, (Vᶜ.filter (adj₂ a)).card) + (∑ b ∈ V, (Uᶜ.filter (fun a => adj₂ a b)).card)) ∧
      (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m₂), (∀ i, adj₂ i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) ∧
      (∀ x y, x ≠ z₁ → y ≠ z₁ → f₁A x = f₁A y → x = y) ∧ Function.Injective f₁B ∧
      Function.Injective f₂A ∧ (∀ x y, x ≠ z₂ → y ≠ z₂ → f₂B x = f₂B y → x = y) ∧
      (∀ x y, x ≠ z₁ → f₁A x ≠ f₂A y) ∧ (∀ x y, y ≠ z₂ → f₁B x ≠ f₂B y) ∧
      (∀ i j, i ≠ z₁ → adj₁ i j → adj (f₁A i) (f₁B j)) ∧
      (∀ i j, j ≠ z₂ → adj₂ j i → adj (f₂A i) (f₂B j))

section Helpers

/- ### 1. Double counting and 3-edge-connectivity of cubic bipartite braces -/

private lemma sum_filter_comm {k : ℕ} (adj : Fin k → Fin k → Prop)
    (S T : Finset (Fin k)) :
    ∑ i ∈ S, (T.filter (fun j => adj i j)).card =
      ∑ j ∈ T, (S.filter (fun i => adj i j)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

private lemma cut_balance {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (U V : Finset (Fin k)) :
    (∑ a ∈ U, (V.filter (adj a)).card) + (∑ a ∈ U, (Vᶜ.filter (adj a)).card) = 3 * U.card ∧
    (∑ a ∈ U, (V.filter (adj a)).card) + (∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card) = 3 * V.card := by
  constructor
  · rw [← Finset.sum_add_distrib]
    have hsplit : ∀ a ∈ U, (V.filter (adj a)).card + (Vᶜ.filter (adj a)).card = 3 := by
      intro a _
      have hunion : V.filter (adj a) ∪ Vᶜ.filter (adj a) = univ.filter (adj a) := by
        ext b
        simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
        tauto
      have hdisj : Disjoint (V.filter (adj a)) (Vᶜ.filter (adj a)) :=
        Finset.disjoint_left.mpr fun b h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hrow a]
    calc
      ∑ a ∈ U, ((V.filter (adj a)).card + (Vᶜ.filter (adj a)).card)
          = ∑ _a ∈ U, 3 := Finset.sum_congr rfl hsplit
      _ = 3 * U.card := by simp [mul_comm]
  · rw [sum_filter_comm adj U V, ← Finset.sum_add_distrib]
    have hsplit : ∀ b ∈ V, (U.filter (fun a => adj a b)).card +
        (Uᶜ.filter (fun a => adj a b)).card = 3 := by
      intro b _
      have hunion : U.filter (fun a => adj a b) ∪ Uᶜ.filter (fun a => adj a b) =
          univ.filter (fun a => adj a b) := by
        ext a
        simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
        tauto
      have hdisj : Disjoint (U.filter (fun a => adj a b)) (Uᶜ.filter (fun a => adj a b)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcol b]
    calc
      ∑ b ∈ V, ((U.filter (fun a => adj a b)).card + (Uᶜ.filter (fun a => adj a b)).card)
          = ∑ _b ∈ V, 3 := Finset.sum_congr rfl hsplit
      _ = 3 * V.card := by simp [mul_comm]

private lemma card_sdiff_nbr_le_cut {k : ℕ} (adj : Fin k → Fin k → Prop)
    (U V : Finset (Fin k)) :
    ((univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V).card ≤
      ∑ a ∈ U, (Vᶜ.filter (adj a)).card := by
  rw [sum_filter_comm adj U Vᶜ]
  have hsub : (univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V ⊆ Vᶜ := by
    intro j hj
    exact mem_compl.mpr (mem_sdiff.mp hj).2
  have h1 : ((univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V).card ≤
      ∑ j ∈ (univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V, (U.filter (fun i => adj i j)).card := by
    calc
      ((univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V).card
          = ∑ _j ∈ (univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V, 1 := by simp
      _ ≤ ∑ j ∈ (univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V, (U.filter (fun i => adj i j)).card := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨i, hiU, hij⟩ := (mem_filter.mp (mem_sdiff.mp hj).1).2
          exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hiU, hij⟩⟩
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)

private lemma brace_cut_ge3 {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hk : 4 ≤ k)
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hbrace : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    (U V : Finset (Fin k)) (hpos : 0 < U.card + V.card) (hlt : U.card + V.card < 2 * k) :
    3 ≤ (∑ a ∈ U, (Vᶜ.filter (adj a)).card) +
        (∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card) := by
  by_contra hcut
  obtain ⟨hbal1, hbal2⟩ := cut_balance hrow hcol U V
  have hUV : U.card = V.card := by omega
  have hc1 : ∑ a ∈ U, (Vᶜ.filter (adj a)).card ≤ 1 := by omega
  have hc2 : ∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card ≤ 1 := by omega
  have hUpos : 1 ≤ U.card := by omega
  have hUle : U.card ≤ k - 1 := by omega
  by_cases hU2 : U.card + 2 ≤ k
  · have hN := hbrace U hUpos hU2
    have hdiff := card_sdiff_nbr_le_cut adj U V
    have hcard_le : (univ.filter (fun j => ∃ i ∈ U, adj i j)).card ≤
        ((univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V).card + V.card := by
      have hsub : univ.filter (fun j => ∃ i ∈ U, adj i j) ⊆
          ((univ.filter (fun j => ∃ i ∈ U, adj i j)) \ V) ∪ V := by
        intro j hj
        by_cases hjV : j ∈ V
        · exact mem_union_right _ hjV
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hj, hjV⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · have hUk : U.card = k - 1 := by omega
    have hUc_card : Uᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨a₀, ha₀eq⟩ := Finset.card_eq_one.mp hUc_card
    have hVc_card : Vᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hc2_eq : ∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card = (V.filter (adj a₀)).card := by
      rw [← sum_filter_comm adj Uᶜ V, ha₀eq, Finset.sum_singleton]
    have hsplit : (V.filter (adj a₀)).card + (Vᶜ.filter (adj a₀)).card = 3 := by
      have hunion : V.filter (adj a₀) ∪ Vᶜ.filter (adj a₀) = univ.filter (adj a₀) := by
        ext b
        simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
        tauto
      have hdisj : Disjoint (V.filter (adj a₀)) (Vᶜ.filter (adj a₀)) :=
        Finset.disjoint_left.mpr fun b h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hrow a₀]
    have hVc_le : (Vᶜ.filter (adj a₀)).card ≤ Vᶜ.card := Finset.card_filter_le _ _
    omega

/- ### 2. Brace 2-extendability, girth ≥ 6, and two vertex-disjoint 6-cycles on `Fin 7` -/

private lemma exists_perm_through_two_edges {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hbrace : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    {a₁ a₂ b₁ b₂ : Fin k} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h1 : adj a₁ b₁) (h2 : adj a₂ b₂) :
    ∃ σ : Equiv.Perm (Fin k), σ a₁ = b₁ ∧ σ a₂ = b₂ ∧ ∀ i, adj i (σ i) := by
  let r : {i : Fin k // i ≠ a₁ ∧ i ≠ a₂} → {j : Fin k // j ≠ b₁ ∧ j ≠ b₂} → Prop :=
    fun i j => adj i.1 j.1
  have hhall : ∀ U : Finset {i : Fin k // i ≠ a₁ ∧ i ≠ a₂},
      U.card ≤ (univ.filter (fun j : {j : Fin k // j ≠ b₁ ∧ j ≠ b₂} => ∃ i ∈ U, r i j)).card := by
    intro U
    by_cases hU0 : U.card = 0
    · omega
    let S : Finset (Fin k) := U.image Subtype.val
    let Nsub : Finset {j : Fin k // j ≠ b₁ ∧ j ≠ b₂} := univ.filter (fun j => ∃ i ∈ U, r i j)
    let N : Finset (Fin k) := Nsub.image Subtype.val
    have hScard : S.card = U.card := Finset.card_image_of_injective U Subtype.val_injective
    have hNcard : N.card = Nsub.card := Finset.card_image_of_injective Nsub Subtype.val_injective
    have ha₁S : a₁ ∉ S := by
      simp only [S, mem_image, not_exists, not_and]
      intro x _ hx
      exact x.2.1 hx
    have ha₂S : a₂ ∉ S := by
      simp only [S, mem_image, not_exists, not_and]
      intro x _ hx
      exact x.2.2 hx
    have hSsub : S ⊆ ((univ : Finset (Fin k)).erase a₁).erase a₂ := by
      intro x hx
      refine mem_erase.mpr ⟨fun h => ha₂S (h ▸ hx), mem_erase.mpr ⟨fun h => ha₁S (h ▸ hx), mem_univ x⟩⟩
    have hS2 : S.card + 2 ≤ k := by
      have hle := Finset.card_le_card hSsub
      have ha₂_in : a₂ ∈ (univ : Finset (Fin k)).erase a₁ := mem_erase.mpr ⟨ha.symm, mem_univ a₂⟩
      rw [Finset.card_erase_of_mem ha₂_in, Finset.card_erase_of_mem (mem_univ a₁),
        Finset.card_univ, Fintype.card_fin] at hle
      have hk2 : 2 ≤ k := by
        have hpair : ({a₁, a₂} : Finset (Fin k)).card = 2 := Finset.card_pair ha
        have hle' := Finset.card_le_univ ({a₁, a₂} : Finset (Fin k))
        rw [hpair, Fintype.card_fin] at hle'
        exact hle'
      omega
    have hNbr := hbrace S (by omega) hS2
    have hNsub_inc : univ.filter (fun j => ∃ i ∈ S, adj i j) ⊆ insert b₁ (insert b₂ N) := by
      intro j hj
      obtain ⟨i, hiS, hij⟩ := (mem_filter.mp hj).2
      by_cases hjb₁ : j = b₁
      · subst hjb₁; exact mem_insert_self j _
      · by_cases hjb₂ : j = b₂
        · subst hjb₂; exact mem_insert_of_mem (mem_insert_self j _)
        · apply mem_insert_of_mem
          apply mem_insert_of_mem
          obtain ⟨x, hxU, rfl⟩ := mem_image.mp hiS
          exact mem_image.mpr ⟨⟨j, hjb₁, hjb₂⟩, mem_filter.mpr ⟨mem_univ _, ⟨x, hxU, hij⟩⟩, rfl⟩
    have hcard_le := Finset.card_le_card hNsub_inc
    have hcard_ins : (insert b₁ (insert b₂ N)).card ≤ N.card + 2 := by
      have h1' := Finset.card_insert_le b₁ (insert b₂ N)
      have h2' := Finset.card_insert_le b₂ N
      omega
    change U.card ≤ Nsub.card
    omega
  obtain ⟨f, hfinj, hfadj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
    (fun U => by convert hhall U)
  let g : Fin k → Fin k := fun i =>
    if h1i : i = a₁ then b₁
    else if h2i : i = a₂ then b₂
    else (f ⟨i, h1i, h2i⟩).1
  have hginj : Function.Injective g := by
    intro x y hxy
    by_cases hx1 : x = a₁ <;> by_cases hx2 : x = a₂ <;>
      by_cases hy1 : y = a₁ <;> by_cases hy2 : y = a₂
    · exact hx1.trans hy1.symm
    · exact hx1.trans hy1.symm
    · exact (ha (hx1.symm.trans hx2)).elim
    · exact (ha (hx1.symm.trans hx2)).elim
    · exact hx1.trans hy1.symm
    · exact hx1.trans hy1.symm
    · simp only [g, hx1, hy2, ha.symm, ↓reduceDIte] at hxy
      exact (hb hxy).elim
    · simp only [g, hx1, hy1, hy2, ↓reduceDIte] at hxy
      exact ((f ⟨y, hy1, hy2⟩).2.1 hxy.symm).elim
    · exact (ha (hy1.symm.trans hy2)).elim
    · simp only [g, hx2, hy1, ha.symm, ↓reduceDIte] at hxy
      exact (hb hxy.symm).elim
    · exact hx2.trans hy2.symm
    · simp only [g, hx2, hy1, hy2, ha.symm, ↓reduceDIte] at hxy
      exact ((f ⟨y, hy1, hy2⟩).2.2 hxy.symm).elim
    · exact (ha (hy1.symm.trans hy2)).elim
    · simp only [g, hx1, hx2, hy1, ↓reduceDIte] at hxy
      exact ((f ⟨x, hx1, hx2⟩).2.1 hxy).elim
    · simp only [g, hx1, hx2, hy2, ha.symm, ↓reduceDIte] at hxy
      exact ((f ⟨x, hx1, hx2⟩).2.2 hxy).elim
    · simp only [g, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hfinj (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj), ?_, ?_, ?_⟩
  · simp [g]
  · simp [g, ha.symm]
  · intro i
    by_cases hi1 : i = a₁
    · subst hi1; simp [g, h1]
    · by_cases hi2 : i = a₂
      · subst hi2; simp [g, hi1, h2]
      · simp only [Equiv.ofBijective_apply, g, hi1, hi2, ↓reduceDIte]
        exact hfadj ⟨i, hi1, hi2⟩

private lemma no_four_cycle_of_det_brace {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hbrace : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    (hdet : ∃ s : ℤ, ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) :
    ∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False := by
  intro a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22
  obtain ⟨σ, hσa₁, hσa₂, hσadj⟩ := exists_perm_through_two_edges hbrace ha hb h11 h22
  let σ' : Equiv.Perm (Fin k) := Equiv.swap b₁ b₂ * σ
  have hσ'adj : ∀ i, adj i (σ' i) := by
    intro i
    by_cases hi1 : i = a₁
    · subst hi1
      change adj i (Equiv.swap b₁ b₂ (σ i))
      rw [hσa₁, Equiv.swap_apply_left]
      exact h12
    · by_cases hi2 : i = a₂
      · subst hi2
        change adj i (Equiv.swap b₁ b₂ (σ i))
        rw [hσa₂, Equiv.swap_apply_right]
        exact h21
      · change adj i (Equiv.swap b₁ b₂ (σ i))
        have hne1 : σ i ≠ b₁ := fun h => hi1 (σ.injective (h.trans hσa₁.symm))
        have hne2 : σ i ≠ b₂ := fun h => hi2 (σ.injective (h.trans hσa₂.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hσadj i
  obtain ⟨s, hs⟩ := hdet
  have hs1 := hs σ hσadj
  have hs2 := hs σ' hσ'adj
  have hsign : Equiv.Perm.sign σ' = (-1 : ℤˣ) * Equiv.Perm.sign σ := by
    change Equiv.Perm.sign (Equiv.swap b₁ b₂ * σ) = (-1 : ℤˣ) * Equiv.Perm.sign σ
    rw [map_mul, Equiv.Perm.sign_swap hb]
  have heq : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := Units.ext (hs2.trans hs1.symm)
  rw [hsign] at heq
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] at heq <;>
    exact absurd heq (by decide)

private lemma two_disjoint_C6_of_fin7 {adj : Fin 7 → Fin 7 → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hno4 : ∀ a₁ a₂ b₁ b₂ : Fin 7, a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False) :
    ∃ (a₁ a₂ a₃ b₁ b₂ b₃ a₁' a₂' a₃' b₁' b₂' b₃' : Fin 7),
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      a₁' ≠ a₂' ∧ a₁' ≠ a₃' ∧ a₂' ≠ a₃' ∧ b₁' ≠ b₂' ∧ b₁' ≠ b₃' ∧ b₂' ≠ b₃' ∧
      ({a₁, a₂, a₃} : Finset (Fin 7)) ∩ {a₁', a₂', a₃'} = ∅ ∧
      ({b₁, b₂, b₃} : Finset (Fin 7)) ∩ {b₁', b₂', b₃'} = ∅ ∧
      adj a₁ b₁ ∧ adj a₁ b₂ ∧ adj a₂ b₂ ∧ adj a₂ b₃ ∧ adj a₃ b₃ ∧ adj a₃ b₁ ∧
      adj a₁' b₁' ∧ adj a₁' b₂' ∧ adj a₂' b₂' ∧ adj a₂' b₃' ∧ adj a₃' b₃' ∧ adj a₃' b₁' := by
  let a₀ : Fin 7 := 0
  obtain ⟨b₀, b₁, b₂, hb₀₁, hb₀₂, hb₁₂, hNa₀⟩ := Finset.card_eq_three.mp (hrow a₀)
  have ha₀b₀ : adj a₀ b₀ := (mem_filter.mp (by rw [hNa₀]; simp : b₀ ∈ univ.filter (fun j => adj a₀ j))).2
  have ha₀b₁ : adj a₀ b₁ := (mem_filter.mp (by rw [hNa₀]; simp : b₁ ∈ univ.filter (fun j => adj a₀ j))).2
  have ha₀b₂ : adj a₀ b₂ := (mem_filter.mp (by rw [hNa₀]; simp : b₂ ∈ univ.filter (fun j => adj a₀ j))).2
  have hNb₀_card : ((univ.filter (fun a => adj a b₀)).erase a₀).card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₀) := mem_filter.mpr ⟨mem_univ _, ha₀b₀⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₀]
  obtain ⟨a₁, a₂, ha₁₂, hNb₀⟩ := Finset.card_eq_two.mp hNb₀_card
  have ha₁_mem : a₁ ∈ (univ.filter (fun a => adj a b₀)).erase a₀ := by rw [hNb₀]; simp
  have ha₂_mem : a₂ ∈ (univ.filter (fun a => adj a b₀)).erase a₀ := by rw [hNb₀]; simp
  have ha₁₀ : a₁ ≠ a₀ := ne_of_mem_erase ha₁_mem
  have ha₂₀ : a₂ ≠ a₀ := ne_of_mem_erase ha₂_mem
  have ha₁b₀ : adj a₁ b₀ := (mem_filter.mp (mem_of_mem_erase ha₁_mem)).2
  have ha₂b₀ : adj a₂ b₀ := (mem_filter.mp (mem_of_mem_erase ha₂_mem)).2
  let B₁ := (univ.filter (fun b => adj a₁ b)).erase b₀
  let B₂ := (univ.filter (fun b => adj a₂ b)).erase b₀
  let A₁ := (univ.filter (fun a => adj a b₁)).erase a₀
  let A₂ := (univ.filter (fun a => adj a b₂)).erase a₀
  have hB₁_card : B₁.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ha₁b₀⟩), hrow a₁]
  have hB₂_card : B₂.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ha₂b₀⟩), hrow a₂]
  have hA₁_card : A₁.card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₁) := mem_filter.mpr ⟨mem_univ _, ha₀b₁⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₁]
  have hA₂_card : A₂.card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₂) := mem_filter.mpr ⟨mem_univ _, ha₀b₂⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₂]
  obtain ⟨y₁, y₂, hy₁₂, hB₁eq⟩ := Finset.card_eq_two.mp hB₁_card
  obtain ⟨y₃, y₄, hy₃₄, hB₂eq⟩ := Finset.card_eq_two.mp hB₂_card
  obtain ⟨x₁, x₂, hx₁₂, hA₁eq⟩ := Finset.card_eq_two.mp hA₁_card
  obtain ⟨x₃, x₄, hx₃₄, hA₂eq⟩ := Finset.card_eq_two.mp hA₂_card
  have hB_disj0 : Disjoint ({b₀, b₁, b₂} : Finset (Fin 7)) B₁ := by
    rw [Finset.disjoint_left]
    intro b hb0 hb1
    simp only [mem_insert, mem_singleton] at hb0
    have hbb₀ : b ≠ b₀ := ne_of_mem_erase hb1
    have ha₁b : adj a₁ b := (mem_filter.mp (mem_of_mem_erase hb1)).2
    rcases hb0 with rfl | rfl | rfl
    · exact hbb₀ rfl
    · exact hno4 a₀ a₁ b₀ b ha₁₀.symm hb₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b
    · exact hno4 a₀ a₁ b₀ b ha₁₀.symm hb₀₂ ha₀b₀ ha₀b₂ ha₁b₀ ha₁b
  have hB_disj02 : Disjoint ({b₀, b₁, b₂} : Finset (Fin 7)) B₂ := by
    rw [Finset.disjoint_left]
    intro b hb0 hb2
    simp only [mem_insert, mem_singleton] at hb0
    have hbb₀ : b ≠ b₀ := ne_of_mem_erase hb2
    have ha₂b : adj a₂ b := (mem_filter.mp (mem_of_mem_erase hb2)).2
    rcases hb0 with rfl | rfl | rfl
    · exact hbb₀ rfl
    · exact hno4 a₀ a₂ b₀ b ha₂₀.symm hb₀₁ ha₀b₀ ha₀b₁ ha₂b₀ ha₂b
    · exact hno4 a₀ a₂ b₀ b ha₂₀.symm hb₀₂ ha₀b₀ ha₀b₂ ha₂b₀ ha₂b
  have hB_disj12 : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    exact hno4 a₁ a₂ b₀ b ha₁₂ (ne_of_mem_erase hb1).symm ha₁b₀
      (mem_filter.mp (mem_of_mem_erase hb1)).2 ha₂b₀ (mem_filter.mp (mem_of_mem_erase hb2)).2
  have hB_univ : ({b₀, b₁, b₂} : Finset (Fin 7)) ∪ B₁ ∪ B₂ = univ := by
    apply Finset.eq_univ_of_card
    have h012 : ({b₀, b₁, b₂} : Finset (Fin 7)).card = 3 := by
      rw [← hNa₀]; exact hrow a₀
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hB_disj02, hB_disj12⟩),
      Finset.card_union_of_disjoint hB_disj0, h012, hB₁_card, hB₂_card, Fintype.card_fin]
  have hA_disj01 : Disjoint ({a₀, a₁, a₂} : Finset (Fin 7)) A₁ := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    simp only [mem_insert, mem_singleton] at ha0
    have haa₀ : a ≠ a₀ := ne_of_mem_erase ha1
    have hab₁ : adj a b₁ := (mem_filter.mp (mem_of_mem_erase ha1)).2
    rcases ha0 with rfl | rfl | rfl
    · exact haa₀ rfl
    · exact hno4 a₀ a b₀ b₁ ha₁₀.symm hb₀₁ ha₀b₀ ha₀b₁ ha₁b₀ hab₁
    · exact hno4 a₀ a b₀ b₁ ha₂₀.symm hb₀₁ ha₀b₀ ha₀b₁ ha₂b₀ hab₁
  have hA_disj02 : Disjoint ({a₀, a₁, a₂} : Finset (Fin 7)) A₂ := by
    rw [Finset.disjoint_left]
    intro a ha0 ha2
    simp only [mem_insert, mem_singleton] at ha0
    have haa₀ : a ≠ a₀ := ne_of_mem_erase ha2
    have hab₂ : adj a b₂ := (mem_filter.mp (mem_of_mem_erase ha2)).2
    rcases ha0 with rfl | rfl | rfl
    · exact haa₀ rfl
    · exact hno4 a₀ a b₀ b₂ ha₁₀.symm hb₀₂ ha₀b₀ ha₀b₂ ha₁b₀ hab₂
    · exact hno4 a₀ a b₀ b₂ ha₂₀.symm hb₀₂ ha₀b₀ ha₀b₂ ha₂b₀ hab₂
  have hA_disj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact hno4 a₀ a b₁ b₂ (ne_of_mem_erase ha1).symm hb₁₂ ha₀b₁ ha₀b₂
      (mem_filter.mp (mem_of_mem_erase ha1)).2 (mem_filter.mp (mem_of_mem_erase ha2)).2
  -- Helper: any x ∈ A₂ hits both B₁ and B₂, and x₃, x₄ hit distinct elements of B₁
  have hhit_A2 : ∀ x ∈ A₂, ∃ y ∈ B₁, adj x y := by
    intro x hx
    have hx0 : x ≠ a₀ := ne_of_mem_erase hx
    have hxb₂ : adj x b₂ := (mem_filter.mp (mem_of_mem_erase hx)).2
    have hx_not_b₀ : ¬ adj x b₀ := by
      intro hxb₀
      have hmem : x ∈ (univ.filter (fun a => adj a b₀)).erase a₀ :=
        mem_erase.mpr ⟨hx0, mem_filter.mpr ⟨mem_univ _, hxb₀⟩⟩
      rw [hNb₀] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Finset.disjoint_left.mp hA_disj02 (by simp) hx
      · exact Finset.disjoint_left.mp hA_disj02 (by simp) hx
    have hx_not_b₁ : ¬ adj x b₁ := fun hxb₁ =>
      hno4 a₀ x b₁ b₂ hx0.symm hb₁₂ ha₀b₁ ha₀b₂ hxb₁ hxb₂
    let Nx := (univ.filter (fun b => adj x b)).erase b₂
    have hNx_card : Nx.card = 2 := by
      rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hxb₂⟩), hrow x]
    have hNx_sub : Nx ⊆ B₁ ∪ B₂ := by
      intro b hb
      have hbb₂ : b ≠ b₂ := ne_of_mem_erase hb
      have hxb : adj x b := (mem_filter.mp (mem_of_mem_erase hb)).2
      have hbb₀ : b ≠ b₀ := fun h => hx_not_b₀ (h ▸ hxb)
      have hbb₁ : b ≠ b₁ := fun h => hx_not_b₁ (h ▸ hxb)
      have hmem : b ∈ ({b₀, b₁, b₂} : Finset (Fin 7)) ∪ B₁ ∪ B₂ := hB_univ ▸ mem_univ b
      simp only [mem_union, mem_insert, mem_singleton] at hmem ⊢
      tauto
    have hle1 : (Nx ∩ B₂).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      by_contra huv
      have hxa₂ : x ≠ a₂ := fun h => Finset.disjoint_left.mp hA_disj02 (by simp) (h ▸ hx)
      exact hno4 x a₂ u v hxa₂ huv
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hu).1)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).1)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hu).2)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).2)).2
    have hsum : Nx.card = (Nx ∩ B₁).card + (Nx ∩ B₂).card := by
      have hunion : Nx = (Nx ∩ B₁) ∪ (Nx ∩ B₂) := by
        ext b; simp only [mem_union, mem_inter]
        constructor
        · intro hb; have := hNx_sub hb; simp only [mem_union] at this; tauto
        · tauto
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint
        (hB_disj12.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hpos : 0 < (Nx ∩ B₁).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (mem_inter.mp hy).2, (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hy).1)).2⟩
  -- Symmetrically, any x ∈ A₁ hits B₂
  have hhit_A1 : ∀ x ∈ A₁, ∃ y ∈ B₂, adj x y := by
    intro x hx
    have hx0 : x ≠ a₀ := ne_of_mem_erase hx
    have hxb₁ : adj x b₁ := (mem_filter.mp (mem_of_mem_erase hx)).2
    have hx_not_b₀ : ¬ adj x b₀ := by
      intro hxb₀
      have hmem : x ∈ (univ.filter (fun a => adj a b₀)).erase a₀ :=
        mem_erase.mpr ⟨hx0, mem_filter.mpr ⟨mem_univ _, hxb₀⟩⟩
      rw [hNb₀] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Finset.disjoint_left.mp hA_disj01 (by simp) hx
      · exact Finset.disjoint_left.mp hA_disj01 (by simp) hx
    have hx_not_b₂ : ¬ adj x b₂ := fun hxb₂ =>
      hno4 a₀ x b₁ b₂ hx0.symm hb₁₂ ha₀b₁ ha₀b₂ hxb₁ hxb₂
    let Nx := (univ.filter (fun b => adj x b)).erase b₁
    have hNx_card : Nx.card = 2 := by
      rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hxb₁⟩), hrow x]
    have hNx_sub : Nx ⊆ B₁ ∪ B₂ := by
      intro b hb
      have hbb₁ : b ≠ b₁ := ne_of_mem_erase hb
      have hxb : adj x b := (mem_filter.mp (mem_of_mem_erase hb)).2
      have hbb₀ : b ≠ b₀ := fun h => hx_not_b₀ (h ▸ hxb)
      have hbb₂ : b ≠ b₂ := fun h => hx_not_b₂ (h ▸ hxb)
      have hmem : b ∈ ({b₀, b₁, b₂} : Finset (Fin 7)) ∪ B₁ ∪ B₂ := hB_univ ▸ mem_univ b
      simp only [mem_union, mem_insert, mem_singleton] at hmem ⊢
      tauto
    have hle1 : (Nx ∩ B₁).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      by_contra huv
      have hxa₁ : x ≠ a₁ := fun h => Finset.disjoint_left.mp hA_disj01 (by simp) (h ▸ hx)
      exact hno4 x a₁ u v hxa₁ huv
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hu).1)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).1)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hu).2)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hv).2)).2
    have hsum : Nx.card = (Nx ∩ B₁).card + (Nx ∩ B₂).card := by
      have hunion : Nx = (Nx ∩ B₁) ∪ (Nx ∩ B₂) := by
        ext b; simp only [mem_union, mem_inter]
        constructor
        · intro hb; have := hNx_sub hb; simp only [mem_union] at this; tauto
        · tauto
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint
        (hB_disj12.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hpos : 0 < (Nx ∩ B₂).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (mem_inter.mp hy).2, (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hy).1)).2⟩
  have hx₃A₂ : x₃ ∈ A₂ := by rw [hA₂eq]; simp
  have hx₄A₂ : x₄ ∈ A₂ := by rw [hA₂eq]; simp
  have hx₁A₁ : x₁ ∈ A₁ := by rw [hA₁eq]; simp
  have hx₂A₁ : x₂ ∈ A₁ := by rw [hA₁eq]; simp
  obtain ⟨u₁, hu₁B₁, hx₃u₁⟩ := hhit_A2 x₃ hx₃A₂
  obtain ⟨u₂, hu₂B₁, hx₄u₂⟩ := hhit_A2 x₄ hx₄A₂
  obtain ⟨v₁, hv₁B₂, hx₁v₁⟩ := hhit_A1 x₁ hx₁A₁
  obtain ⟨v₂, hv₂B₂, hx₂v₂⟩ := hhit_A1 x₂ hx₂A₁
  have hx₃b₂ : adj x₃ b₂ := (mem_filter.mp (mem_of_mem_erase hx₃A₂)).2
  have hx₄b₂ : adj x₄ b₂ := (mem_filter.mp (mem_of_mem_erase hx₄A₂)).2
  have hx₁b₁ : adj x₁ b₁ := (mem_filter.mp (mem_of_mem_erase hx₁A₁)).2
  have hx₂b₁ : adj x₂ b₁ := (mem_filter.mp (mem_of_mem_erase hx₂A₁)).2
  have hu₁b₂ : u₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hB_disj0 (by simp) (h ▸ hu₁B₁)
  have hu₂b₂ : u₂ ≠ b₂ := fun h => Finset.disjoint_left.mp hB_disj0 (by simp) (h ▸ hu₂B₁)
  have hv₁b₁ : v₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hB_disj02 (by simp) (h ▸ hv₁B₂)
  have hv₂b₁ : v₂ ≠ b₁ := fun h => Finset.disjoint_left.mp hB_disj02 (by simp) (h ▸ hv₂B₂)
  have hu₁₂ : u₁ ≠ u₂ := fun h =>
    hno4 x₃ x₄ b₂ u₁ hx₃₄ hu₁b₂.symm hx₃b₂ hx₃u₁ hx₄b₂ (h ▸ hx₄u₂)
  have hv₁₂ : v₁ ≠ v₂ := fun h =>
    hno4 x₁ x₂ b₁ v₁ hx₁₂ hv₁b₁.symm hx₁b₁ hx₁v₁ hx₂b₁ (h ▸ hx₂v₂)
  have ha₁u₁ : adj a₁ u₁ := (mem_filter.mp (mem_of_mem_erase hu₁B₁)).2
  have ha₁u₂ : adj a₁ u₂ := (mem_filter.mp (mem_of_mem_erase hu₂B₁)).2
  have ha₂v₁ : adj a₂ v₁ := (mem_filter.mp (mem_of_mem_erase hv₁B₂)).2
  have ha₂v₂ : adj a₂ v₂ := (mem_filter.mp (mem_of_mem_erase hv₂B₂)).2
  -- Cycle 1: (a₁, x₃, x₄; u₂, u₁, b₂) -> edges: a₁-u₂, a₁-u₁, x₃-u₁, x₃-b₂, x₄-b₂, x₄-u₂
  -- Cycle 2: (a₂, x₁, x₂; v₂, v₁, b₁) -> edges: a₂-v₂, a₂-v₁, x₁-v₁, x₁-b₁, x₂-b₁, x₂-v₂
  refine ⟨a₁, x₃, x₄, u₂, u₁, b₂, a₂, x₁, x₂, v₂, v₁, b₁,
    fun h => Finset.disjoint_left.mp hA_disj02 (by simp) (h ▸ hx₃A₂),
    fun h => Finset.disjoint_left.mp hA_disj02 (by simp) (h ▸ hx₄A₂),
    hx₃₄, hu₁₂.symm, hu₂b₂, hu₁b₂,
    fun h => Finset.disjoint_left.mp hA_disj01 (by simp) (h ▸ hx₁A₁),
    fun h => Finset.disjoint_left.mp hA_disj01 (by simp) (h ▸ hx₂A₁),
    hx₁₂, hv₁₂.symm, hv₂b₁, hv₁b₁, ?_, ?_,
    ha₁u₂, ha₁u₁, hx₃u₁, hx₃b₂, hx₄b₂, hx₄u₂,
    ha₂v₂, ha₂v₁, hx₁v₁, hx₁b₁, hx₂b₁, hx₂v₂⟩
  · ext a
    simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    intro h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact ha₁₂ h
    · exact Finset.disjoint_left.mp hA_disj01 (by simp) (h ▸ hx₁A₁)
    · exact Finset.disjoint_left.mp hA_disj01 (by simp) (h ▸ hx₂A₁)
    · exact Finset.disjoint_left.mp hA_disj02 (by simp) (h ▸ hx₃A₂)
    · exact Finset.disjoint_left.mp hA_disj12 (h ▸ hx₁A₁) hx₃A₂
    · exact Finset.disjoint_left.mp hA_disj12 (h ▸ hx₂A₁) hx₃A₂
    · exact Finset.disjoint_left.mp hA_disj02 (by simp) (h ▸ hx₄A₂)
    · exact Finset.disjoint_left.mp hA_disj12 (h ▸ hx₁A₁) hx₄A₂
    · exact Finset.disjoint_left.mp hA_disj12 (h ▸ hx₂A₁) hx₄A₂
  · ext b
    simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    intro h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact Finset.disjoint_left.mp hB_disj12 hu₂B₁ (h ▸ hv₂B₂)
    · exact Finset.disjoint_left.mp hB_disj12 hu₂B₁ (h ▸ hv₁B₂)
    · exact Finset.disjoint_left.mp hB_disj0 (by simp) (h ▸ hu₂B₁)
    · exact Finset.disjoint_left.mp hB_disj12 hu₁B₁ (h ▸ hv₂B₂)
    · exact Finset.disjoint_left.mp hB_disj12 hu₁B₁ (h ▸ hv₁B₂)
    · exact Finset.disjoint_left.mp hB_disj0 (by simp) (h ▸ hu₁B₁)
    · exact Finset.disjoint_left.mp hB_disj02 (by simp) (h ▸ hv₂B₂)
    · exact Finset.disjoint_left.mp hB_disj02 (by simp) (h ▸ hv₁B₂)
    · exact hb₁₂.symm h

/- ### 3. Strong induction from `H1` and `H2`: two vertex-disjoint 6-cycles -/

private lemma exists_two_disjoint_C6_of_3conn_det (h1 : H1) (h2 : H2) :
    ∀ (N : ℕ) (m : ℕ) (adj : Fin m → Fin m → Prop),
      m ≤ N → 3 ≤ m →
      (∀ i, (univ.filter (adj i)).card = 3) →
      (∀ j, (univ.filter (fun i => adj i j)).card = 3) →
      (∀ U V : Finset (Fin m), 0 < U.card + V.card → U.card + V.card < 2 * m →
        3 ≤ (∑ a ∈ U, (Vᶜ.filter (adj a)).card) +
            (∑ b ∈ V, (Uᶜ.filter (fun a => adj a b)).card)) →
      (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) →
      ∃ (a₁ a₂ a₃ b₁ b₂ b₃ a₁' a₂' a₃' b₁' b₂' b₃' : Fin m),
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
        a₁' ≠ a₂' ∧ a₁' ≠ a₃' ∧ a₂' ≠ a₃' ∧ b₁' ≠ b₂' ∧ b₁' ≠ b₃' ∧ b₂' ≠ b₃' ∧
        ({a₁, a₂, a₃} : Finset (Fin m)) ∩ {a₁', a₂', a₃'} = ∅ ∧
        ({b₁, b₂, b₃} : Finset (Fin m)) ∩ {b₁', b₂', b₃'} = ∅ ∧
        adj a₁ b₁ ∧ adj a₁ b₂ ∧ adj a₂ b₂ ∧ adj a₂ b₃ ∧ adj a₃ b₃ ∧ adj a₃ b₁ ∧
        adj a₁' b₁' ∧ adj a₁' b₂' ∧ adj a₂' b₂' ∧ adj a₂' b₃' ∧ adj a₃' b₃' ∧ adj a₃' b₁' := by
  intro N
  induction N with
  | zero =>
    intro m _ hle hm3; omega
  | succ N ih =>
    intro m adj hle hm3 hrow hcol hconn3 hdet
    by_cases hbrace : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card + 2 ≤ m →
        S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card
    · have hm7 : m = 7 := h1 m adj hm3 hrow hcol hbrace hdet
      subst hm7
      have hno4 := no_four_cycle_of_det_brace hbrace hdet
      exact two_disjoint_C6_of_fin7 hrow hcol hno4
    · push Not at hbrace
      obtain ⟨m₁, m₂, adj₁, adj₂, z₁, z₂, f₁A, f₁B, f₂A, f₂B,
        hm₁3, hm₁lt, hm₂3, hm₂lt, hrow₁, hcol₁, hconn₁, hdet₁,
        hrow₂, hcol₂, hconn₂, hdet₂,
        hf₁A, hf₁B, hf₂A, hf₂B, hdisjA, hdisjB, hmap₁, hmap₂⟩ :=
        h2 m adj hm3 hrow hcol hconn3 hdet hbrace
      obtain ⟨u₁, u₂, u₃, v₁, v₂, v₃, u₁', u₂', u₃', v₁', v₂', v₃',
        hu12, hu13, hu23, hv12, hv13, hv23,
        hu12', hu13', hu23', hv12', hv13', hv23',
        hdisjU, _,
        he11, he12, he22, he23, he33, he31,
        he11', he12', he22', he23', he33', he31'⟩ :=
        ih m₁ adj₁ (by omega) hm₁3 hrow₁ hcol₁ hconn₁ hdet₁
      obtain ⟨p₁, p₂, p₃, q₁, q₂, q₃, p₁', p₂', p₃', q₁', q₂', q₃',
        hp12, hp13, hp23, hq12, hq13, hq23,
        hp12', hp13', hp23', hq12', hq13', hq23',
        hdisjP, _,
        hf11, hf12, hf22, hf23, hf33, hf31,
        hf11', hf12', hf22', hf23', hf33', hf31'⟩ :=
        ih m₂ adj₂ (by omega) hm₂3 hrow₂ hcol₂ hconn₂ hdet₂
      -- Pick a 6-cycle in G₁ avoiding z₁
      have hC1 : ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : Fin m₁),
          x₁ ≠ z₁ ∧ x₂ ≠ z₁ ∧ x₃ ≠ z₁ ∧
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
          adj₁ x₁ y₁ ∧ adj₁ x₁ y₂ ∧ adj₁ x₂ y₂ ∧ adj₁ x₂ y₃ ∧ adj₁ x₃ y₃ ∧ adj₁ x₃ y₁ := by
        by_cases hz : z₁ ∈ ({u₁, u₂, u₃} : Finset (Fin m₁))
        · have hz' : z₁ ∉ ({u₁', u₂', u₃'} : Finset (Fin m₁)) := by
            intro hmem
            have h := Finset.mem_inter.mpr ⟨hz, hmem⟩
            rw [hdisjU] at h
            exact Finset.notMem_empty z₁ h
          simp only [mem_insert, mem_singleton, not_or] at hz'
          exact ⟨u₁', u₂', u₃', v₁', v₂', v₃',
            Ne.symm hz'.1, Ne.symm hz'.2.1, Ne.symm hz'.2.2,
            hu12', hu13', hu23', hv12', hv13', hv23',
            he11', he12', he22', he23', he33', he31'⟩
        · simp only [mem_insert, mem_singleton, not_or] at hz
          exact ⟨u₁, u₂, u₃, v₁, v₂, v₃,
            Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2,
            hu12, hu13, hu23, hv12, hv13, hv23,
            he11, he12, he22, he23, he33, he31⟩
      -- Pick a 6-cycle in G₂ avoiding z₂
      have hC2 : ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : Fin m₂),
          x₁ ≠ z₂ ∧ x₂ ≠ z₂ ∧ x₃ ≠ z₂ ∧
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
          adj₂ x₁ y₁ ∧ adj₂ x₁ y₂ ∧ adj₂ x₂ y₂ ∧ adj₂ x₂ y₃ ∧ adj₂ x₃ y₃ ∧ adj₂ x₃ y₁ := by
        by_cases hz : z₂ ∈ ({p₁, p₂, p₃} : Finset (Fin m₂))
        · have hz' : z₂ ∉ ({p₁', p₂', p₃'} : Finset (Fin m₂)) := by
            intro hmem
            have h := Finset.mem_inter.mpr ⟨hz, hmem⟩
            rw [hdisjP] at h
            exact Finset.notMem_empty z₂ h
          simp only [mem_insert, mem_singleton, not_or] at hz'
          exact ⟨p₁', p₂', p₃', q₁', q₂', q₃',
            Ne.symm hz'.1, Ne.symm hz'.2.1, Ne.symm hz'.2.2,
            hp12', hp13', hp23', hq12', hq13', hq23',
            hf11', hf12', hf22', hf23', hf33', hf31'⟩
        · simp only [mem_insert, mem_singleton, not_or] at hz
          exact ⟨p₁, p₂, p₃, q₁, q₂, q₃,
            Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2,
            hp12, hp13, hp23, hq12, hq13, hq23,
            hf11, hf12, hf22, hf23, hf33, hf31⟩
      obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, hx₁z, hx₂z, hx₃z, hx12, hx13, hx23, hy12, hy13, hy23,
        hg11, hg12, hg22, hg23, hg33, hg31⟩ := hC1
      obtain ⟨r₁, r₂, r₃, t₁, t₂, t₃, hr₁z, hr₂z, hr₃z, hr12, hr13, hr23, ht12, ht13, ht23,
        hh11, hh12, hh22, hh23, hh33, hh31⟩ := hC2
      -- Map C1 via (f₁A, f₁B) and transposed C2 via (f₂A, f₂B):
      -- C2' has A-verts (f₂A t₁, f₂A t₃, f₂A t₂) and B-verts (f₂B r₁, f₂B r₃, f₂B r₂)
      refine ⟨f₁A x₁, f₁A x₂, f₁A x₃, f₁B y₁, f₁B y₂, f₁B y₃,
        f₂A t₁, f₂A t₃, f₂A t₂, f₂B r₁, f₂B r₃, f₂B r₂,
        fun h => hx12 (hf₁A x₁ x₂ hx₁z hx₂z h),
        fun h => hx13 (hf₁A x₁ x₃ hx₁z hx₃z h),
        fun h => hx23 (hf₁A x₂ x₃ hx₂z hx₃z h),
        fun h => hy12 (hf₁B h), fun h => hy13 (hf₁B h), fun h => hy23 (hf₁B h),
        fun h => ht13 (hf₂A h), fun h => ht12 (hf₂A h), fun h => ht23.symm (hf₂A h),
        fun h => hr13 (hf₂B r₁ r₃ hr₁z hr₃z h),
        fun h => hr12 (hf₂B r₁ r₂ hr₁z hr₂z h),
        fun h => hr23.symm (hf₂B r₃ r₂ hr₃z hr₂z h),
        ?_, ?_,
        hmap₁ x₁ y₁ hx₁z hg11, hmap₁ x₁ y₂ hx₁z hg12, hmap₁ x₂ y₂ hx₂z hg22,
        hmap₁ x₂ y₃ hx₂z hg23, hmap₁ x₃ y₃ hx₃z hg33, hmap₁ x₃ y₁ hx₃z hg31,
        hmap₂ t₁ r₁ hr₁z hh11, hmap₂ t₁ r₃ hr₃z hh31, hmap₂ t₃ r₃ hr₃z hh33,
        hmap₂ t₃ r₂ hr₂z hh23, hmap₂ t₂ r₂ hr₂z hh22, hmap₂ t₂ r₁ hr₁z hh12⟩
      · ext a
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        intro ha1 ha2
        rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h
        · exact hdisjA x₁ t₁ hx₁z h
        · exact hdisjA x₁ t₃ hx₁z h
        · exact hdisjA x₁ t₂ hx₁z h
        · exact hdisjA x₂ t₁ hx₂z h
        · exact hdisjA x₂ t₃ hx₂z h
        · exact hdisjA x₂ t₂ hx₂z h
        · exact hdisjA x₃ t₁ hx₃z h
        · exact hdisjA x₃ t₃ hx₃z h
        · exact hdisjA x₃ t₂ hx₃z h
      · ext b
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        intro hb1 hb2
        rcases hb1 with rfl | rfl | rfl <;> rcases hb2 with h | h | h
        · exact hdisjB y₁ r₁ hr₁z h
        · exact hdisjB y₁ r₃ hr₃z h
        · exact hdisjB y₁ r₂ hr₂z h
        · exact hdisjB y₂ r₁ hr₁z h
        · exact hdisjB y₂ r₃ hr₃z h
        · exact hdisjB y₂ r₂ hr₂z h
        · exact hdisjB y₃ r₁ hr₁z h
        · exact hdisjB y₃ r₃ hr₃z h
        · exact hdisjB y₃ r₂ hr₂z h

/- ### 4. Double vertex-sum `G* := K ⊕_z K^T` for `z = ⟨k - 1, _⟩` -/

set_option maxHeartbeats 800000 in
private lemma double_sum_contradiction (h1 : H1) (h2 : H2)
    {k : ℕ} (hk8 : 8 ≤ k) (adj : Fin k → Fin k → Prop)
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hbrace : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    (hno6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k,
      a₁ ≠ ⟨k - 1, by omega⟩ → a₂ ≠ ⟨k - 1, by omega⟩ → a₃ ≠ ⟨k - 1, by omega⟩ →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False)
    (hsign_z : ∀ σ₁ σ₂ : Equiv.Perm (Fin k),
      (∀ i, adj i (σ₁ i)) → (∀ i, adj i (σ₂ i)) →
      σ₁ ⟨k - 1, by omega⟩ = σ₂ ⟨k - 1, by omega⟩ →
      Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂) :
    False := by
  let z : Fin k := ⟨k - 1, by omega⟩
  let m : ℕ := 2 * k - 1
  have hm3 : 3 ≤ m := by omega
  let adjS : Fin m → Fin m → Prop := fun x y =>
    if hx : x.1 < k - 1 then
      if hy : y.1 < k - 1 then False
      else adj ⟨x.1, by omega⟩ ⟨y.1 - (k - 1), by omega⟩
    else
      if hy : y.1 < k - 1 then adj ⟨y.1, by omega⟩ ⟨x.1 - (k - 1), by omega⟩
      else x = y ∧ adj z ⟨x.1 - (k - 1), by omega⟩
  have hadjS_symm : ∀ x y : Fin m, adjS x y ↔ adjS y x := by
    intro x y
    by_cases hx : x.1 < k - 1 <;> by_cases hy : y.1 < k - 1
    · simp only [adjS, hx, hy, ↓reduceDIte]
    · simp only [adjS, hx, hy, ↓reduceDIte]
    · simp only [adjS, hx, hy, ↓reduceDIte]
    · simp only [adjS, hx, hy, ↓reduceDIte]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  -- 4a. 3-regularity on both sides
  have hrowS : ∀ x : Fin m, (univ.filter (adjS x)).card = 3 := by
    intro x
    by_cases hx : x.1 < k - 1
    · have hcard : (univ.filter (adjS x)).card =
          (univ.filter (fun b : Fin k => adj ⟨x.1, by omega⟩ b)).card := by
        refine Finset.card_bij (fun y _ => (⟨y.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
        · intro y hy
          have hxy : adjS x y := (mem_filter.mp hy).2
          have hyge : ¬ y.1 < k - 1 := by
            intro hylt
            simp only [adjS, hx, hylt, ↓reduceDIte] at hxy
          simp only [adjS, hx, hyge, ↓reduceDIte] at hxy
          exact mem_filter.mpr ⟨mem_univ _, hxy⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy₁ge : ¬ y₁.1 < k - 1 := by
            intro hlt; exact (by have _h := (mem_filter.mp hy₁).2; simp only [adjS, hx, hlt, ↓reduceDIte] at _h)
          have hy₂ge : ¬ y₂.1 < k - 1 := by
            intro hlt; exact (by have _h := (mem_filter.mp hy₂).2; simp only [adjS, hx, hlt, ↓reduceDIte] at _h)
          have hv := congrArg (fun a : Fin k => a.1) heq
          dsimp at hv
          exact Fin.ext (by omega)
        · intro b hb
          refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          have hge : ¬ b.1 + (k - 1) < k - 1 := by omega
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp only [adjS, hx, hge, ↓reduceDIte]
          have hsub : (⟨b.1 + (k - 1) - (k - 1), by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
          rw [hsub]
          exact (mem_filter.mp hb).2
      rw [hcard, hrow ⟨x.1, by omega⟩]
    · let b : Fin k := ⟨x.1 - (k - 1), by omega⟩
      let leftNbrs : Finset (Fin m) := (univ.filter (adjS x)).filter (fun y => y.1 < k - 1)
      let rightNbrs : Finset (Fin m) := (univ.filter (adjS x)).filter (fun y => ¬ y.1 < k - 1)
      have hsplit : (univ.filter (adjS x)).card = leftNbrs.card + rightNbrs.card := by
        have hunion : leftNbrs ∪ rightNbrs = univ.filter (adjS x) := by
          ext y; simp only [leftNbrs, rightNbrs, mem_union, mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
        have hdisj : Disjoint leftNbrs rightNbrs :=
          Finset.disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hleft_card : leftNbrs.card = ((univ.filter (fun a : Fin k => adj a b)).erase z).card := by
        refine Finset.card_bij (fun y hy => (⟨y.1, by have := (mem_filter.mp hy).2; omega⟩ : Fin k)) ?_ ?_ ?_
        · intro y hy
          have hylt : y.1 < k - 1 := (mem_filter.mp hy).2
          have hxy : adjS x y := (mem_filter.mp (mem_filter.mp hy).1).2
          simp only [adjS, hx, hylt, ↓reduceDIte] at hxy
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩
          intro heq
          have hv := congrArg Fin.val heq
          simp only [z] at hv
          omega
        · intro y₁ _ y₂ _ heq
          exact Fin.ext (congrArg (fun a : Fin k => a.1) heq)
        · intro a ha
          have haz : a ≠ z := ne_of_mem_erase ha
          have hab : adj a b := (mem_filter.mp (mem_of_mem_erase ha)).2
          have halt : a.1 < k - 1 := by
            have : a.1 ≠ k - 1 := fun h => haz (Fin.ext h)
            omega
          refine ⟨⟨a.1, by omega⟩, ?_, Fin.ext rfl⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, halt⟩
          simp only [adjS, hx, halt, ↓reduceDIte]
          exact hab
      by_cases hzb : adj z b
      · have hright_eq : rightNbrs = {x} := by
          ext y
          simp only [rightNbrs, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨hxy, hyge⟩
            simp only [adjS, hx, hyge, ↓reduceDIte] at hxy
            exact hxy.1.symm
          · rintro rfl
            refine ⟨?_, hx⟩
            simp only [adjS, hx, ↓reduceDIte]
            exact ⟨trivial, by convert hzb⟩
        have hzmem : z ∈ univ.filter (fun a => adj a b) := mem_filter.mpr ⟨mem_univ _, hzb⟩
        have hcard_er := Finset.card_erase_of_mem hzmem
        rw [hcol b] at hcard_er
        rw [hsplit, hleft_card, hcard_er, hright_eq, Finset.card_singleton]
      · have hright_eq : rightNbrs = ∅ := by
          ext y
          simp only [rightNbrs, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hxy hyge
          simp only [adjS, hx, hyge, ↓reduceDIte] at hxy
          exact hzb hxy.2
        have hznot : z ∉ univ.filter (fun a => adj a b) := fun h => hzb (mem_filter.mp h).2
        rw [hsplit, hleft_card, Finset.erase_eq_of_notMem hznot, hcol b, hright_eq, Finset.card_empty]
  have hcolS : ∀ y : Fin m, (univ.filter (fun x => adjS x y)).card = 3 := by
    intro y
    have heq : univ.filter (fun x => adjS x y) = univ.filter (adjS y) := by
      ext x; simp [hadjS_symm]
    rw [heq, hrowS y]
  -- 4b. Det-extremality of G* via exact sign cancellation on Fin (2 * k)
  let swapSides : Equiv.Perm (Fin (2 * k)) :=
    { toFun := fun w => if h : w.1 < k then ⟨w.1 + k, by omega⟩ else ⟨w.1 - k, by omega⟩
      invFun := fun w => if h : w.1 < k then ⟨w.1 + k, by omega⟩ else ⟨w.1 - k, by omega⟩
      left_inv := fun w => by
        dsimp only
        by_cases hw : w.1 < k
        · have hw2 : ¬ w.1 + k < k := by omega
          simp only [hw, hw2, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · have hw2 : w.1 - k < k := by omega
          simp only [hw, hw2, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun w => by
        dsimp only
        by_cases hw : w.1 < k
        · have hw2 : ¬ w.1 + k < k := by omega
          simp only [hw, hw2, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · have hw2 : w.1 - k < k := by omega
          simp only [hw, hw2, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }
  let eLeft : Fin k ≃ {w : Fin (2 * k) // w.1 < k} :=
    { toFun := fun a => ⟨⟨a.1, by omega⟩, a.2⟩
      invFun := fun w => ⟨w.1.1, w.2⟩
      left_inv := fun a => Fin.ext rfl
      right_inv := fun w => Subtype.ext (Fin.ext rfl) }
  let eRight : Fin k ≃ {w : Fin (2 * k) // ¬ w.1 < k} :=
    { toFun := fun b => ⟨⟨b.1 + k, by omega⟩, by dsimp; omega⟩
      invFun := fun w => ⟨w.1.1 - k, by omega⟩
      left_inv := fun b => Fin.ext (by dsimp; omega)
      right_inv := fun w => Subtype.ext (Fin.ext (by dsimp; omega)) }
  let zW : Fin (2 * k) := ⟨k - 1, by omega⟩
  let emb : Fin m ≃ {w : Fin (2 * k) // w ≠ zW} :=
    { toFun := fun x =>
        if h : x.1 < k - 1 then ⟨⟨x.1, by omega⟩, fun heq => by
          have := congrArg Fin.val heq; simp only [zW] at this; omega⟩
        else ⟨⟨x.1 + 1, by omega⟩, fun heq => by
          have := congrArg Fin.val heq; simp only [zW] at this; omega⟩
      invFun := fun w =>
        if h : w.1.1 < k - 1 then ⟨w.1.1, by omega⟩
        else ⟨w.1.1 - 1, by omega⟩
      left_inv := fun x => by
        dsimp only
        by_cases hx : x.1 < k - 1
        · simp only [hx, ↓reduceDIte]
        · have hx2 : ¬ x.1 + 1 < k - 1 := by omega
          simp only [hx, hx2, ↓reduceDIte]; exact Fin.ext (by change x.1 + 1 - 1 = x.1; omega)
      right_inv := fun w => by
        dsimp only
        by_cases hw : w.1.1 < k - 1
        · simp only [hw, ↓reduceDIte]
        · have hwne : w.1.1 ≠ k - 1 := fun h => w.2 (Fin.ext h)
          have hw2 : ¬ w.1.1 - 1 < k - 1 := by omega
          simp only [hw, hw2, ↓reduceDIte]
          apply Subtype.ext; apply Fin.ext; dsimp; omega }
  have hdetS : ∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ x, adjS x (σ x)) →
      (Equiv.Perm.sign σ : ℤ) = s := by
    refine ⟨(-(Equiv.Perm.sign swapSides : ℤ)), fun σ hσ => ?_⟩
    let Lset : Finset (Fin m) := univ.filter (fun x => x.1 < k - 1)
    let Rset : Finset (Fin m) := univ.filter (fun x => ¬ x.1 < k - 1)
    have hLcard : Lset.card = k - 1 := by
      have hbij : Lset.card = (univ : Finset (Fin (k - 1))).card := by
        refine Finset.card_bij (fun x hx => (⟨x.1, (mem_filter.mp hx).2⟩ : Fin (k - 1))) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun a : Fin (k - 1) => a.1) h)
        · intro a _; exact ⟨⟨a.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, a.2⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hRcard : Rset.card = k := by
      have hdisj : Disjoint Lset Rset :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : Lset ∪ Rset = univ := by
        ext x; simp only [Lset, Rset, mem_union, mem_filter, mem_univ, true_and, em]
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hLcard] at htot
      omega
    have hL_to_R : Lset.image σ ⊆ Rset := by
      intro y hy
      obtain ⟨x, hxL, rfl⟩ := mem_image.mp hy
      have hxlt : x.1 < k - 1 := (mem_filter.mp hxL).2
      refine mem_filter.mpr ⟨mem_univ _, fun hylt => ?_⟩
      have hxy := hσ x
      simp only [adjS, hxlt, hylt, ↓reduceDIte] at hxy
    have hdiff_card : (Rset \ Lset.image σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hL_to_R, Finset.card_image_of_injective Lset σ.injective,
        hRcard, hLcard]
      omega
    obtain ⟨yStar, hyStar_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hyStar_mem : yStar ∈ Rset \ Lset.image σ := by rw [hyStar_eq]; simp
    have hyStar_ge : ¬ yStar.1 < k - 1 := (mem_filter.mp (mem_sdiff.mp hyStar_mem).1).2
    have hyStar_notImg : yStar ∉ Lset.image σ := (mem_sdiff.mp hyStar_mem).2
    have hpre_ge : ¬ (σ.symm yStar).1 < k - 1 := by
      intro hlt
      exact hyStar_notImg (mem_image.mpr ⟨σ.symm yStar, mem_filter.mpr ⟨mem_univ _, hlt⟩,
        σ.apply_symm_apply yStar⟩)
    have hfix_yStar : σ yStar = yStar ∧ adj z ⟨yStar.1 - (k - 1), by omega⟩ := by
      have h := hσ (σ.symm yStar)
      rw [σ.apply_symm_apply] at h
      simp only [adjS, hpre_ge, hyStar_ge, ↓reduceDIte] at h
      have heq : σ.symm yStar = yStar := h.1
      have hfix : σ yStar = yStar := by
        calc σ yStar = σ (σ.symm yStar) := by rw [heq]
          _ = yStar := σ.apply_symm_apply yStar
      have h2 := h.2
      exact ⟨hfix, by convert h2 using 2; exact congrArg (fun x : Fin m => x.1 - (k - 1)) heq.symm⟩
    have hother_R_to_L : ∀ y : Fin m, ¬ y.1 < k - 1 → y ≠ yStar → (σ y).1 < k - 1 := by
      intro y hyge hyne
      by_contra hge
      have h := hσ y
      simp only [adjS, hyge, hge, ↓reduceDIte] at h
      have hy_notImg : y ∉ Lset.image σ := by
        intro himg
        obtain ⟨x, hxL, hxy⟩ := mem_image.mp himg
        have hx_eq_y : x = y := σ.injective (hxy.trans h.1)
        exact hyge (hx_eq_y ▸ (mem_filter.mp hxL).2)
      have hy_in : y ∈ Rset \ Lset.image σ := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyge⟩, hy_notImg⟩
      rw [hyStar_eq, mem_singleton] at hy_in
      exact hyne hy_in
    let bStar : Fin k := ⟨yStar.1 - (k - 1), by omega⟩
    let g₁ : Fin k → Fin k := fun a =>
      if ha : a.1 < k - 1 then ⟨(σ ⟨a.1, by omega⟩).1 - (k - 1), by omega⟩
      else bStar
    have hg₁_adj : ∀ a : Fin k, adj a (g₁ a) := by
      intro a
      by_cases ha : a.1 < k - 1
      · simp only [g₁, ha, ↓reduceDIte]
        have h := hσ ⟨a.1, by omega⟩
        have hge : ¬ (σ ⟨a.1, by omega⟩).1 < k - 1 := by
          intro hlt; simp only [adjS, ha, hlt, ↓reduceDIte] at h
        simp only [adjS, ha, hge, ↓reduceDIte] at h
        exact h
      · have haz : a = z := Fin.ext (by simp only [z]; omega)
        subst haz
        simp only [g₁, ha, ↓reduceDIte]
        exact hfix_yStar.2
    have hg₁_inj : Function.Injective g₁ := by
      intro a₁ a₂ h
      by_cases h1 : a₁.1 < k - 1 <;> by_cases h2 : a₂.1 < k - 1
      · simp only [g₁, h1, h2, ↓reduceDIte] at h
        have hge₁ : ¬ (σ ⟨a₁.1, by omega⟩).1 < k - 1 := by
          intro hlt; exact (by have _h := hσ ⟨a₁.1, by omega⟩; simp only [adjS, h1, hlt, ↓reduceDIte] at _h)
        have hge₂ : ¬ (σ ⟨a₂.1, by omega⟩).1 < k - 1 := by
          intro hlt; exact (by have _h := hσ ⟨a₂.1, by omega⟩; simp only [adjS, h2, hlt, ↓reduceDIte] at _h)
        have hval := congrArg Fin.val h
        have hσeq : σ ⟨a₁.1, by omega⟩ = σ ⟨a₂.1, by omega⟩ := Fin.ext (by dsimp at hval; omega)
        exact Fin.ext (by have := congrArg Fin.val (σ.injective hσeq); dsimp at this; exact this)
      · simp only [g₁, h1, h2, ↓reduceDIte] at h
        have hge₁ : ¬ (σ ⟨a₁.1, by omega⟩).1 < k - 1 := by
          intro hlt; exact (by have _h := hσ ⟨a₁.1, by omega⟩; simp only [adjS, h1, hlt, ↓reduceDIte] at _h)
        have hval := congrArg Fin.val h
        have hσeq : σ ⟨a₁.1, by omega⟩ = yStar := Fin.ext (by simp only [bStar] at hval; omega)
        exact (hyStar_notImg (mem_image.mpr ⟨⟨a₁.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, hσeq⟩)).elim
      · simp only [g₁, h1, h2, ↓reduceDIte] at h
        have hge₂ : ¬ (σ ⟨a₂.1, by omega⟩).1 < k - 1 := by
          intro hlt; exact (by have _h := hσ ⟨a₂.1, by omega⟩; simp only [adjS, h2, hlt, ↓reduceDIte] at _h)
        have hval := congrArg Fin.val h
        have hσeq : σ ⟨a₂.1, by omega⟩ = yStar := Fin.ext (by simp only [bStar] at hval; omega)
        exact (hyStar_notImg (mem_image.mpr ⟨⟨a₂.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, h2⟩, hσeq⟩)).elim
      · exact Fin.ext (by omega)
    let σ₁ : Equiv.Perm (Fin k) := Equiv.ofBijective g₁ ((Finite.injective_iff_bijective).mp hg₁_inj)
    have hσ₁_adj : ∀ a, adj a (σ₁ a) := hg₁_adj
    have hσ₁_z : σ₁ z = bStar := by
      change g₁ z = bStar
      have hzge : ¬ z.1 < k - 1 := by simp [z]
      simp [g₁, hzge]
    let g₂ : Fin k → Fin k := fun b =>
      if hb : b = bStar then z
      else ⟨(σ ⟨b.1 + (k - 1), by omega⟩).1, by
        have hge : ¬ (b.1 + (k - 1)) < k - 1 := by omega
        have hne : (⟨b.1 + (k - 1), by omega⟩ : Fin m) ≠ yStar := fun heq => by
          have hv := congrArg Fin.val heq
          exact hb (Fin.ext (by dsimp [bStar] at *; omega))
        have hlt := hother_R_to_L ⟨b.1 + (k - 1), by omega⟩ hge hne
        omega⟩
    have hg₂_adj : ∀ b : Fin k, adj (g₂ b) b := by
      intro b
      by_cases hb : b = bStar
      · subst hb; simp only [g₂, ↓reduceDIte]; exact hfix_yStar.2
      · simp only [g₂, hb, ↓reduceDIte]
        have hge : ¬ (b.1 + (k - 1)) < k - 1 := by omega
        have hne : (⟨b.1 + (k - 1), by omega⟩ : Fin m) ≠ yStar := fun heq => by
          have hv := congrArg Fin.val heq
          exact hb (Fin.ext (by dsimp [bStar] at *; omega))
        have hlt := hother_R_to_L ⟨b.1 + (k - 1), by omega⟩ hge hne
        have h := hσ ⟨b.1 + (k - 1), by omega⟩
        simp only [adjS, hge, hlt, ↓reduceDIte] at h
        have hbeq : (⟨b.1 + (k - 1) - (k - 1), by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
        rwa [hbeq] at h
    have hg₂_inj : Function.Injective g₂ := by
      intro b₁ b₂ h
      by_cases h1 : b₁ = bStar <;> by_cases h2 : b₂ = bStar
      · exact h1.trans h2.symm
      · simp only [g₂, h1, h2, ↓reduceDIte] at h
        have hge₂ : ¬ (b₂.1 + (k - 1)) < k - 1 := by omega
        have hne₂ : (⟨b₂.1 + (k - 1), by omega⟩ : Fin m) ≠ yStar := fun heq => by
          have hv := congrArg Fin.val heq
          exact h2 (Fin.ext (by dsimp [bStar] at *; omega))
        have hlt₂ := hother_R_to_L ⟨b₂.1 + (k - 1), by omega⟩ hge₂ hne₂
        have hv := congrArg Fin.val h
        simp only [z] at hv
        omega
      · simp only [g₂, h1, h2, ↓reduceDIte] at h
        have hge₁ : ¬ (b₁.1 + (k - 1)) < k - 1 := by omega
        have hne₁ : (⟨b₁.1 + (k - 1), by omega⟩ : Fin m) ≠ yStar := fun heq => by
          have hv := congrArg Fin.val heq
          exact h1 (Fin.ext (by dsimp [bStar] at *; omega))
        have hlt₁ := hother_R_to_L ⟨b₁.1 + (k - 1), by omega⟩ hge₁ hne₁
        have hv := congrArg Fin.val h
        simp only [z] at hv
        omega
      · simp only [g₂, h1, h2, ↓reduceDIte] at h
        have hσeq : σ ⟨b₁.1 + (k - 1), by omega⟩ = σ ⟨b₂.1 + (k - 1), by omega⟩ :=
          Fin.ext (congrArg (fun a : Fin k => a.1) h)
        have hv := congrArg Fin.val (σ.injective hσeq)
        dsimp at hv
        exact Fin.ext (by omega)
    let τ₂ : Equiv.Perm (Fin k) := Equiv.ofBijective g₂ ((Finite.injective_iff_bijective).mp hg₂_inj)
    let σ₂ : Equiv.Perm (Fin k) := τ₂⁻¹
    have hσ₂_adj : ∀ a, adj a (σ₂ a) := by
      intro a
      have h := hg₂_adj (σ₂ a)
      have hinv : g₂ (σ₂ a) = a := τ₂.apply_symm_apply a
      rwa [hinv] at h
    have hσ₂_z : σ₂ z = bStar := by
      apply τ₂.injective
      change τ₂ (τ₂.symm z) = τ₂ bStar
      rw [τ₂.apply_symm_apply]
      change z = g₂ bStar
      simp [g₂]
    have hsign_eq : Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂ :=
      hsign_z σ₁ σ₂ hσ₁_adj hσ₂_adj (hσ₁_z.trans hσ₂_z.symm)
    let bStarW : Fin (2 * k) := ⟨bStar.1 + k, by omega⟩
    have hzb_ne : zW ≠ bStarW := fun h => by
      have hv := congrArg Fin.val h
      simp only [zW, bStarW] at hv
      omega
    have hhat_eq : (σ.extendDomain emb) * Equiv.swap zW bStarW =
        swapSides * (σ₁.extendDomain eLeft) * (τ₂.extendDomain eRight) := by
      apply Equiv.ext
      intro w
      change (σ.extendDomain emb) (Equiv.swap zW bStarW w) =
        swapSides ((σ₁.extendDomain eLeft) ((τ₂.extendDomain eRight) w))
      by_cases hw : w.1 < k
      · have hnotR : ¬ (¬ w.1 < k) := not_not.mpr hw
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ₂ eRight hnotR]
        rw [Equiv.Perm.extendDomain_apply_subtype σ₁ eLeft hw]
        have hne_b : w ≠ bStarW := fun h => by
          have hv := congrArg Fin.val h; simp only [bStarW] at hv; omega
        by_cases hwz : w = zW
        · subst hwz
          rw [Equiv.swap_apply_left]
          have hbne : bStarW ≠ zW := hzb_ne.symm
          rw [Equiv.Perm.extendDomain_apply_subtype σ emb hbne]
          have hinv_b : emb.symm ⟨bStarW, hbne⟩ = yStar := by
            apply Fin.ext
            have hge : ¬ bStarW.1 < k - 1 := by simp only [bStarW]; omega
            change (if h : bStarW.1 < k - 1 then (⟨bStarW.1, by omega⟩ : Fin m) else ⟨bStarW.1 - 1, by omega⟩).1 = yStar.1
            simp only [hge, ↓reduceDIte, bStarW, bStar]
            omega
          rw [hinv_b, hfix_yStar.1]
          have hσ₁_eq : σ₁ (eLeft.symm ⟨zW, hw⟩) = bStar := by
            have harg : eLeft.symm ⟨zW, hw⟩ = z := Fin.ext rfl
            rw [harg, hσ₁_z]
          rw [hσ₁_eq]
          apply Fin.ext
          dsimp only [emb, swapSides, eLeft, bStar]
          have hlt : (yStar.1 - (k - 1)) < k := by omega
          dsimp only [Equiv.coe_fn_mk]
          rw [dif_neg hyStar_ge, dif_pos hlt]; dsimp only
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hwz hne_b]
          rw [Equiv.Perm.extendDomain_apply_subtype σ emb hwz]
          have hwlt : w.1 < k - 1 := by
            have : w.1 ≠ k - 1 := fun h => hwz (Fin.ext h)
            omega
          have hinv_w : emb.symm ⟨w, hwz⟩ = ⟨w.1, by omega⟩ := by
            apply Fin.ext
            dsimp only [emb, Equiv.coe_fn_symm_mk]
            rw [dif_pos hwlt]
          rw [hinv_w]
          have hge_σw : ¬ (σ ⟨w.1, by omega⟩).1 < k - 1 := by
            intro hlt; exact (by have _h := hσ ⟨w.1, by omega⟩; simp only [adjS, hwlt, hlt, ↓reduceDIte] at _h)
          apply Fin.ext
          dsimp only [emb, swapSides, eLeft, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hlt_lhs : (σ₁ ⟨w.1, hw⟩).1 < k := (σ₁ ⟨w.1, hw⟩).2
          rw [dif_neg hge_σw, dif_pos hlt_lhs]
          dsimp only
          have hσ₁w : (σ₁ ⟨w.1, hw⟩).1 = (σ ⟨w.1, by omega⟩).1 - (k - 1) := by
            change (g₁ ⟨w.1, hw⟩).1 = _
            simp [g₁, hwlt]
          rw [hσ₁w]
          omega
      · rw [Equiv.Perm.extendDomain_apply_subtype τ₂ eRight hw]
        have hge_rhs : ¬ (eRight (τ₂ (eRight.symm ⟨w, hw⟩))).1.1 < k :=
          (eRight (τ₂ (eRight.symm ⟨w, hw⟩))).2
        rw [Equiv.Perm.extendDomain_apply_not_subtype σ₁ eLeft hge_rhs]
        have hne_z : w ≠ zW := fun h => by
          have hv := congrArg Fin.val h; simp only [zW] at hv; omega
        by_cases hwb : w = bStarW
        · subst hwb
          rw [Equiv.swap_apply_right]
          rw [Equiv.Perm.extendDomain_apply_not_subtype σ emb (not_not.mpr rfl)]
          have harg : eRight.symm ⟨bStarW, hw⟩ = bStar := by
            apply Fin.ext; change bStarW.1 - k = bStar.1; simp only [bStarW]; omega
          rw [harg]
          have hτ₂_b : τ₂ bStar = z := by change g₂ bStar = z; simp [g₂]
          rw [hτ₂_b]
          apply Fin.ext
          dsimp only [swapSides, eRight, zW, z]
          have hge_zk : ¬ (k - 1 + k) < k := by omega
          dsimp only [Equiv.coe_fn_mk]
          rw [dif_neg hge_zk]; dsimp only
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hne_z hwb]
          rw [Equiv.Perm.extendDomain_apply_subtype σ emb hne_z]
          have hge_w1 : ¬ w.1 < k - 1 := by omega
          have hinv_w : emb.symm ⟨w, hne_z⟩ = ⟨w.1 - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only [emb, Equiv.coe_fn_symm_mk]
            rw [dif_neg hge_w1]
          rw [hinv_w]
          have hge_x : ¬ (w.1 - 1) < k - 1 := by omega
          have hne_y : (⟨w.1 - 1, by omega⟩ : Fin m) ≠ yStar := fun heq => by
            have hv := congrArg Fin.val heq
            exact hwb (Fin.ext (by dsimp [bStarW, bStar] at *; omega))
          have hlt_σx := hother_R_to_L ⟨w.1 - 1, by omega⟩ hge_x hne_y
          have hb_ne : eRight.symm ⟨w, hw⟩ ≠ bStar := fun heq => by
            have hv := congrArg Fin.val heq
            change w.1 - k = bStar.1 at hv
            exact hwb (Fin.ext (by simp only [bStarW]; omega))
          have hτ₂_w : (τ₂ (eRight.symm ⟨w, hw⟩)).1 = (σ ⟨w.1 - 1, by omega⟩).1 := by
            change (g₂ (eRight.symm ⟨w, hw⟩)).1 = _
            simp only [g₂, hb_ne, ↓reduceDIte]
            exact congrArg (fun x => (σ x).1) (Fin.ext (by change (w.1 - k) + (k - 1) = w.1 - 1; omega))
          apply Fin.ext
          dsimp only [emb, swapSides, eRight, Equiv.coe_fn_mk]
          have hge_t : ¬ (τ₂ (eRight.symm ⟨w, hw⟩)).1 + k < k := by omega
          rw [dif_pos hlt_σx, dif_neg hge_t]
          dsimp only
          rw [hτ₂_w]
          omega
    have hsign_hat := congrArg Equiv.Perm.sign hhat_eq
    rw [map_mul, Equiv.Perm.sign_swap hzb_ne, Equiv.Perm.sign_extendDomain,
      map_mul, map_mul, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_extendDomain] at hsign_hat
    have hτ₂_sign : Equiv.Perm.sign τ₂ = (Equiv.Perm.sign σ₁)⁻¹ := by
      have h : σ₂⁻¹ = τ₂ := inv_inv τ₂
      rw [← h, map_inv, hsign_eq]
    rw [hτ₂_sign, mul_assoc, mul_inv_cancel, mul_one] at hsign_hat
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign swapSides) with h2 | h2
    · rw [h1, h2] at hsign_hat; exact absurd hsign_hat (by decide)
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [h1, h2] at hsign_hat; exact absurd hsign_hat (by decide)
  -- 4c. 3-edge-connectivity of G*
  have hconn3S : ∀ U V : Finset (Fin m), 0 < U.card + V.card → U.card + V.card < 2 * m →
      3 ≤ (∑ a ∈ U, (Vᶜ.filter (adjS a)).card) +
          (∑ b ∈ V, (Uᶜ.filter (fun a => adjS a b)).card) := by
    -- Helper: relation between K-z cut and K cut with/without z
    have hKz_without : ∀ (P Q : Finset (Fin k)), z ∉ P →
        (∑ a ∈ P, (Qᶜ.filter (adj a)).card) + (∑ b ∈ Q, (Pᶜ.filter (fun a => adj a b)).card) =
        ((∑ a ∈ P, (Qᶜ.filter (adj a)).card) +
          (∑ b ∈ Q, ((Pᶜ.erase z).filter (fun a => adj a b)).card)) +
        (Q.filter (adj z)).card := by
      intro P Q hzP
      have hzPc : z ∈ Pᶜ := mem_compl.mpr hzP
      have hsumQ : ∑ b ∈ Q, (Pᶜ.filter (fun a => adj a b)).card =
          (∑ b ∈ Q, ((Pᶜ.erase z).filter (fun a => adj a b)).card) + (Q.filter (adj z)).card := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hzb : adj z b
        · simp only [hzb, ↓reduceIte]
          have hmem : z ∈ Pᶜ.filter (fun a => adj a b) := mem_filter.mpr ⟨hzPc, hzb⟩
          have heq : (Pᶜ.erase z).filter (fun a => adj a b) = (Pᶜ.filter (fun a => adj a b)).erase z := by
            ext a; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨hne, hP⟩, hab⟩ => ⟨hne, hP, hab⟩, fun ⟨hne, hP, hab⟩ => ⟨⟨hne, hP⟩, hab⟩⟩
          rw [heq, Finset.card_erase_add_one hmem]
        · simp only [hzb, ↓reduceIte, add_zero]
          have heq : (Pᶜ.erase z).filter (fun a => adj a b) = Pᶜ.filter (fun a => adj a b) := by
            ext a
            simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨_, haP⟩, hab⟩; exact ⟨haP, hab⟩
            · rintro ⟨haP, hab⟩; exact ⟨⟨fun h => hzb (h ▸ hab), haP⟩, hab⟩
          rw [heq]
      omega
    have hKz_with : ∀ (P Q : Finset (Fin k)), z ∉ P →
        (∑ a ∈ insert z P, (Qᶜ.filter (adj a)).card) +
          (∑ b ∈ Q, ((insert z P)ᶜ.filter (fun a => adj a b)).card) =
        ((∑ a ∈ P, (Qᶜ.filter (adj a)).card) +
          (∑ b ∈ Q, ((Pᶜ.erase z).filter (fun a => adj a b)).card)) +
        (3 - (Q.filter (adj z)).card) := by
      intro P Q hzP
      rw [Finset.sum_insert hzP]
      have hcompl_eq : (insert z P)ᶜ = Pᶜ.erase z := by
        ext a; simp only [mem_compl, mem_insert, mem_erase, not_or]
      rw [hcompl_eq]
      have hsplit : (Q.filter (adj z)).card + (Qᶜ.filter (adj z)).card = 3 := by
        have hu : Q.filter (adj z) ∪ Qᶜ.filter (adj z) = univ.filter (adj z) := by
          ext b; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
          exact ⟨fun h => h.elim And.right And.right, fun h => (em _).imp (⟨·, h⟩) (⟨·, h⟩)⟩
        have hd : Disjoint (Q.filter (adj z)) (Qᶜ.filter (adj z)) :=
          Finset.disjoint_left.mpr fun b h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
        rw [← Finset.card_union_of_disjoint hd, hu, hrow z]
      omega
    -- Helper: if 0 < |P| + |Q| < 2k - 1 and z ∉ P, then K-z cut ≥ 2
    have hKz_ge2 : ∀ (P Q : Finset (Fin k)), z ∉ P →
        0 < P.card + Q.card → P.card + Q.card < 2 * k - 1 →
        2 ≤ (∑ a ∈ P, (Qᶜ.filter (adj a)).card) +
            (∑ b ∈ Q, ((Pᶜ.erase z).filter (fun a => adj a b)).card) := by
      intro P Q hzP hpos hlt
      have hrle : (Q.filter (adj z)).card ≤ 3 := by
        have hsub : Q.filter (adj z) ⊆ univ.filter (adj z) :=
          Finset.filter_subset_filter _ (Finset.subset_univ Q)
        have h := Finset.card_le_card hsub
        rw [hrow z] at h
        exact h
      by_cases hr : (Q.filter (adj z)).card ≤ 1
      · have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace P Q hpos (by omega)
        have hwo := hKz_without P Q hzP
        omega
      · have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace (insert z P) Q
          (by rw [Finset.card_insert_of_notMem hzP]; omega)
          (by rw [Finset.card_insert_of_notMem hzP]; omega)
        have hw := hKz_with P Q hzP
        omega
    -- Now prove 3 ≤ cut(U, V) by case split on halves
    have hmain_cut : ∀ U V : Finset (Fin m), 0 < U.card + V.card → U.card + V.card < 2 * m →
        3 ≤ (∑ a ∈ U, (Vᶜ.filter (adjS a)).card) +
            (∑ b ∈ V, (Uᶜ.filter (fun a => adjS a b)).card) := by
      intro U V hpos hlt
      let X₁A : Finset (Fin k) := univ.filter (fun a => ∃ h : a.1 < k - 1, ⟨a.1, by omega⟩ ∈ U)
      let X₁B : Finset (Fin k) := univ.filter (fun b => (⟨b.1 + (k - 1), by omega⟩ : Fin m) ∈ V)
      let X₂A : Finset (Fin k) := univ.filter (fun a => ∃ h : a.1 < k - 1, ⟨a.1, by omega⟩ ∈ V)
      let X₂B : Finset (Fin k) := univ.filter (fun b => (⟨b.1 + (k - 1), by omega⟩ : Fin m) ∈ U)
      have hz1 : z ∉ X₁A := by
        intro h; obtain ⟨hlt', _⟩ := (mem_filter.mp h).2; simp only [z] at hlt'; omega
      have hz2 : z ∉ X₂A := by
        intro h; obtain ⟨hlt', _⟩ := (mem_filter.mp h).2; simp only [z] at hlt'; omega
      have hcard_sum : U.card + V.card = (X₁A.card + X₁B.card) + (X₂A.card + X₂B.card) := by
        have hU : U.card = X₁A.card + X₂B.card := by
          let UL := U.filter (fun x => x.1 < k - 1)
          let UR := U.filter (fun x => ¬ x.1 < k - 1)
          have hu : UL ∪ UR = U := by
            ext x; simp only [UL, UR, mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
          have hd : Disjoint UL UR := Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have h1 : UL.card = X₁A.card := by
            refine Finset.card_bij (fun x hx => (⟨x.1, by have := (mem_filter.mp hx).2; omega⟩ : Fin k)) ?_ ?_ ?_
            · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
            · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
            · intro a ha; obtain ⟨h1, h2⟩ := (mem_filter.mp ha).2
              exact ⟨⟨a.1, by omega⟩, mem_filter.mpr ⟨h2, h1⟩, Fin.ext rfl⟩
          have h2 : UR.card = X₂B.card := by
            refine Finset.card_bij (fun x _ => (⟨x.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
            · intro x hx
              have hge : ¬ x.1 < k - 1 := (mem_filter.mp hx).2
              have hv : (⟨x.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
              exact mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hx).1⟩
            · intro x₁ hx₁ x₂ hx₂ h
              have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
              exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
            · intro b hb; exact ⟨⟨b.1 + (k - 1), by omega⟩, mem_filter.mpr ⟨(mem_filter.mp hb).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [← hu, Finset.card_union_of_disjoint hd, h1, h2]
        have hV : V.card = X₂A.card + X₁B.card := by
          let VL := V.filter (fun y => y.1 < k - 1)
          let VR := V.filter (fun y => ¬ y.1 < k - 1)
          have hu : VL ∪ VR = V := by
            ext y; simp only [VL, VR, mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
          have hd : Disjoint VL VR := Finset.disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have h1 : VL.card = X₂A.card := by
            refine Finset.card_bij (fun y hy => (⟨y.1, by have := (mem_filter.mp hy).2; omega⟩ : Fin k)) ?_ ?_ ?_
            · intro y hy; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, (mem_filter.mp hy).1⟩
            · intro y₁ _ y₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
            · intro a ha; obtain ⟨h1, h2⟩ := (mem_filter.mp ha).2
              exact ⟨⟨a.1, by omega⟩, mem_filter.mpr ⟨h2, h1⟩, Fin.ext rfl⟩
          have h2 : VR.card = X₁B.card := by
            refine Finset.card_bij (fun y _ => (⟨y.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
            · intro y hy
              have hge : ¬ y.1 < k - 1 := (mem_filter.mp hy).2
              have hv : (⟨y.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = y := Fin.ext (by dsimp; omega)
              exact mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hy).1⟩
            · intro y₁ hy₁ y₂ hy₂ h
              have h1 := (mem_filter.mp hy₁).2; have h2 := (mem_filter.mp hy₂).2
              exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
            · intro b hb; exact ⟨⟨b.1 + (k - 1), by omega⟩, mem_filter.mpr ⟨(mem_filter.mp hb).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [← hu, Finset.card_union_of_disjoint hd, h1, h2]
        omega
      have hX1A_le : X₁A.card ≤ k - 1 := by
        have hsub : X₁A ⊆ univ.erase z := fun a ha =>
          mem_erase.mpr ⟨fun h => hz1 (h ▸ ha), mem_univ a⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hX2A_le : X₂A.card ≤ k - 1 := by
        have hsub : X₂A ⊆ univ.erase z := fun a ha =>
          mem_erase.mpr ⟨fun h => hz2 (h ▸ ha), mem_univ a⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hX1B_le : X₁B.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ X₁B
      have hX2B_le : X₂B.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ X₂B
      have hdec : (∑ a ∈ U, (Vᶜ.filter (adjS a)).card) + (∑ b ∈ V, (Uᶜ.filter (fun a => adjS a b)).card) =
          ((∑ a ∈ X₁A, (X₁Bᶜ.filter (adj a)).card) +
            (∑ b ∈ X₁B, ((X₁Aᶜ.erase z).filter (fun a => adj a b)).card)) +
          ((∑ a ∈ X₂A, (X₂Bᶜ.filter (adj a)).card) +
            (∑ b ∈ X₂B, ((X₂Aᶜ.erase z).filter (fun a => adj a b)).card)) +
          ((X₂B.filter (fun b => b ∉ X₁B ∧ adj z b)).card +
            (X₁B.filter (fun b => b ∉ X₂B ∧ adj z b)).card) := by
        let UL := U.filter (fun x => x.1 < k - 1)
        let UR := U.filter (fun x => ¬ x.1 < k - 1)
        let VL := V.filter (fun y => y.1 < k - 1)
        let VR := V.filter (fun y => ¬ y.1 < k - 1)
        have hUsum : ∀ f : Fin m → ℕ, ∑ x ∈ U, f x = ∑ x ∈ UL, f x + ∑ x ∈ UR, f x := by
          intro f
          have hu : UL ∪ UR = U := by
            ext x; simp only [UL, UR, mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
          have hd : Disjoint UL UR := Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          rw [← Finset.sum_union hd, hu]
        have hVsum : ∀ f : Fin m → ℕ, ∑ y ∈ V, f y = ∑ y ∈ VL, f y + ∑ y ∈ VR, f y := by
          intro f
          have hu : VL ∪ VR = V := by
            ext y; simp only [VL, VR, mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
          have hd : Disjoint VL VR := Finset.disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          rw [← Finset.sum_union hd, hu]
        have hT1 : ∑ x ∈ UL, (Vᶜ.filter (adjS x)).card = ∑ a ∈ X₁A, (X₁Bᶜ.filter (adj a)).card := by
          refine Finset.sum_bij (fun x hx => (⟨x.1, by have := (mem_filter.mp hx).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro x hx
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
          · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
          · intro a ha
            obtain ⟨hlt, hmem⟩ := (mem_filter.mp ha).2
            exact ⟨⟨a.1, by omega⟩, mem_filter.mpr ⟨hmem, hlt⟩, Fin.ext rfl⟩
          · intro x hx
            have hxlt : x.1 < k - 1 := (mem_filter.mp hx).2
            refine Finset.card_bij (fun y _ => (⟨y.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
            · intro y hy
              have hyVc : y ∉ V := mem_compl.mp (mem_filter.mp hy).1
              have hxy : adjS x y := (mem_filter.mp hy).2
              have hyge : ¬ y.1 < k - 1 := by intro hlt; simp only [adjS, hxlt, hlt, ↓reduceDIte] at hxy
              simp only [adjS, hxlt, hyge, ↓reduceDIte] at hxy
              refine mem_filter.mpr ⟨mem_compl.mpr ?_, hxy⟩
              intro hmem
              have hv : (⟨y.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = y := Fin.ext (by dsimp; omega)
              exact hyVc (hv ▸ (mem_filter.mp hmem).2)
            · intro y₁ hy₁ y₂ hy₂ h
              have hy₁ge : ¬ y₁.1 < k - 1 := by
                intro hlt; exact (by have _h := (mem_filter.mp hy₁).2; simp only [adjS, hxlt, hlt, ↓reduceDIte] at _h)
              have hy₂ge : ¬ y₂.1 < k - 1 := by
                intro hlt; exact (by have _h := (mem_filter.mp hy₂).2; simp only [adjS, hxlt, hlt, ↓reduceDIte] at _h)
              exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
            · intro b hb
              have hbnot : b ∉ X₁B := mem_compl.mp (mem_filter.mp hb).1
              have hab : adj ⟨x.1, by omega⟩ b := (mem_filter.mp hb).2
              refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
              refine mem_filter.mpr ⟨mem_compl.mpr (fun hV => hbnot (mem_filter.mpr ⟨mem_univ _, hV⟩)), ?_⟩
              have hge : ¬ b.1 + (k - 1) < k - 1 := by omega
              simp only [adjS, hxlt, hge, ↓reduceDIte]
              have hbeq : (⟨b.1 + (k - 1) - (k - 1), by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
              rwa [hbeq]
        have hT2 : ∑ y ∈ VL, (Uᶜ.filter (fun x => adjS x y)).card =
            ∑ a ∈ X₂A, (X₂Bᶜ.filter (adj a)).card := by
          refine Finset.sum_bij (fun y hy => (⟨y.1, by have := (mem_filter.mp hy).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, (mem_filter.mp hy).1⟩
          · intro y₁ _ y₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
          · intro a ha
            obtain ⟨hlt, hmem⟩ := (mem_filter.mp ha).2
            exact ⟨⟨a.1, by omega⟩, mem_filter.mpr ⟨hmem, hlt⟩, Fin.ext rfl⟩
          · intro y hy
            have hylt : y.1 < k - 1 := (mem_filter.mp hy).2
            refine Finset.card_bij (fun x _ => (⟨x.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
            · intro x hx
              have hxUc : x ∉ U := mem_compl.mp (mem_filter.mp hx).1
              have hxy : adjS x y := (mem_filter.mp hx).2
              have hxge : ¬ x.1 < k - 1 := by intro hlt; simp only [adjS, hlt, hylt, ↓reduceDIte] at hxy
              simp only [adjS, hxge, hylt, ↓reduceDIte] at hxy
              refine mem_filter.mpr ⟨mem_compl.mpr ?_, hxy⟩
              intro hmem
              have hv : (⟨x.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
              exact hxUc (hv ▸ (mem_filter.mp hmem).2)
            · intro x₁ hx₁ x₂ hx₂ h
              have hx₁ge : ¬ x₁.1 < k - 1 := by
                intro hlt; exact (by have _h := (mem_filter.mp hx₁).2; simp only [adjS, hlt, hylt, ↓reduceDIte] at _h)
              have hx₂ge : ¬ x₂.1 < k - 1 := by
                intro hlt; exact (by have _h := (mem_filter.mp hx₂).2; simp only [adjS, hlt, hylt, ↓reduceDIte] at _h)
              exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
            · intro b hb
              have hbnot : b ∉ X₂B := mem_compl.mp (mem_filter.mp hb).1
              have hab : adj ⟨y.1, by omega⟩ b := (mem_filter.mp hb).2
              refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
              refine mem_filter.mpr ⟨mem_compl.mpr (fun hU => hbnot (mem_filter.mpr ⟨mem_univ _, hU⟩)), ?_⟩
              have hge : ¬ b.1 + (k - 1) < k - 1 := by omega
              simp only [adjS, hge, hylt, ↓reduceDIte]
              have hbeq : (⟨b.1 + (k - 1) - (k - 1), by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
              rwa [hbeq]
        have hT3 : ∑ x ∈ UR, (Vᶜ.filter (adjS x)).card =
            (∑ b ∈ X₂B, ((X₂Aᶜ.erase z).filter (fun a => adj a b)).card) +
            (X₂B.filter (fun b => b ∉ X₁B ∧ adj z b)).card := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_bij (fun x _ => (⟨x.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro x hx
            have hxge : ¬ x.1 < k - 1 := (mem_filter.mp hx).2
            have hv : (⟨x.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
            exact mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hx).1⟩
          · intro x₁ hx₁ x₂ hx₂ h
            have hx₁ge : ¬ x₁.1 < k - 1 := (mem_filter.mp hx₁).2
            have hx₂ge : ¬ x₂.1 < k - 1 := (mem_filter.mp hx₂).2
            exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
          · intro b hb
            refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hb).2, by dsimp; omega⟩
          · intro x hx
            have hxge : ¬ x.1 < k - 1 := (mem_filter.mp hx).2
            let b : Fin k := ⟨x.1 - (k - 1), by omega⟩
            let sL := (Vᶜ.filter (adjS x)).filter (fun y => y.1 < k - 1)
            let sR := (Vᶜ.filter (adjS x)).filter (fun y => ¬ y.1 < k - 1)
            have hsp : (Vᶜ.filter (adjS x)).card = sL.card + sR.card := by
              have hu : sL ∪ sR = Vᶜ.filter (adjS x) := by
                ext y; simp only [sL, sR, mem_union, mem_filter]
                exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
              have hd : Disjoint sL sR := Finset.disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
              rw [← Finset.card_union_of_disjoint hd, hu]
            have hsL : sL.card = ((X₂Aᶜ.erase z).filter (fun a => adj a b)).card := by
              refine Finset.card_bij (fun y hy => (⟨y.1, by have := (mem_filter.mp hy).2; omega⟩ : Fin k)) ?_ ?_ ?_
              · intro y hy
                have hylt : y.1 < k - 1 := (mem_filter.mp hy).2
                have hyVc : y ∉ V := mem_compl.mp (mem_filter.mp (mem_filter.mp hy).1).1
                have hxy : adjS x y := (mem_filter.mp (mem_filter.mp hy).1).2
                simp only [adjS, hxge, hylt, ↓reduceDIte] at hxy
                refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_compl.mpr ?_⟩, hxy⟩
                · intro heq; have := congrArg Fin.val heq; simp only [z] at this; omega
                · intro hmem; exact hyVc (mem_filter.mp hmem).2.2
              · intro y₁ _ y₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
              · intro a ha
                have haz : a ≠ z := ne_of_mem_erase (mem_filter.mp ha).1
                have hanot : a ∉ X₂A := mem_compl.mp (mem_of_mem_erase (mem_filter.mp ha).1)
                have hab : adj a b := (mem_filter.mp ha).2
                have halt : a.1 < k - 1 := by
                  have : a.1 ≠ k - 1 := fun h => haz (Fin.ext h)
                  omega
                refine ⟨⟨a.1, by omega⟩, ?_, Fin.ext rfl⟩
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr ?_, ?_⟩, halt⟩
                · intro hV; exact hanot (mem_filter.mpr ⟨mem_univ _, halt, hV⟩)
                · simp only [adjS, hxge, halt, ↓reduceDIte]; exact hab
            have hsR : sR.card = if b ∉ X₁B ∧ adj z b then 1 else 0 := by
              by_cases hc : b ∉ X₁B ∧ adj z b
              · rw [if_pos hc]
                have hseq : sR = {x} := by
                  ext y
                  simp only [sR, mem_filter, mem_compl, mem_singleton]
                  constructor
                  · rintro ⟨⟨_, hxy⟩, hyge⟩
                    simp only [adjS, hxge, hyge, ↓reduceDIte] at hxy
                    exact hxy.1.symm
                  · rintro rfl
                    refine ⟨⟨?_, ?_⟩, hxge⟩
                    · intro hxV
                      have hv : (⟨b.1 + (k - 1), by omega⟩ : Fin m) = y := Fin.ext (by dsimp [b]; omega)
                      exact hc.1 (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ hxV⟩)
                    · simp only [adjS, hxge, ↓reduceDIte]; exact ⟨trivial, by convert hc.2⟩
                rw [hseq, Finset.card_singleton]
              · rw [if_neg hc]
                have hseq : sR = ∅ := by
                  ext y
                  simp only [sR, mem_filter, mem_compl, notMem_empty, iff_false, not_and]
                  intro ⟨hyVc, hxy⟩ hyge
                  simp only [adjS, hxge, hyge, ↓reduceDIte] at hxy
                  rcases hxy with ⟨rfl, hzb⟩
                  apply hc
                  refine ⟨?_, hzb⟩
                  intro hb1
                  have hv : (⟨b.1 + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by simp only [b]; omega)
                  exact hyVc (hv ▸ (mem_filter.mp hb1).2)
                rw [hseq, Finset.card_empty]
            rw [hsp, hsL, hsR]
        have hT4 : ∑ y ∈ VR, (Uᶜ.filter (fun x => adjS x y)).card =
            (∑ b ∈ X₁B, ((X₁Aᶜ.erase z).filter (fun a => adj a b)).card) +
            (X₁B.filter (fun b => b ∉ X₂B ∧ adj z b)).card := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_bij (fun y _ => (⟨y.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro y hy
            have hyge : ¬ y.1 < k - 1 := (mem_filter.mp hy).2
            have hv : (⟨y.1 - (k - 1) + (k - 1), by omega⟩ : Fin m) = y := Fin.ext (by dsimp; omega)
            exact mem_filter.mpr ⟨mem_univ _, hv.symm ▸ (mem_filter.mp hy).1⟩
          · intro y₁ hy₁ y₂ hy₂ h
            have hy₁ge : ¬ y₁.1 < k - 1 := (mem_filter.mp hy₁).2
            have hy₂ge : ¬ y₂.1 < k - 1 := (mem_filter.mp hy₂).2
            exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
          · intro b hb
            refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hb).2, by dsimp; omega⟩
          · intro y hy
            have hyge : ¬ y.1 < k - 1 := (mem_filter.mp hy).2
            let b : Fin k := ⟨y.1 - (k - 1), by omega⟩
            let sL := (Uᶜ.filter (fun x => adjS x y)).filter (fun x => x.1 < k - 1)
            let sR := (Uᶜ.filter (fun x => adjS x y)).filter (fun x => ¬ x.1 < k - 1)
            have hsp : (Uᶜ.filter (fun x => adjS x y)).card = sL.card + sR.card := by
              have hu : sL ∪ sR = Uᶜ.filter (fun x => adjS x y) := by
                ext x; simp only [sL, sR, mem_union, mem_filter]
                exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
              have hd : Disjoint sL sR := Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
              rw [← Finset.card_union_of_disjoint hd, hu]
            have hsL : sL.card = ((X₁Aᶜ.erase z).filter (fun a => adj a b)).card := by
              refine Finset.card_bij (fun x hx => (⟨x.1, by have := (mem_filter.mp hx).2; omega⟩ : Fin k)) ?_ ?_ ?_
              · intro x hx
                have hxlt : x.1 < k - 1 := (mem_filter.mp hx).2
                have hxUc : x ∉ U := mem_compl.mp (mem_filter.mp (mem_filter.mp hx).1).1
                have hxy : adjS x y := (mem_filter.mp (mem_filter.mp hx).1).2
                simp only [adjS, hxlt, hyge, ↓reduceDIte] at hxy
                refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_compl.mpr ?_⟩, hxy⟩
                · intro heq; have := congrArg Fin.val heq; simp only [z] at this; omega
                · intro hmem; exact hxUc (mem_filter.mp hmem).2.2
              · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun a : Fin k => a.1) h)
              · intro a ha
                have haz : a ≠ z := ne_of_mem_erase (mem_filter.mp ha).1
                have hanot : a ∉ X₁A := mem_compl.mp (mem_of_mem_erase (mem_filter.mp ha).1)
                have hab : adj a b := (mem_filter.mp ha).2
                have halt : a.1 < k - 1 := by
                  have : a.1 ≠ k - 1 := fun h => haz (Fin.ext h)
                  omega
                refine ⟨⟨a.1, by omega⟩, ?_, Fin.ext rfl⟩
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr ?_, ?_⟩, halt⟩
                · intro hU; exact hanot (mem_filter.mpr ⟨mem_univ _, halt, hU⟩)
                · simp only [adjS, halt, hyge, ↓reduceDIte]; exact hab
            have hsR : sR.card = if b ∉ X₂B ∧ adj z b then 1 else 0 := by
              by_cases hc : b ∉ X₂B ∧ adj z b
              · rw [if_pos hc]
                have hseq : sR = {y} := by
                  ext x
                  simp only [sR, mem_filter, mem_compl, mem_singleton]
                  constructor
                  · rintro ⟨⟨_, hxy⟩, hxge⟩
                    simp only [adjS, hxge, hyge, ↓reduceDIte] at hxy
                    exact hxy.1
                  · rintro rfl
                    refine ⟨⟨?_, ?_⟩, hyge⟩
                    · intro hyU
                      have hv : (⟨b.1 + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by dsimp [b]; omega)
                      exact hc.1 (mem_filter.mpr ⟨mem_univ _, hv.symm ▸ hyU⟩)
                    · simp only [adjS, hyge, ↓reduceDIte]; exact ⟨trivial, by convert hc.2⟩
                rw [hseq, Finset.card_singleton]
              · rw [if_neg hc]
                have hseq : sR = ∅ := by
                  ext x
                  simp only [sR, mem_filter, mem_compl, notMem_empty, iff_false, not_and]
                  intro ⟨hxUc, hxy⟩ hxge
                  simp only [adjS, hxge, hyge, ↓reduceDIte] at hxy
                  rcases hxy with ⟨rfl, hzb⟩
                  apply hc
                  refine ⟨?_, hzb⟩
                  intro hb2
                  have hv : (⟨b.1 + (k - 1), by omega⟩ : Fin m) = x := Fin.ext (by simp only [b]; omega)
                  exact hxUc (hv ▸ (mem_filter.mp hb2).2)
                rw [hseq, Finset.card_empty]
            rw [hsp, hsL, hsR]
        rw [hUsum, hVsum, hT1, hT2, hT3, hT4]
        omega
      -- Case 1: Half 1 is empty
      by_cases h1e : X₁A.card + X₁B.card = 0
      · have hX1B_empty : X₁B = ∅ := Finset.card_eq_zero.mp (by omega)
        have hC_eq : (X₂B.filter (fun b => b ∉ X₁B ∧ adj z b)).card = (X₂B.filter (adj z)).card := by
          congr 1; ext b; simp [hX1B_empty]
        have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace X₂A X₂B (by omega) (by omega)
        have hwo := hKz_without X₂A X₂B hz2
        omega
      -- Case 2: Half 2 is empty
      by_cases h2e : X₂A.card + X₂B.card = 0
      · have hX2B_empty : X₂B = ∅ := Finset.card_eq_zero.mp (by omega)
        have hC_eq : (X₁B.filter (fun b => b ∉ X₂B ∧ adj z b)).card = (X₁B.filter (adj z)).card := by
          congr 1; ext b; simp [hX2B_empty]
        have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace X₁A X₁B (by omega) (by omega)
        have hwo := hKz_without X₁A X₁B hz1
        omega
      -- Case 3: Half 1 is full (2k - 1)
      by_cases h1f : X₁A.card + X₁B.card = 2 * k - 1
      · have hX1B_univ : X₁B = univ := Finset.eq_univ_of_card X₁B (by rw [Fintype.card_fin]; omega)
        have hC_eq : (X₁B.filter (fun b => b ∉ X₂B ∧ adj z b)).card = 3 - (X₂B.filter (adj z)).card := by
          have heq : X₁B.filter (fun b => b ∉ X₂B ∧ adj z b) = X₂Bᶜ.filter (adj z) := by
            ext b; simp [hX1B_univ]
          rw [heq]
          have hsp : (X₂B.filter (adj z)).card + (X₂Bᶜ.filter (adj z)).card = 3 := by
            have hu : X₂B.filter (adj z) ∪ X₂Bᶜ.filter (adj z) = univ.filter (adj z) := by
              ext b; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
              exact ⟨fun h => h.elim And.right And.right, fun h => (em _).imp (⟨·, h⟩) (⟨·, h⟩)⟩
            have hd : Disjoint (X₂B.filter (adj z)) (X₂Bᶜ.filter (adj z)) :=
              Finset.disjoint_left.mpr fun b h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
            rw [← Finset.card_union_of_disjoint hd, hu, hrow z]
          omega
        have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace (insert z X₂A) X₂B
          (by rw [Finset.card_insert_of_notMem hz2]; omega)
          (by rw [Finset.card_insert_of_notMem hz2]; omega)
        have hw := hKz_with X₂A X₂B hz2
        omega
      -- Case 4: Half 2 is full (2k - 1)
      by_cases h2f : X₂A.card + X₂B.card = 2 * k - 1
      · have hX2B_univ : X₂B = univ := Finset.eq_univ_of_card X₂B (by rw [Fintype.card_fin]; omega)
        have hC_eq : (X₂B.filter (fun b => b ∉ X₁B ∧ adj z b)).card = 3 - (X₁B.filter (adj z)).card := by
          have heq : X₂B.filter (fun b => b ∉ X₁B ∧ adj z b) = X₁Bᶜ.filter (adj z) := by
            ext b; simp [hX2B_univ]
          rw [heq]
          have hsp : (X₁B.filter (adj z)).card + (X₁Bᶜ.filter (adj z)).card = 3 := by
            have hu : X₁B.filter (adj z) ∪ X₁Bᶜ.filter (adj z) = univ.filter (adj z) := by
              ext b; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
              exact ⟨fun h => h.elim And.right And.right, fun h => (em _).imp (⟨·, h⟩) (⟨·, h⟩)⟩
            have hd : Disjoint (X₁B.filter (adj z)) (X₁Bᶜ.filter (adj z)) :=
              Finset.disjoint_left.mpr fun b h1 h2 => (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1
            rw [← Finset.card_union_of_disjoint hd, hu, hrow z]
          omega
        have h3 := brace_cut_ge3 (by omega) hrow hcol hbrace (insert z X₁A) X₁B
          (by rw [Finset.card_insert_of_notMem hz1]; omega)
          (by rw [Finset.card_insert_of_notMem hz1]; omega)
        have hw := hKz_with X₁A X₁B hz1
        omega
      -- Case 5: Both halves are nonempty and proper -> each contributes ≥ 2, sum ≥ 4
      have hge1 := hKz_ge2 X₁A X₁B hz1 (by omega) (by omega)
      have hge2 := hKz_ge2 X₂A X₂B hz2 (by omega) (by omega)
      omega
    exact hmain_cut
  -- 4d. Every 6-cycle in G* uses at least 2 vertices from the 3-element cut set
  let cutSet : Finset (Fin m) := univ.filter (fun x => ∃ h : ¬ x.1 < k - 1, adj z ⟨x.1 - (k - 1), by omega⟩)
  have hcutSet_card : cutSet.card = 3 := by
    have hbij : cutSet.card = (univ.filter (adj z)).card := by
      refine Finset.card_bij (fun x _ => (⟨x.1 - (k - 1), by omega⟩ : Fin k)) ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (mem_filter.mp hx₁).2.1
        have h2 := (mem_filter.mp hx₂).2.1
        exact Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)
      · intro b hb
        refine ⟨⟨b.1 + (k - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine mem_filter.mpr ⟨mem_univ _, by dsimp; omega, ?_⟩
        have hbeq : (⟨b.1 + (k - 1) - (k - 1), by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
        rw [hbeq]
        exact (mem_filter.mp hb).2
    rw [hbij, hrow z]
  have hC6_hit2 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin m,
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adjS a₁ b₁ → adjS a₁ b₂ → adjS a₂ b₂ → adjS a₂ b₃ → adjS a₃ b₃ → adjS a₃ b₁ →
      2 ≤ (({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet).card := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ha12 ha13 ha23 hb12 hb13 hb23 h11 h12 h22 h23 h33 h31
    -- Helper: if x ≥ k-1 is adjacent to two distinct y₁, y₂ ≥ k-1, contradiction
    have hno_two_R : ∀ x y₁ y₂ : Fin m, ¬ x.1 < k - 1 → ¬ y₁.1 < k - 1 → ¬ y₂.1 < k - 1 →
        y₁ ≠ y₂ → adjS x y₁ → adjS x y₂ → False := by
      intro x y₁ y₂ hx hy₁ hy₂ hne h1 h2
      simp only [adjS, hx, hy₁, ↓reduceDIte] at h1
      simp only [adjS, hx, hy₂, ↓reduceDIte] at h2
      exact hne (h1.1.symm.trans h2.1)
    -- Helper: if x < k-1 is adjacent to y, then ¬ y < k-1
    have hL_nbr_R : ∀ x y : Fin m, x.1 < k - 1 → adjS x y → ¬ y.1 < k - 1 := by
      intro x y hx hxy hy; simp only [adjS, hx, hy, ↓reduceDIte] at hxy
    have hL_nbr_R' : ∀ x y : Fin m, y.1 < k - 1 → adjS x y → ¬ x.1 < k - 1 := by
      intro x y hy hxy hx; simp only [adjS, hx, hy, ↓reduceDIte] at hxy
    -- Helper: if x ≥ k-1 and y ≥ k-1 and adjS x y, then x ∈ cutSet
    have hRR_cut : ∀ x y : Fin m, ¬ x.1 < k - 1 → ¬ y.1 < k - 1 → adjS x y → x ∈ cutSet := by
      intro x y hx hy hxy
      simp only [adjS, hx, hy, ↓reduceDIte] at hxy
      exact mem_filter.mpr ⟨mem_univ _, hx, hxy.2⟩
    -- Cannot have all 3 of a₁, a₂, a₃ < k-1 (else 6-cycle in K - z)
    have hnot_all_aL : ¬ (a₁.1 < k - 1 ∧ a₂.1 < k - 1 ∧ a₃.1 < k - 1) := by
      rintro ⟨h1, h2, h3⟩
      have hb1 : ¬ b₁.1 < k - 1 := hL_nbr_R a₁ b₁ h1 h11
      have hb2 : ¬ b₂.1 < k - 1 := hL_nbr_R a₁ b₂ h1 h12
      have hb3 : ¬ b₃.1 < k - 1 := hL_nbr_R a₂ b₃ h2 h23
      simp only [adjS, h1, h2, h3, hb1, hb2, hb3, ↓reduceDIte] at h11 h12 h22 h23 h33 h31
      exact hno6 ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩ ⟨a₃.1, by omega⟩
        ⟨b₁.1 - (k - 1), by omega⟩ ⟨b₂.1 - (k - 1), by omega⟩ ⟨b₃.1 - (k - 1), by omega⟩
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => ha12 (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => ha13 (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => ha23 (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => hb12 (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        (fun h => hb13 (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        (fun h => hb23 (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        h11 h12 h22 h23 h33 h31
    -- Cannot have all 3 of b₁, b₂, b₃ < k-1 (else 6-cycle in K - z via transpose)
    have hnot_all_bL : ¬ (b₁.1 < k - 1 ∧ b₂.1 < k - 1 ∧ b₃.1 < k - 1) := by
      rintro ⟨h1, h2, h3⟩
      have ha1 : ¬ a₁.1 < k - 1 := hL_nbr_R' a₁ b₁ h1 h11
      have ha2 : ¬ a₂.1 < k - 1 := hL_nbr_R' a₂ b₂ h2 h22
      have ha3 : ¬ a₃.1 < k - 1 := hL_nbr_R' a₃ b₃ h3 h33
      simp only [adjS, ha1, ha2, ha3, h1, h2, h3, ↓reduceDIte] at h11 h12 h22 h23 h33 h31
      exact hno6 ⟨b₁.1, by omega⟩ ⟨b₃.1, by omega⟩ ⟨b₂.1, by omega⟩
        ⟨a₁.1 - (k - 1), by omega⟩ ⟨a₃.1 - (k - 1), by omega⟩ ⟨a₂.1 - (k - 1), by omega⟩
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        (fun h => hb13 (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => hb12 (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => hb23.symm (Fin.ext (congrArg (fun a : Fin k => a.1) h)))
        (fun h => ha13 (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        (fun h => ha12 (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        (fun h => ha23.symm (Fin.ext (by have := congrArg (fun a : Fin k => a.1) h; dsimp at this; omega)))
        h11 h31 h33 h23 h22 h12
    -- Case split on which of a₁, a₂, a₃ are < k - 1
    by_cases ha1 : a₁.1 < k - 1 <;> by_cases ha2 : a₂.1 < k - 1 <;> by_cases ha3 : a₃.1 < k - 1
    · exact (hnot_all_aL ⟨ha1, ha2, ha3⟩).elim
    · exact (hno_two_R a₃ b₃ b₁ ha3 (hL_nbr_R a₂ b₃ ha2 h23) (hL_nbr_R a₁ b₁ ha1 h11) hb13.symm h33 h31).elim
    · exact (hno_two_R a₂ b₂ b₃ ha2 (hL_nbr_R a₁ b₂ ha1 h12) (hL_nbr_R a₃ b₃ ha3 h33) hb23 h22 h23).elim
    · -- a₁ < k-1, a₂ ≥ k-1, a₃ ≥ k-1: b₁, b₂ ≥ k-1, so a₂ ∈ cutSet (via b₂) and a₃ ∈ cutSet (via b₁)
      have hb1 : ¬ b₁.1 < k - 1 := hL_nbr_R a₁ b₁ ha1 h11
      have hb2 : ¬ b₂.1 < k - 1 := hL_nbr_R a₁ b₂ ha1 h12
      have hsub : ({a₂, a₃} : Finset (Fin m)) ⊆ ({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₂ ha2 hb2 h22⟩
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₁ ha3 hb1 h31⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair ha23] at hle
      exact hle
    · exact (hno_two_R a₁ b₁ b₂ ha1 (hL_nbr_R a₃ b₁ ha3 h31) (hL_nbr_R a₂ b₂ ha2 h22) hb12 h11 h12).elim
    · -- a₂ < k-1, a₁ ≥ k-1, a₃ ≥ k-1: b₂, b₃ ≥ k-1, so a₁ ∈ cutSet (via b₂) and a₃ ∈ cutSet (via b₃)
      have hb2 : ¬ b₂.1 < k - 1 := hL_nbr_R a₂ b₂ ha2 h22
      have hb3 : ¬ b₃.1 < k - 1 := hL_nbr_R a₂ b₃ ha2 h23
      have hsub : ({a₁, a₃} : Finset (Fin m)) ⊆ ({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₂ ha1 hb2 h12⟩
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₃ ha3 hb3 h33⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair ha13] at hle
      exact hle
    · -- a₃ < k-1, a₁ ≥ k-1, a₂ ≥ k-1: b₃, b₁ ≥ k-1, so a₁ ∈ cutSet (via b₁) and a₂ ∈ cutSet (via b₃)
      have hb1 : ¬ b₁.1 < k - 1 := hL_nbr_R a₃ b₁ ha3 h31
      have hb3 : ¬ b₃.1 < k - 1 := hL_nbr_R a₃ b₃ ha3 h33
      have hsub : ({a₁, a₂} : Finset (Fin m)) ⊆ ({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₁ ha1 hb1 h11⟩
        · exact mem_inter.mpr ⟨by simp, hRR_cut x b₃ ha2 hb3 h23⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair ha12] at hle
      exact hle
    · -- All 3 of a₁, a₂, a₃ ≥ k-1: by hnot_all_bL, some b_j ≥ k-1, adj to two distinct a_i ≥ k-1 -> contradiction!
      by_cases hb1 : b₁.1 < k - 1
      · by_cases hb2 : b₂.1 < k - 1
        · by_cases hb3 : b₃.1 < k - 1
          · exact (hnot_all_bL ⟨hb1, hb2, hb3⟩).elim
          · exact (hno_two_R b₃ a₂ a₃ hb3 ha2 ha3 ha23 ((hadjS_symm a₂ b₃).mp h23) ((hadjS_symm a₃ b₃).mp h33)).elim
        · exact (hno_two_R b₂ a₁ a₂ hb2 ha1 ha2 ha12 ((hadjS_symm a₁ b₂).mp h12) ((hadjS_symm a₂ b₂).mp h22)).elim
      · exact (hno_two_R b₁ a₁ a₃ hb1 ha1 ha3 ha13 ((hadjS_symm a₁ b₁).mp h11) ((hadjS_symm a₃ b₁).mp h31)).elim
  -- 4e. Apply the strong induction theorem to G* and get a contradiction
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, a₁', a₂', a₃', b₁', b₂', b₃',
    ha12, ha13, ha23, hb12, hb13, hb23,
    ha12', ha13', ha23', hb12', hb13', hb23',
    hdisjA, _,
    he11, he12, he22, he23, he33, he31,
    he11', he12', he22', he23', he33', he31'⟩ :=
    exists_two_disjoint_C6_of_3conn_det h1 h2 m m adjS le_rfl hm3 (by convert hrowS) (by convert hcolS) (by convert hconn3S) hdetS
  have hc1 := hC6_hit2 a₁ a₂ a₃ b₁ b₂ b₃ ha12 ha13 ha23 hb12 hb13 hb23 he11 he12 he22 he23 he33 he31
  have hc2 := hC6_hit2 a₁' a₂' a₃' b₁' b₂' b₃' ha12' ha13' ha23' hb12' hb13' hb23' he11' he12' he22' he23' he33' he31'
  have hdisj_inter : Disjoint (({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet)
      (({a₁', a₂', a₃'} : Finset (Fin m)) ∩ cutSet) := by
    rw [Finset.disjoint_left]
    intro x h1x h2x
    have hmem : x ∈ ({a₁, a₂, a₃} : Finset (Fin m)) ∩ {a₁', a₂', a₃'} :=
      mem_inter.mpr ⟨(mem_inter.mp h1x).1, (mem_inter.mp h2x).1⟩
    rw [hdisjA] at hmem
    exact Finset.notMem_empty x hmem
  have hunion_sub : (({a₁, a₂, a₃} : Finset (Fin m)) ∩ cutSet) ∪
      (({a₁', a₂', a₃'} : Finset (Fin m)) ∩ cutSet) ⊆ cutSet :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_inter, hcutSet_card] at hle
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k adj z b₀ hk8 _ hrow hcol hbrace _ hno6 hpf
  -- Relabel A so that z sits at ⟨k - 1, _⟩
  let z₀ : Fin k := ⟨k - 1, by omega⟩
  let sw : Equiv.Perm (Fin k) := Equiv.swap z z₀
  let adj' : Fin k → Fin k → Prop := fun i j => adj (sw i) j
  have hrow' : ∀ i, (univ.filter (fun j => adj' i j)).card = 3 := fun i => hrow (sw i)
  have hcol' : ∀ j, (univ.filter (fun i => adj' i j)).card = 3 := by
    intro j
    have hbij : (univ.filter (fun i => adj' i j)).card = (univ.filter (fun i => adj i j)).card := by
      refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact sw.injective h
      · intro i hi; exact ⟨sw.symm i, mem_filter.mpr ⟨mem_univ _, by simpa [adj'] using (mem_filter.mp hi).2⟩, sw.apply_symm_apply i⟩
    rw [hbij, hcol j]
  have hbrace' : ∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj' i j)).card := by
    intro S hS1 hS2
    have hcard : (S.image sw).card = S.card := Finset.card_image_of_injective S sw.injective
    have heq : univ.filter (fun j => ∃ i ∈ S, adj' i j) =
        univ.filter (fun j => ∃ i ∈ S.image sw, adj i j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image, adj']
      constructor
      · rintro ⟨i, hiS, hij⟩; exact ⟨sw i, ⟨i, hiS, rfl⟩, hij⟩
      · rintro ⟨_, ⟨i, hiS, rfl⟩, hij⟩; exact ⟨i, hiS, hij⟩
    rw [heq]
    have h := hbrace (S.image sw) (by omega) (by omega)
    omega
  have hno6' : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k,
      a₁ ≠ z₀ → a₂ ≠ z₀ → a₃ ≠ z₀ →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj' a₁ b₁ → adj' a₁ b₂ → adj' a₂ b₂ → adj' a₂ b₃ → adj' a₃ b₃ → adj' a₃ b₁ → False := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ha1z ha2z ha3z ha12 ha13 ha23 hb12 hb13 hb23 h11 h12 h22 h23 h33 h31
    have hswz : sw z₀ = z := Equiv.swap_apply_right z z₀
    exact hno6 (sw a₁) (sw a₂) (sw a₃) b₁ b₂ b₃
      (fun h => ha1z (sw.injective (h.trans hswz.symm)))
      (fun h => ha2z (sw.injective (h.trans hswz.symm)))
      (fun h => ha3z (sw.injective (h.trans hswz.symm)))
      (fun h => ha12 (sw.injective h))
      (fun h => ha13 (sw.injective h))
      (fun h => ha23 (sw.injective h))
      hb12 hb13 hb23 h11 h12 h22 h23 h33 h31
  have hsign_z' : ∀ σ₁ σ₂ : Equiv.Perm (Fin k),
      (∀ i, adj' i (σ₁ i)) → (∀ i, adj' i (σ₂ i)) →
      σ₁ z₀ = σ₂ z₀ → Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ hzEq
    obtain ⟨s, hs⟩ := hpf
    let τ₁ : Equiv.Perm (Fin k) := σ₁ * sw⁻¹
    let τ₂ : Equiv.Perm (Fin k) := σ₂ * sw⁻¹
    have hτ₁ : ∀ i, adj i (τ₁ i) := fun i => by
      have h := hσ₁ (sw⁻¹ i)
      simpa [adj', τ₁] using h
    have hτ₂ : ∀ i, adj i (τ₂ i) := fun i => by
      have h := hσ₂ (sw⁻¹ i)
      simpa [adj', τ₂] using h
    have hsw_inv_z : sw⁻¹ z = z₀ := by
      apply sw.injective
      change sw (sw.symm z) = sw z₀
      rw [sw.apply_symm_apply]
      exact (Equiv.swap_apply_right z z₀).symm
    have hτz : τ₁ z = τ₂ z := by
      change σ₁ (sw⁻¹ z) = σ₂ (sw⁻¹ z)
      rw [hsw_inv_z, hzEq]
    have hs₁ := hs τ₁ hτ₁
    have hs₂ := hs τ₂ hτ₂
    rw [hτz] at hs₁
    have hτsign : Equiv.Perm.sign τ₁ = Equiv.Perm.sign τ₂ := by
      have hval : (Equiv.Perm.sign τ₁ : ℤ) = (Equiv.Perm.sign τ₂ : ℤ) := by
        by_cases hb : τ₂ z = b₀ <;> simp only [hb, ↓reduceIte] at hs₁ hs₂ <;> omega
      exact Units.ext hval
    change Equiv.Perm.sign (σ₁ * sw⁻¹) = Equiv.Perm.sign (σ₂ * sw⁻¹) at hτsign
    rw [map_mul, map_mul] at hτsign
    exact mul_right_cancel hτsign
  exact double_sum_contradiction h1 h2 hk8 adj' hrow' hcol' hbrace' hno6' hsign_z'

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H2_R1
