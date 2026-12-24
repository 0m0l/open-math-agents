import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-
# Reduction of H1 (McCuaig 2000 Cubic Brace Theorem) via Little (1975), RST (1999) & Euler's Formula

Target: `OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1.H1`
(Every det-extremal simple cubic bipartite brace has 7 vertices per part.)

In this reduction we prove completely in Lean:
1. Brace 2-extendability (`exists_perm_through_two_edges`): every pair of disjoint edges in a
   bipartite brace extends to a perfect matching (via Hall's Marriage Theorem).
2. Girth ≥ 6 (`no_four_cycle_of_det_brace`): every det-extremal simple cubic bipartite brace is
   4-cycle-free, since flipping any 4-cycle along an extending perfect matching reverses sign.
3. Lower bound `7 ≤ k` (`seven_le_of_cubic_no4`): the 2-neighborhood of a vertex in a 4-cycle-free
   cubic bipartite graph has at least `1 + 3 * 2 = 7` vertices on its side.
4. Combinatorial Euler's Formula (`four_faces_ge_six_of_planar`, `four_cycle_avoiding_face_of_planar`):
   using a purely finite permutation rotation system `rot` on darts
   `{p : Fin m × Fin m // adj p.1 p.2} × Bool` with face permutation `face d = rot (d.1, !d.2)` and
   Euler characteristic `2 * m + F = E + 2` (zero topology), every combinatorially planar bipartite
   graph with minimum degree ≥ 3 has at least 6 distinct 4-faces; deleting the 4 edges of any facial
   4-cycle leaves at least `6 - 1 - 4 = 1` intact 4-cycle.

This reduces `H1` cleanly to three classic standalone theorems:
- `H1`: Robertson-Seymour-Thomas (1999), Theorem 1.3 (Pfaffian Brace Decomposition): every Pfaffian
  bipartite brace (`4 ≤ k`, minimum degree ≥ 3) either contains a central bipartite subdivision of
  the Heawood graph, or contains a combinatorially planar leaf `B - E(γ)` (covering both planar
  braces via `B = G` and trisums of planar braces via a leaf piece `B` minus its gluing 4-face `γ`).
- `H2`: Robertson-Seymour-Thomas (1999), Theorem 5.1 (Heawood Splitter Theorem, purely structural):
  every bipartite brace with `8 ≤ k` containing a central bipartite subdivision of the Heawood graph
  contains a central bipartite subdivision of `K_{3,3}`.
- `H3`: Little (1975), easy direction: no det-extremal bipartite graph contains a central bipartite
  subdivision of `K_{3,3}` (the 6 perfect matchings induced by `S_3` have sign product `-1`).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Robertson-Seymour-Thomas (1999), Theorem 1.3 (Pfaffian Brace Decomposition): every Pfaffian
bipartite brace with `4 ≤ k` and minimum degree ≥ 3 either contains a central bipartite subdivision
of the Heawood graph, or contains a combinatorially planar bipartite graph `B` (minimum degree ≥ 3)
minus the edges of a facial 4-cycle `γ`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop),
    4 ≤ k →
    (∀ i, 3 ≤ (univ.filter (adj i)).card) →
    (∀ j, 3 ≤ (univ.filter (fun i => adj i j)).card) →
    (∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card) →
    (∃ (w : Fin k → Fin k → ℤ) (s : ℤ), (∀ i j, w i j = 1 ∨ w i j = -1) ∧
      ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) →
        (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin k, w i (σ i)) = s) →
    (∃ (u v : Fin 7 → Fin k) (r : Fin 7 → Fin 7 → ℕ)
      (pA pB : ∀ i j : Fin 7, Fin (r i j) → Fin k) (σ : Equiv.Perm (Fin k)),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, (j = i ∨ j = i + 1 ∨ j = i + 3) →
        (r i j = 0 → adj (u i) (v j)) ∧
        (∀ h : 0 < r i j, adj (u i) (pB i j ⟨0, h⟩) ∧ adj (pA i j ⟨r i j - 1, by omega⟩) (v j)) ∧
        (∀ t, adj (pA i j t) (pB i j t)) ∧
        (∀ (t : ℕ) (ht : t + 1 < r i j), adj (pA i j ⟨t, by omega⟩) (pB i j ⟨t + 1, ht⟩))) ∧
      (∀ i j t, (∀ i', pA i j t ≠ u i') ∧ (∀ j', pB i j t ≠ v j')) ∧
      (∀ i₁ j₁ t₁ i₂ j₂ t₂, (pA i₁ j₁ t₁ = pA i₂ j₂ t₂ ∨ pB i₁ j₁ t₁ = pB i₂ j₂ t₂) →
        i₁ = i₂ ∧ j₁ = j₂ ∧ t₁.1 = t₂.1) ∧
      (∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) →
        adj a (σ a) ∧ (∀ j, σ a ≠ v j) ∧ (∀ i j t, σ a ≠ pB i j t))) ∨
    (∃ (m : ℕ) (adjB : Fin m → Fin m → Prop) (fA fB : Fin m → Fin k)
      (rot face γ : Equiv.Perm ({p : Fin m × Fin m // adjB p.1 p.2} × Bool)),
      (∀ i, 3 ≤ (univ.filter (adjB i)).card) ∧
      (∀ d, (rot d).2 = d.2 ∧ rot d ≠ d ∧ face d = rot (d.1, !d.2)) ∧
      (∀ d, d.2 = false → (rot d).1.1.1 = d.1.1.1) ∧
      (∀ d, d.2 = true → (rot d).1.1.2 = d.1.1.2) ∧
      2 * m + face.cycleFactorsFinset.card = Fintype.card {p : Fin m × Fin m // adjB p.1 p.2} + 2 ∧
      γ ∈ face.cycleFactorsFinset ∧ γ.support.card = 4 ∧
      Function.Injective fA ∧ Function.Injective fB ∧
      (∀ a b, adjB a b → (∀ d ∈ γ.support, d.1.1 ≠ (a, b)) → adj (fA a) (fB b)))

/-- Robertson-Seymour-Thomas (1999), Theorem 5.1 (Heawood Splitter Theorem): every bipartite brace
with at least 8 vertices per part that contains a central bipartite subdivision of the Heawood graph
also contains a central bipartite subdivision of `K_{3,3}`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop),
    8 ≤ k →
    (∀ i, 3 ≤ (univ.filter (adj i)).card) →
    (∀ j, 3 ≤ (univ.filter (fun i => adj i j)).card) →
    (∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card) →
    (∃ (u v : Fin 7 → Fin k) (r : Fin 7 → Fin 7 → ℕ)
      (pA pB : ∀ i j : Fin 7, Fin (r i j) → Fin k) (σ : Equiv.Perm (Fin k)),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, (j = i ∨ j = i + 1 ∨ j = i + 3) →
        (r i j = 0 → adj (u i) (v j)) ∧
        (∀ h : 0 < r i j, adj (u i) (pB i j ⟨0, h⟩) ∧ adj (pA i j ⟨r i j - 1, by omega⟩) (v j)) ∧
        (∀ t, adj (pA i j t) (pB i j t)) ∧
        (∀ (t : ℕ) (ht : t + 1 < r i j), adj (pA i j ⟨t, by omega⟩) (pB i j ⟨t + 1, ht⟩))) ∧
      (∀ i j t, (∀ i', pA i j t ≠ u i') ∧ (∀ j', pB i j t ≠ v j')) ∧
      (∀ i₁ j₁ t₁ i₂ j₂ t₂, (pA i₁ j₁ t₁ = pA i₂ j₂ t₂ ∨ pB i₁ j₁ t₁ = pB i₂ j₂ t₂) →
        i₁ = i₂ ∧ j₁ = j₂ ∧ t₁.1 = t₂.1) ∧
      (∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) →
        adj a (σ a) ∧ (∀ j, σ a ≠ v j) ∧ (∀ i j t, σ a ≠ pB i j t))) →
    ∃ (u v : Fin 3 → Fin k) (r : Fin 3 → Fin 3 → ℕ)
      (pA pB : ∀ i j : Fin 3, Fin (r i j) → Fin k) (σ : Equiv.Perm (Fin k)),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j,
        (r i j = 0 → adj (u i) (v j)) ∧
        (∀ h : 0 < r i j, adj (u i) (pB i j ⟨0, h⟩) ∧ adj (pA i j ⟨r i j - 1, by omega⟩) (v j)) ∧
        (∀ t, adj (pA i j t) (pB i j t)) ∧
        (∀ (t : ℕ) (ht : t + 1 < r i j), adj (pA i j ⟨t, by omega⟩) (pB i j ⟨t + 1, ht⟩))) ∧
      (∀ i j t, (∀ i', pA i j t ≠ u i') ∧ (∀ j', pB i j t ≠ v j')) ∧
      (∀ i₁ j₁ t₁ i₂ j₂ t₂, (pA i₁ j₁ t₁ = pA i₂ j₂ t₂ ∨ pB i₁ j₁ t₁ = pB i₂ j₂ t₂) →
        i₁ = i₂ ∧ j₁ = j₂ ∧ t₁.1 = t₂.1) ∧
      (∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) →
        adj a (σ a) ∧ (∀ j, σ a ≠ v j) ∧ (∀ i j t, σ a ≠ pB i j t))

/-- Little (1975), easy direction: no det-extremal bipartite graph contains a central bipartite
subdivision of `K_{3,3}`. -/
def H3 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop),
    (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) →
    (∃ (u v : Fin 3 → Fin k) (r : Fin 3 → Fin 3 → ℕ)
      (pA pB : ∀ i j : Fin 3, Fin (r i j) → Fin k) (σ : Equiv.Perm (Fin k)),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j,
        (r i j = 0 → adj (u i) (v j)) ∧
        (∀ h : 0 < r i j, adj (u i) (pB i j ⟨0, h⟩) ∧ adj (pA i j ⟨r i j - 1, by omega⟩) (v j)) ∧
        (∀ t, adj (pA i j t) (pB i j t)) ∧
        (∀ (t : ℕ) (ht : t + 1 < r i j), adj (pA i j ⟨t, by omega⟩) (pB i j ⟨t + 1, ht⟩))) ∧
      (∀ i j t, (∀ i', pA i j t ≠ u i') ∧ (∀ j', pB i j t ≠ v j')) ∧
      (∀ i₁ j₁ t₁ i₂ j₂ t₂, (pA i₁ j₁ t₁ = pA i₂ j₂ t₂ ∨ pB i₁ j₁ t₁ = pB i₂ j₂ t₂) →
        i₁ = i₂ ∧ j₁ = j₂ ∧ t₁.1 = t₂.1) ∧
      (∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) →
        adj a (σ a) ∧ (∀ j, σ a ≠ v j) ∧ (∀ i j t, σ a ≠ pB i j t))) →
    False

section Helpers

/- ### 1. Brace 2-extendability, girth ≥ 6, and `7 ≤ k` -/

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

private lemma seven_le_of_cubic_no4 {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hk3 : 3 ≤ k)
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hno4 : ∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False) :
    7 ≤ k := by
  let a₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hNa₀⟩ := Finset.card_eq_three.mp (hrow a₀)
  have hab₁ : adj a₀ b₁ := (mem_filter.mp (by rw [hNa₀]; simp : b₁ ∈ univ.filter (fun j => adj a₀ j))).2
  have hab₂ : adj a₀ b₂ := (mem_filter.mp (by rw [hNa₀]; simp : b₂ ∈ univ.filter (fun j => adj a₀ j))).2
  have hab₃ : adj a₀ b₃ := (mem_filter.mp (by rw [hNa₀]; simp : b₃ ∈ univ.filter (fun j => adj a₀ j))).2
  let P₁ := (univ.filter (fun a => adj a b₁)).erase a₀
  let P₂ := (univ.filter (fun a => adj a b₂)).erase a₀
  let P₃ := (univ.filter (fun a => adj a b₃)).erase a₀
  have hP₁ : P₁.card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₁) := mem_filter.mpr ⟨mem_univ _, hab₁⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₁]
  have hP₂ : P₂.card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₂) := mem_filter.mpr ⟨mem_univ _, hab₂⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₂]
  have hP₃ : P₃.card = 2 := by
    have hmem : a₀ ∈ univ.filter (fun a => adj a b₃) := mem_filter.mpr ⟨mem_univ _, hab₃⟩
    rw [Finset.card_erase_of_mem hmem, hcol b₃]
  have hdisj : ∀ x y : Fin k, x ≠ y → adj a₀ x → adj a₀ y →
      Disjoint ((univ.filter (fun a => adj a x)).erase a₀)
               ((univ.filter (fun a => adj a y)).erase a₀) := by
    intro x y hxy hax hay
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hno4 a₀ a x y (ne_of_mem_erase ha₁).symm hxy hax hay
      (mem_filter.mp (mem_of_mem_erase ha₁)).2 (mem_filter.mp (mem_of_mem_erase ha₂)).2
  have hd12 : Disjoint P₁ P₂ := hdisj b₁ b₂ hb12 hab₁ hab₂
  have hd13 : Disjoint P₁ P₃ := hdisj b₁ b₃ hb13 hab₁ hab₃
  have hd23 : Disjoint P₂ P₃ := hdisj b₂ b₃ hb23 hab₂ hab₃
  have ha₀P : a₀ ∉ P₁ ∪ P₂ ∪ P₃ := by simp [P₁, P₂, P₃]
  have hcard : (insert a₀ (P₁ ∪ P₂ ∪ P₃)).card = 7 := by
    rw [Finset.card_insert_of_notMem ha₀P,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hP₁, hP₂, hP₃]
  have hle := Finset.card_le_univ (insert a₀ (P₁ ∪ P₂ ∪ P₃))
  rw [hcard, Fintype.card_fin] at hle
  exact hle

/- ### 2. Combinatorial Euler's Formula for bipartite rotation systems -/

private lemma card_edges_ge_three_mul {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hdeg : ∀ i, 3 ≤ (univ.filter (adj i)).card) :
    3 * m ≤ Fintype.card {p : Fin m × Fin m // adj p.1 p.2} := by
  have hcard : Fintype.card {p : Fin m × Fin m // adj p.1 p.2} =
      ∑ i : Fin m, (univ.filter (adj i)).card := by
    rw [Fintype.card_subtype]
    let mkRow : Fin m → (Fin m ↪ Fin m × Fin m) :=
      fun i => ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
    have hprod : (univ : Finset (Fin m × Fin m)).filter (fun p => adj p.1 p.2) =
        (univ : Finset (Fin m)).biUnion (fun i => (univ.filter (adj i)).map (mkRow i)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
      constructor
      · intro hij; exact ⟨i, j, hij, rfl⟩
      · rintro ⟨i', j', hij', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hij'
    rw [hprod, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => Finset.card_map _
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨j₁, _, rfl⟩ := mem_map.mp h1
      obtain ⟨j₂, _, heq⟩ := mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard]
  calc
    3 * m = ∑ _i : Fin m, 3 := by simp [mul_comm]
    _ ≤ ∑ i : Fin m, (univ.filter (adj i)).card := Finset.sum_le_sum fun i _ => hdeg i

private lemma face_cycle_properties {m : ℕ} {adj : Fin m → Fin m → Prop}
    (rot face : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool))
    (hrot : ∀ d, (rot d).2 = d.2 ∧ rot d ≠ d ∧ face d = rot (d.1, !d.2))
    (hrot_F : ∀ d, d.2 = false → (rot d).1.1.1 = d.1.1.1)
    (hrot_T : ∀ d, d.2 = true → (rot d).1.1.2 = d.1.1.2) :
    (∀ γ ∈ face.cycleFactorsFinset, Even γ.support.card ∧ 4 ≤ γ.support.card) ∧
    (∀ γ ∈ face.cycleFactorsFinset, γ.support.card = 4 →
      ∃ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
        adj a₁ b₁ ∧ adj a₁ b₂ ∧ adj a₂ b₁ ∧ adj a₂ b₂ ∧
        (∃ d ∈ γ.support, d.1.1 = (a₁, b₁)) ∧
        (∃ d ∈ γ.support, d.1.1 = (a₂, b₁)) ∧
        (∃ d ∈ γ.support, d.1.1 = (a₂, b₂)) ∧
        (∃ d ∈ γ.support, d.1.1 = (a₁, b₂))) := by
  have hface_flip : ∀ d, (face d).2 = !d.2 := fun d => by
    rw [(hrot d).2.2, (hrot (d.1, !d.2)).1]
  have hstep_F : ∀ d, d.2 = false →
      (face d).2 = true ∧ (face d).1.1.2 = d.1.1.2 ∧ (face d).1.1.1 ≠ d.1.1.1 := by
    intro d hd
    have hside : (face d).2 = true := by rw [hface_flip d, hd]; rfl
    have hcol : (face d).1.1.2 = d.1.1.2 := by
      rw [(hrot d).2.2]
      exact hrot_T (d.1, !d.2) (by simp [hd])
    have hne : (face d).1.1.1 ≠ d.1.1.1 := by
      intro heq
      apply (hrot (d.1, !d.2)).2.1
      rw [← (hrot d).2.2]
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext heq hcol
      · simp [hside, hd]
    exact ⟨hside, hcol, hne⟩
  have hstep_T : ∀ d, d.2 = true →
      (face d).2 = false ∧ (face d).1.1.1 = d.1.1.1 ∧ (face d).1.1.2 ≠ d.1.1.2 := by
    intro d hd
    have hside : (face d).2 = false := by rw [hface_flip d, hd]; rfl
    have hrow : (face d).1.1.1 = d.1.1.1 := by
      rw [(hrot d).2.2]
      exact hrot_F (d.1, !d.2) (by simp [hd])
    have hne : (face d).1.1.2 ≠ d.1.1.2 := by
      intro heq
      apply (hrot (d.1, !d.2)).2.1
      rw [← (hrot d).2.2]
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext hrow heq
      · simp [hside, hd]
    exact ⟨hside, hrow, hne⟩
  have hγ_pow : ∀ (γ : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool)),
      (∀ d ∈ γ.support, γ d = face d) →
      ∀ (d : {p : Fin m × Fin m // adj p.1 p.2} × Bool), d ∈ γ.support →
        ∀ n : ℕ, (γ ^ n) d ∈ γ.support ∧ (γ ^ n) d = (face ^ n) d := by
    intro γ hagree d hd n
    induction n with
    | zero => exact ⟨hd, rfl⟩
    | succ n ih =>
      have hmem : γ ((γ ^ n) d) ∈ γ.support := by
        rw [Equiv.Perm.mem_support]
        intro h
        exact (Equiv.Perm.mem_support.mp ih.1) (γ.injective h)
      refine ⟨by rwa [pow_succ', Equiv.Perm.mul_apply], ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hagree _ ih.1, ih.2]
  have hface_pow_flip : ∀ (d : {p : Fin m × Fin m // adj p.1 p.2} × Bool) (n : ℕ),
      ((face ^ n) d).2 = if n % 2 = 0 then d.2 else !d.2 := by
    intro d n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hface_flip, ih]
      by_cases h : n % 2 = 0
      · have h' : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (n + 1) % 2 = 0 := by omega
        cases d.2 <;> simp [h, h']
  constructor
  · intro γ hγ
    obtain ⟨hcyc, hagree⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp hγ
    have hord_eq : orderOf γ = γ.support.card := Equiv.Perm.IsCycle.orderOf hcyc
    have ⟨d_any, hd_ne, _⟩ := hcyc
    have hd_any : d_any ∈ γ.support := Equiv.Perm.mem_support.mpr hd_ne
    have hpow_self : (γ ^ γ.support.card) d_any = d_any := by
      have hord : γ ^ γ.support.card = 1 := by
        rw [← hord_eq]
        exact pow_orderOf_eq_one γ
      rw [hord]; rfl
    have heven : Even γ.support.card := by
      have h2 := (hγ_pow γ hagree d_any hd_any γ.support.card).2
      rw [hpow_self] at h2
      have hfl := hface_pow_flip d_any γ.support.card
      rw [← h2] at hfl
      by_cases hmod : γ.support.card % 2 = 0
      · exact Nat.even_iff.mpr hmod
      · simp only [hmod, ↓reduceIte] at hfl
        cases hb : d_any.2 <;> simp [hb] at hfl
    have hpos : 0 < γ.support.card := Finset.card_pos.mpr ⟨d_any, hd_any⟩
    have hexF : ∃ d₀ ∈ γ.support, d₀.2 = false := by
      cases hb : d_any.2
      · exact ⟨d_any, hd_any, hb⟩
      · have h1 := hγ_pow γ hagree d_any hd_any 1
        refine ⟨γ d_any, by simpa using h1.1, ?_⟩
        rw [hagree d_any hd_any, hface_flip, hb]
        rfl
    obtain ⟨d₀, hd₀, hd₀F⟩ := hexF
    have hne2 : γ.support.card ≠ 2 := by
      intro hc2
      have hord : γ ^ 2 = 1 := by
        rw [← hc2, ← hord_eq]
        exact pow_orderOf_eq_one γ
      have h2 := (hγ_pow γ hagree d₀ hd₀ 2).2
      rw [hord] at h2
      have h0 : d₀ = face (face d₀) := by
        simpa [pow_two, Equiv.Perm.mul_apply] using h2
      have hs1 := hstep_F d₀ hd₀F
      have hs2 := hstep_T (face d₀) hs1.1
      have h1eq : (face (face d₀)).1.1.1 = d₀.1.1.1 := congrArg (fun d => d.1.1.1) h0.symm
      rw [hs2.2.1] at h1eq
      exact hs1.2.2 h1eq
    obtain ⟨r, hr⟩ := heven
    exact ⟨⟨r, hr⟩, by omega⟩
  · intro γ hγ hc4
    obtain ⟨hcyc, hagree⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp hγ
    have hord_eq : orderOf γ = γ.support.card := Equiv.Perm.IsCycle.orderOf hcyc
    have ⟨d_any, hd_ne, _⟩ := hcyc
    have hd_any : d_any ∈ γ.support := Equiv.Perm.mem_support.mpr hd_ne
    have hexF : ∃ d₀ ∈ γ.support, d₀.2 = false := by
      cases hb : d_any.2
      · exact ⟨d_any, hd_any, hb⟩
      · have h1 := hγ_pow γ hagree d_any hd_any 1
        refine ⟨γ d_any, by simpa using h1.1, ?_⟩
        rw [hagree d_any hd_any, hface_flip, hb]
        rfl
    obtain ⟨d₀, hd₀, hd₀F⟩ := hexF
    let d₁ := face d₀
    let d₂ := face d₁
    let d₃ := face d₂
    let d₄ := face d₃
    have hf1 : (face ^ 1) d₀ = d₁ := by rw [pow_one]
    have hf2 : (face ^ 2) d₀ = d₂ := by rw [pow_two, Equiv.Perm.mul_apply]
    have hf3 : (face ^ 3) d₀ = d₃ := by rw [pow_succ', Equiv.Perm.mul_apply, hf2]
    have hf4 : (face ^ 4) d₀ = d₄ := by rw [pow_succ', Equiv.Perm.mul_apply, hf3]
    have hd₁_mem : d₁ ∈ γ.support := by
      have h := hγ_pow γ hagree d₀ hd₀ 1
      rw [← hf1, ← h.2]; exact h.1
    have hd₂_mem : d₂ ∈ γ.support := by
      have h := hγ_pow γ hagree d₀ hd₀ 2
      rw [← hf2, ← h.2]; exact h.1
    have hd₃_mem : d₃ ∈ γ.support := by
      have h := hγ_pow γ hagree d₀ hd₀ 3
      rw [← hf3, ← h.2]; exact h.1
    have hd₄_eq : d₄ = d₀ := by
      have hord : γ ^ 4 = 1 := by
        rw [← hc4, ← hord_eq]
        exact pow_orderOf_eq_one γ
      have h := (hγ_pow γ hagree d₀ hd₀ 4).2
      rw [hord, hf4] at h
      exact h.symm
    have hs1 := hstep_F d₀ hd₀F
    have hs2 := hstep_T d₁ hs1.1
    have hs3 := hstep_F d₂ hs2.1
    have hs4 := hstep_T d₃ hs3.1
    let a₁ := d₀.1.1.1
    let b₁ := d₀.1.1.2
    let a₂ := d₁.1.1.1
    let b₂ := d₂.1.1.2
    have ha12 : a₁ ≠ a₂ := hs1.2.2.symm
    have hb12 : b₁ ≠ b₂ := by
      change d₀.1.1.2 ≠ d₂.1.1.2
      rw [← hs1.2.1]
      exact hs2.2.2.symm
    have h11 : adj a₁ b₁ := d₀.1.2
    have h21 : adj a₂ b₁ := by
      have h := d₁.1.2
      rwa [hs1.2.1] at h
    have h22 : adj a₂ b₂ := by
      have h := d₂.1.2
      rwa [hs2.2.1] at h
    have ha3_eq : d₃.1.1.1 = a₁ := by
      have h := congrArg (fun d => d.1.1.1) hd₄_eq
      exact hs4.2.1.symm.trans h
    have h12 : adj a₁ b₂ := by
      have h := d₃.1.2
      rw [ha3_eq, hs3.2.1] at h
      exact h
    refine ⟨a₁, a₂, b₁, b₂, ha12, hb12, h11, h12, h21, h22,
      ⟨d₀, hd₀, Prod.ext rfl rfl⟩,
      ⟨d₁, hd₁_mem, Prod.ext rfl hs1.2.1⟩,
      ⟨d₂, hd₂_mem, Prod.ext hs2.2.1 rfl⟩,
      ⟨d₃, hd₃_mem, Prod.ext ha3_eq hs3.2.1⟩⟩

private lemma four_faces_ge_six_of_planar {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hdeg : ∀ i, 3 ≤ (univ.filter (adj i)).card)
    (rot face : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool))
    (hrot : ∀ d, (rot d).2 = d.2 ∧ rot d ≠ d ∧ face d = rot (d.1, !d.2))
    (hrot_F : ∀ d, d.2 = false → (rot d).1.1.1 = d.1.1.1)
    (hrot_T : ∀ d, d.2 = true → (rot d).1.1.2 = d.1.1.2)
    (heuler : 2 * m + face.cycleFactorsFinset.card =
      Fintype.card {p : Fin m × Fin m // adj p.1 p.2} + 2) :
    6 ≤ (face.cycleFactorsFinset.filter (fun γ => γ.support.card = 4)).card := by
  have hprops := (face_cycle_properties rot face hrot hrot_F hrot_T).1
  let F := face.cycleFactorsFinset
  let F4 := F.filter (fun γ => γ.support.card = 4)
  let F6 := F.filter (fun γ => 6 ≤ γ.support.card)
  have hu : F4 ∪ F6 = F := by
    ext γ
    simp only [F4, F6, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hγ
      obtain ⟨⟨r, hr⟩, hge4⟩ := hprops γ hγ
      by_cases h4 : γ.support.card = 4
      · exact Or.inl ⟨hγ, h4⟩
      · exact Or.inr ⟨hγ, by omega⟩
  have hd : Disjoint F4 F6 := Finset.disjoint_left.mpr fun γ h1 h2 => by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hF_split : F.card = F4.card + F6.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hsum_ge : 4 * F4.card + 6 * F6.card ≤ ∑ γ ∈ F, γ.support.card := by
    rw [← hu, Finset.sum_union hd]
    have h1 : 4 * F4.card ≤ ∑ γ ∈ F4, γ.support.card := by
      calc 4 * F4.card = ∑ _γ ∈ F4, 4 := by simp [mul_comm]
        _ ≤ ∑ γ ∈ F4, γ.support.card := Finset.sum_le_sum fun γ hγ => by
            have := (mem_filter.mp hγ).2; omega
    have h2 : 6 * F6.card ≤ ∑ γ ∈ F6, γ.support.card := by
      calc 6 * F6.card = ∑ _γ ∈ F6, 6 := by simp [mul_comm]
        _ ≤ ∑ γ ∈ F6, γ.support.card := Finset.sum_le_sum fun γ hγ => (mem_filter.mp hγ).2
    omega
  have hsum_le : ∑ γ ∈ F, γ.support.card ≤ 2 * Fintype.card {p : Fin m × Fin m // adj p.1 p.2} := by
    have hdisj : (↑F : Set (Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool))).PairwiseDisjoint
        Equiv.Perm.support := by
      intro γ₁ hγ₁ γ₂ hγ₂ hne
      have hd' := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint face hγ₁ hγ₂ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        (hd' x).elim (Equiv.Perm.mem_support.mp h1) (Equiv.Perm.mem_support.mp h2)
    have hbi := Finset.card_biUnion hdisj
    rw [← hbi]
    have hle := Finset.card_le_univ (F.biUnion Equiv.Perm.support)
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at hle
    exact hle
  have hE := card_edges_ge_three_mul hdeg
  change 2 * m + F.card = Fintype.card {p : Fin m × Fin m // adj p.1 p.2} + 2 at heuler
  change 6 ≤ F4.card
  omega

private lemma four_cycle_avoiding_face_of_planar {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hdeg : ∀ i, 3 ≤ (univ.filter (adj i)).card)
    (rot face : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool))
    (hrot : ∀ d, (rot d).2 = d.2 ∧ rot d ≠ d ∧ face d = rot (d.1, !d.2))
    (hrot_F : ∀ d, d.2 = false → (rot d).1.1.1 = d.1.1.1)
    (hrot_T : ∀ d, d.2 = true → (rot d).1.1.2 = d.1.1.2)
    (heuler : 2 * m + face.cycleFactorsFinset.card =
      Fintype.card {p : Fin m × Fin m // adj p.1 p.2} + 2)
    (γC : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool))
    (hγC_mem : γC ∈ face.cycleFactorsFinset)
    (hγC_card : γC.support.card = 4) :
    ∃ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      adj a₁ b₁ ∧ adj a₁ b₂ ∧ adj a₂ b₁ ∧ adj a₂ b₂ ∧
      (∀ d ∈ γC.support, d.1.1 ≠ (a₁, b₁)) ∧
      (∀ d ∈ γC.support, d.1.1 ≠ (a₁, b₂)) ∧
      (∀ d ∈ γC.support, d.1.1 ≠ (a₂, b₁)) ∧
      (∀ d ∈ γC.support, d.1.1 ≠ (a₂, b₂)) := by
  let rev : {p : Fin m × Fin m // adj p.1 p.2} × Bool →
      {p : Fin m × Fin m // adj p.1 p.2} × Bool := fun d => (d.1, !d.2)
  have hrev_inj : Function.Injective rev := by
    intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
    obtain ⟨he, hb⟩ := Prod.mk.inj h
    cases b₁ <;> cases b₂ <;> simp_all
  let F4 := face.cycleFactorsFinset.filter (fun γ => γ.support.card = 4)
  have h6 : 6 ≤ F4.card := four_faces_ge_six_of_planar hdeg rot face hrot hrot_F hrot_T heuler
  let F4' := F4.erase γC
  have hF4'_card : 5 ≤ F4'.card := by
    have hmem : γC ∈ F4 := mem_filter.mpr ⟨hγC_mem, hγC_card⟩
    have her := Finset.card_erase_of_mem hmem
    change F4'.card = F4.card - 1 at her
    omega
  let revSet := γC.support.image rev
  have hrev_card : revSet.card = 4 := by
    rw [Finset.card_image_of_injective _ hrev_inj, hγC_card]
  have hex_good : ∃ γ' ∈ F4', Disjoint γ'.support revSet := by
    by_contra hall
    push Not at hall
    have hhit : ∀ γ' ∈ F4', ∃ d ∈ revSet, d ∈ γ'.support := by
      intro γ' hγ'
      have hnd := hall γ' hγ'
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨d, hd1, hd2⟩ := hnd
      exact ⟨d, hd2, hd1⟩
    let pick : Equiv.Perm ({p : Fin m × Fin m // adj p.1 p.2} × Bool) →
        {p : Fin m × Fin m // adj p.1 p.2} × Bool := fun γ' =>
      if h : γ' ∈ F4' then Classical.choose (hhit γ' h)
      else Classical.choose (Finset.card_pos.mp (by omega : 0 < revSet.card))
    have hmaps : Set.MapsTo pick (F4' : Set _) (revSet : Set _) := by
      intro γ' hγ'
      have hγ'' : γ' ∈ F4' := hγ'
      simp only [pick, hγ'', ↓reduceDIte]
      exact (Classical.choose_spec (hhit γ' hγ'')).1
    have hinj : Set.InjOn pick (F4' : Set _) := by
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h1 : γ₁ ∈ F4' := hγ₁
      have h2 : γ₂ ∈ F4' := hγ₂
      by_contra hne
      have hd1 : pick γ₁ ∈ γ₁.support := by
        simp only [pick, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hhit γ₁ h1)).2
      have hd2 : pick γ₂ ∈ γ₂.support := by
        simp only [pick, h2, ↓reduceDIte]
        exact (Classical.choose_spec (hhit γ₂ h2)).2
      rw [← heq] at hd2
      have hd' := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint face
        (mem_filter.mp (mem_of_mem_erase h1)).1
        (mem_filter.mp (mem_of_mem_erase h2)).1 hne
      exact (hd' (pick γ₁)).elim (Equiv.Perm.mem_support.mp hd1) (Equiv.Perm.mem_support.mp hd2)
    have hle := Finset.card_le_card_of_injOn pick hmaps hinj
    omega
  obtain ⟨γ', hγ'mem, hdisj_rev⟩ := hex_good
  have hγ'ne : γ' ≠ γC := ne_of_mem_erase hγ'mem
  obtain ⟨hγ'F, hγ'4⟩ := mem_filter.mp (mem_of_mem_erase hγ'mem)
  have hdisj_same : Disjoint γ'.support γC.support := by
    have hd' := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint face hγ'F hγC_mem hγ'ne
    exact Finset.disjoint_left.mpr fun x h1 h2 =>
      (hd' x).elim (Equiv.Perm.mem_support.mp h1) (Equiv.Perm.mem_support.mp h2)
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h11, h12, h21, h22, hd11, hd21, hd22, hd12⟩ :=
    (face_cycle_properties rot face hrot hrot_F hrot_T).2 γ' hγ'F hγ'4
  have havoid : ∀ p : Fin m × Fin m, (∃ d ∈ γ'.support, d.1.1 = p) →
      ∀ d ∈ γC.support, d.1.1 ≠ p := by
    rintro p ⟨d', hd'supp, rfl⟩ d hdC heq
    have hsub : d'.1 = d.1 := Subtype.ext heq.symm
    cases hb' : d'.2 <;> cases hbC : d.2
    · have hdeq : d' = d := Prod.ext hsub (hb'.trans hbC.symm)
      exact Finset.disjoint_left.mp hdisj_same hd'supp (hdeq ▸ hdC)
    · have hdeq : d' = rev d := Prod.ext hsub (by simp [rev, hb', hbC])
      exact Finset.disjoint_left.mp hdisj_rev hd'supp (hdeq ▸ mem_image.mpr ⟨d, hdC, rfl⟩)
    · have hdeq : d' = rev d := Prod.ext hsub (by simp [rev, hb', hbC])
      exact Finset.disjoint_left.mp hdisj_rev hd'supp (hdeq ▸ mem_image.mpr ⟨d, hdC, rfl⟩)
    · have hdeq : d' = d := Prod.ext hsub (hb'.trans hbC.symm)
      exact Finset.disjoint_left.mp hdisj_same hd'supp (hdeq ▸ hdC)
  exact ⟨a₁, a₂, b₁, b₂, ha, hb, h11, h12, h21, h22,
    havoid (a₁, b₁) hd11, havoid (a₁, b₂) hd12, havoid (a₂, b₁) hd21, havoid (a₂, b₂) hd22⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 k adj hk3 hrow hcol hbrace hdet
  have hno4 := no_four_cycle_of_det_brace hbrace hdet
  have hk7 : 7 ≤ k := seven_le_of_cubic_no4 hk3 hrow hcol hno4
  by_contra hk_ne7
  have hk8 : 8 ≤ k := by omega
  have hrow3 : ∀ i, 3 ≤ (univ.filter (adj i)).card := fun i => by rw [hrow i]
  have hcol3 : ∀ j, 3 ≤ (univ.filter (fun i => adj i j)).card := fun j => by rw [hcol j]
  have hpf : ∃ (w : Fin k → Fin k → ℤ) (s : ℤ), (∀ i j, w i j = 1 ∨ w i j = -1) ∧
      ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) →
        (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin k, w i (σ i)) = s := by
    obtain ⟨s, hs⟩ := hdet
    refine ⟨fun _ _ => 1, s, fun _ _ => Or.inl rfl, fun σ hσ => ?_⟩
    simpa using hs σ hσ
  rcases h1 k adj (by omega) hrow3 hcol3 hbrace hpf with
    hheawood | ⟨m, adjB, fA, fB, rot, face, γC, hdegB, hrot, hF, hT, heuler, hγCmem, hγC4, hfA, hfB, hmap⟩
  · exact h3 k adj hdet (h2 k adj hk8 hrow3 hcol3 hbrace hheawood)
  · obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h11, h12, h21, h22, hn11, hn12, hn21, hn22⟩ :=
      four_cycle_avoiding_face_of_planar hdegB rot face hrot hF hT heuler γC hγCmem hγC4
    exact hno4 (fA a₁) (fA a₂) (fB b₁) (fB b₂)
      (fun h => ha (hfA h)) (fun h => hb (hfB h))
      (hmap a₁ b₁ h11 hn11) (hmap a₁ b₂ h12 hn12)
      (hmap a₂ b₁ h21 hn21) (hmap a₂ b₂ h22 hn22)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1
