import OMAReductions.R_opg_linial_berge_path_partition_duality_R1
import Mathlib

/-!
# Linial-Berge Path Partition Duality: `k`-Colorable Closure, `|V| = k + 1` Elimination, and `k = 2` vs `k ≥ 3` Split

Refines `opg-linial-berge-path-partition-duality.R1.H2` by proving unconditionally:
1. **Colorability closure**: every digraph admitting a proper `k`-coloring of all vertices
   satisfies path-partition duality via the trivial singleton path partition (`k`-norm `|V|`).
2. **Diagonal elimination (`|V| = k + 1`)**: every loopless non-tournament on `k + 1` vertices
   (`2 ≤ k`) is properly `k`-colorable (assign color `0` to a non-adjacent pair `{u, v}` and
   distinct colors `1, ..., k - 1` to the remaining `k - 1` vertices), hence discharged.
3. **Canonical vertex-set reduction (`V → Fin n`)**: graph-isomorphism transport reduces
   arbitrary finite types `V` to `Fin n` with `k + 2 ≤ n` (hence `4 ≤ n`) and
   `¬ ∃ c : Fin n → Fin k, IsProperOn D Finset.univ c`.

We split the remaining non-`k`-colorable, non-traceable, non-tournament instances into
`H1` (`k = 2`, Berge's 2-partition conjecture for non-bipartite digraphs, `4 ≤ n`) and
`H2` (`3 ≤ k`, `k + 2 ≤ n`).
-/

namespace OMA.R_opg_linial_berge_path_partition_duality_R1_H2_R2

open OMA.S_opg_linial_berge_path_partition_duality

private lemma duality_of_proper_univ {V : Type} [Fintype V] (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (c : V → Fin k) (hc : IsProperOn D Finset.univ c) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c' : V → Fin k), IsProperOn D S c' ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  let n : ℕ := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  refine ⟨n, fun _ => 0, fun j _ => e j, ?_, ?_, Finset.univ, c, hc, ?_⟩
  · intro j
    exact ⟨fun a b _ => Fin.eq_zero a |>.trans (Fin.eq_zero b).symm, fun i => Fin.elim0 i⟩
  · intro v
    refine ⟨⟨e.symm v, 0⟩, by simp, ?_⟩
    rintro ⟨j, i⟩ hji
    have hj : j = e.symm v := by
      have : e j = v := hji
      simpa using congrArg e.symm this
    subst hj
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  · have hmin : min (0 + 1) k = 1 := Nat.min_eq_left hk
    simp [hmin, n]

private lemma proper_k_coloring_of_card_eq_succ {V : Type} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v) {k : ℕ} (hk2 : 2 ≤ k) (hcard : Fintype.card V = k + 1)
    (hnt : ∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) :
    ∃ c : V → Fin k, IsProperOn D Finset.univ c := by
  classical
  obtain ⟨u, v, huv, hnuv, hnvu⟩ := hnt
  let R : Finset V := (Finset.univ : Finset V) \ {u, v}
  have hRcard : R.card = k - 1 := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard, Finset.card_pair huv]
    omega
  have hFcard : Fintype.card R = k - 1 := by simpa [Fintype.card_coe] using hRcard
  let eR : R ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hFcard
  let c : V → Fin k := fun x =>
    if hx : x ∈ R then ⟨(eR ⟨x, hx⟩).val + 1, by have := (eR ⟨x, hx⟩).isLt; omega⟩
    else ⟨0, by omega⟩
  refine ⟨c, ?_⟩
  intro x _ y _ hadj heq
  have hxy : x ≠ y := fun h => hloop x (h ▸ hadj)
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
  · simp only [c, hx, hy, ↓reduceDIte, Fin.mk.injEq] at heq
    have hval : (eR ⟨x, hx⟩).val = (eR ⟨y, hy⟩).val := by omega
    have hsub : (⟨x, hx⟩ : R) = ⟨y, hy⟩ := eR.injective (Fin.ext hval)
    exact hxy (congrArg Subtype.val hsub)
  · simp only [c, hx, hy, ↓reduceDIte, Fin.mk.injEq] at heq
    omega
  · simp only [c, hx, hy, ↓reduceDIte, Fin.mk.injEq] at heq
    omega
  · have hxuv : x = u ∨ x = v := by
      have : x ∈ ({u, v} : Finset V) := by
        by_contra hnot
        exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
      simpa using this
    have hyuv : y = u ∨ y = v := by
      have : y ∈ ({u, v} : Finset V) := by
        by_contra hnot
        exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩)
      simpa using this
    rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
    · exact hxy rfl
    · exact hnuv hadj
    · exact hnvu hadj
    · exact hxy rfl

private lemma transport_duality {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)
    (D : Digraph V) (k : ℕ)
    (hW : ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → W),
      (∀ j, IsDirectedPath (Digraph.mk fun x y => D.Adj (e.symm x) (e.symm y)) (p j)) ∧
      (∀ w, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = w) ∧
      ∃ (S : Finset W) (c : W → Fin k),
        IsProperOn (Digraph.mk fun x y => D.Adj (e.symm x) (e.symm y)) S c ∧
        ∑ j, min (len j + 1) k ≤ S.card) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  classical
  obtain ⟨N, len, p, hp, hcov, S, c, hc, hsum⟩ := hW
  refine ⟨N, len, fun j i => e.symm (p j i), ?_, ?_, S.image e.symm, fun v => c (e v), ?_, ?_⟩
  · intro j
    obtain ⟨hinj, hadj⟩ := hp j
    exact ⟨e.symm.injective.comp hinj, fun i => hadj i⟩
  · intro v
    obtain ⟨x, hx, huniq⟩ := hcov (e v)
    refine ⟨x, ?_, ?_⟩
    · simp [hx]
    · intro y hy
      apply huniq y
      have := congrArg e hy
      simpa using this
  · intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
    simpa using hc u' hu' v' hv' hadj
  · rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hsum

/-- Berge's `k = 2` path-partition conjecture on non-bipartite, loopless, non-traceable,
non-tournament digraphs on `Fin n` with `4 ≤ n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ D : Digraph (Fin n),
    (∀ v, ¬ D.Adj v v) →
    (∃ u v : Fin n, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (p₀ : Fin (m + 1) → Fin n), m + 1 = n → ¬ IsDirectedPath D p₀) →
    (¬ ∃ c : Fin n → Fin 2, IsProperOn D Finset.univ c) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → Fin n),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset (Fin n)) (c : Fin n → Fin 2), IsProperOn D S c ∧
        ∑ j, min (len j + 1) 2 ≤ S.card

/-- Higher-`k` (`3 ≤ k`, `k + 2 ≤ n`) Linial-Berge path-partition duality on non-`k`-colorable,
loopless, non-traceable, non-tournament digraphs on `Fin n`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k + 2 ≤ n → ∀ D : Digraph (Fin n),
    (∀ v, ¬ D.Adj v v) →
    (∃ u v : Fin n, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (p₀ : Fin (m + 1) → Fin n), m + 1 = n → ¬ IsDirectedPath D p₀) →
    (¬ ∃ c : Fin n → Fin k, IsProperOn D Finset.univ c) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → Fin n),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset (Fin n)) (c : Fin n → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card

theorem main :
    H1 → H2 → OMA.R_opg_linial_berge_path_partition_duality_R1.H2 := by
  intro h1 h2 V _ D hloop k hk2 hklt hnt hnoham
  by_cases hcol : ∃ c : V → Fin k, IsProperOn D Finset.univ c
  · obtain ⟨c, hc⟩ := hcol
    exact duality_of_proper_univ D (by omega) c hc
  · have hn_ge : k + 2 ≤ Fintype.card V := by
      by_contra hlt
      have heq : Fintype.card V = k + 1 := by omega
      exact hcol (proper_k_coloring_of_card_eq_succ D hloop hk2 heq hnt)
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let D' : Digraph (Fin n) := ⟨fun x y => D.Adj (e.symm x) (e.symm y)⟩
    have hloop' : ∀ v : Fin n, ¬ D'.Adj v v := fun v => hloop (e.symm v)
    have hnt' : ∃ u v : Fin n, u ≠ v ∧ ¬ D'.Adj u v ∧ ¬ D'.Adj v u := by
      obtain ⟨u, v, huv, h1', h2'⟩ := hnt
      exact ⟨e u, e v, fun h => huv (e.injective h), by simpa [D'] using h1', by simpa [D'] using h2'⟩
    have hnoham' : ∀ (m : ℕ) (p₀ : Fin (m + 1) → Fin n), m + 1 = n → ¬ IsDirectedPath D' p₀ := by
      intro m p₀ hm ⟨hinj, hadj⟩
      exact hnoham m (fun i => e.symm (p₀ i)) hm ⟨e.symm.injective.comp hinj, fun i => hadj i⟩
    have hcol' : ¬ ∃ c : Fin n → Fin k, IsProperOn D' Finset.univ c := by
      rintro ⟨c, hc⟩
      apply hcol
      refine ⟨fun v => c (e v), fun u _ v _ hadj => ?_⟩
      exact hc (e u) (Finset.mem_univ _) (e v) (Finset.mem_univ _) (by simpa [D'] using hadj)
    apply transport_duality e D k
    by_cases hk2eq : k = 2
    · subst hk2eq
      exact h1 n (by omega) D' hloop' hnt' hnoham' hcol'
    · exact h2 n k (by omega) hn_ge D' hloop' hnt' hnoham' hcol'

end OMA.R_opg_linial_berge_path_partition_duality_R1_H2_R2
