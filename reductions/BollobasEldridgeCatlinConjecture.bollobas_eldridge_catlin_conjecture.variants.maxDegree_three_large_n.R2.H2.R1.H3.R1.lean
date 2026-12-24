import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the extremal (stability) case of Csaba-Shokoufandeh-Szemeredi by the number of
pairwise disjoint almost independent quarter-sized sets of the host.

- H1: the host has three disjoint almost independent quarters (almost complete 4-partite host).
- H2: the host has two such sets, but no three (with the constant from H1).
- H3: the host has one such set, but no two (with the constant from H2).

In H2 and H3 the conclusion is only a partial embedding: an independent set `I` of `F`, placed on a
host set `A`, may still be in conflict, provided each `i` in `I` and each `a` in `A` are compatible
with at least half of the other side. The file proves (`hall_completion`), with the marriage
theorem, that each such partial embedding extends to a full embedding.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1

/-- Three disjoint almost independent quarter-sized sets: almost complete 4-partite host. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- Exactly two disjoint almost independent quarter-sized sets; a partial embedding with a dense
bipartite completion problem is enough. -/
def H2 : Prop :=
  ∀ ε₃ : ℝ, 0 < ε₃ → ε₃ ≤ 1 / 8 →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₃ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (¬ ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)) →
      (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      (¬ (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2)) →
      ∃ (I A : Finset (Fin n)) (g : Fin n → Fin n), Function.Injective g ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧
        (∀ u, u ∈ I ↔ g u ∈ A) ∧
        (∀ u v, u ∉ I → v ∉ I → F.Adj u v → H.Adj (g u) (g v)) ∧
        (∀ i ∈ I, A.card ≤ 2 * (A.filter fun a => ∀ u, F.Adj i u → H.Adj a (g u)).card) ∧
        (∀ a ∈ A, A.card ≤ 2 * (I.filter fun i => ∀ u, F.Adj i u → H.Adj a (g u)).card)

/-- Exactly one almost independent quarter-sized set (up to disjointness); a partial embedding with
a dense bipartite completion problem is enough. -/
def H3 : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 / 8 →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₂ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (¬ ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)) →
      (∃ S : Finset (Fin n),
        (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      (¬ (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₂) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₂ * (n : ℝ) ^ 2)) →
      ∃ (I A : Finset (Fin n)) (g : Fin n → Fin n), Function.Injective g ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧
        (∀ u, u ∈ I ↔ g u ∈ A) ∧
        (∀ u v, u ∉ I → v ∉ I → F.Adj u v → H.Adj (g u) (g v)) ∧
        (∀ i ∈ I, A.card ≤ 2 * (A.filter fun a => ∀ u, F.Adj i u → H.Adj a (g u)).card) ∧
        (∀ a ∈ A, A.card ≤ 2 * (I.filter fun i => ∀ u, F.Adj i u → H.Adj a (g u)).card)

/-- A partial embedding whose conflicts all sit on an independent set `I` placed on `A` extends to
an embedding when the compatibility graph between `I` and `A` has minimum degree at least half. -/
theorem hall_completion {n : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj]
    (h : ∃ (I A : Finset (Fin n)) (g : Fin n → Fin n), Function.Injective g ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧
        (∀ u, u ∈ I ↔ g u ∈ A) ∧
        (∀ u v, u ∉ I → v ∉ I → F.Adj u v → H.Adj (g u) (g v)) ∧
        (∀ i ∈ I, A.card ≤ 2 * (A.filter fun a => ∀ u, F.Adj i u → H.Adj a (g u)).card) ∧
        (∀ a ∈ A, A.card ≤ 2 * (I.filter fun i => ∀ u, F.Adj i u → H.Adj a (g u)).card)) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨I, A, g, hg, hI, hIA, hE, h1, h2⟩ := h
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
  have hcard : I.card = A.card := by
    refine Finset.card_bij (fun a _ => g a) (fun a ha => (hIA a).1 ha) (fun a _ b _ hab => hg hab) ?_
    intro b hb
    obtain ⟨a, rfl⟩ := hgb.2 b
    exact ⟨a, (hIA a).2 hb, rfl⟩
  let t : I → Finset (Fin n) := fun i => A.filter fun a => ∀ u, F.Adj i.1 u → H.Adj a (g u)
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    by_cases hs : 2 * s.card ≤ A.card
    · have h3 := h1 i.1 i.2
      have h4 : (t i).card ≤ (s.biUnion t).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem t hi)
      change A.card ≤ 2 * (t i).card at h3
      omega
    · have hsI : s.card ≤ I.card := by
        simpa using Finset.card_le_univ s
      have hsub : A ⊆ s.biUnion t := by
        intro a ha
        have h3 := h2 a ha
        by_contra hna
        have hdis : Disjoint (s.map (Function.Embedding.subtype _))
            (I.filter fun i => ∀ u, F.Adj i u → H.Adj a (g u)) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          apply hna
          exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨ha, (Finset.mem_filter.1 hx2).2⟩⟩
        have hle : (s.map (Function.Embedding.subtype _) ∪
            (I.filter fun i => ∀ u, F.Adj i u → H.Adj a (g u))).card ≤ I.card := by
          apply Finset.card_le_card
          apply Finset.union_subset
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
            exact y.2
          · exact Finset.filter_subset _ _
        rw [Finset.card_union_of_disjoint hdis, Finset.card_map] at hle
        omega
      have := Finset.card_le_card hsub
      omega
  obtain ⟨φ, hφ, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hφA : ∀ i, φ i ∈ A := fun i => (Finset.mem_filter.1 (hφt i)).1
  have hφH : ∀ i : I, ∀ u, F.Adj i.1 u → H.Adj (φ i) (g u) :=
    fun i => (Finset.mem_filter.1 (hφt i)).2
  refine ⟨fun u => if hu : u ∈ I then φ ⟨u, hu⟩ else g u, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp only [hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
    · exact congrArg Subtype.val (hφ huv)
    · exact absurd ((hIA v).2 (huv ▸ hφA ⟨u, hu⟩)) hv
    · exact absurd ((hIA u).2 (huv.symm ▸ hφA ⟨v, hv⟩)) hu
    · exact hg huv
  · intro u v huv
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp only [hu, hv, dif_pos, dif_neg, not_false_eq_true]
    · exact absurd huv (hI u hu v hv)
    · exact hφH ⟨u, hu⟩ v huv
    · exact (hφH ⟨v, hv⟩ u huv.symm).symm
    · exact hE u v hu hv huv

theorem main : H1 → H2 → H3 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨ε₃, h3pos, h3le, n₁, hn₁⟩ := h1
  obtain ⟨ε₂, h2pos, h2le, n₂, hn₂⟩ := h2 ε₃ h3pos h3le
  obtain ⟨ε, hpos, hle, n₃, hn₃⟩ := h3 ε₂ h2pos (h2le.trans h3le)
  refine ⟨ε, hpos, hle.trans (h2le.trans h3le), max n₁ (max n₂ n₃), ?_⟩
  intro n hn F H _ _ c hF hc hceq hH hsp hT hS
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  by_cases hS2 : (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₂) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₂ * (n : ℝ) ^ 2)
  · by_cases hS3 : (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2)
    · exact hn₁ n hn1 F H c hF hc hceq hH hS3
    · exact hall_completion F H (hn₂ n hn2 F H c hF hc hceq hH hsp hT hS2 hS3)
  · exact hall_completion F H (hn₃ n hn3 F H c hF hc hceq hH hsp hT hS hS2)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1
