import OMAReductions.R_Erdos128_erdos_128_R4_H2_R1
import Mathlib

/-!
# Reduction Erdos128.erdos_128.R4.H2.R1.H1.R1 of step Erdos128.erdos_128.R4.H2.R1.H1

Reduces the 3-colorable `R4.H2` leaf (`OMA.R_Erdos128_erdos_128_R4_H2_R1.H1`) by
discharging BOTH:
1. All low-density 3-colorable graphs (`10 * e(G) ≤ n²`, via `FiveColorableSparseHalf`), and
2. All equal-class `k`-regular 3-colorable graphs (`|A| = |B| = |C| = k ∧ ∀ v, deg(v) = k`,
   via `BalancedTripartite`),

splitting the surviving high-density (`n² < 10 * e(G)`) 3-colorable counterexamples into:
- `H1`: Equal-class non-regular (`∃ col : G.Coloring (Fin 3), |C₀| = |C₁| = |C₂|` and `∃ v, 3 * deg(v) ≠ n`),
- `H2`: Unequal-class (`∀ col : G.Coloring (Fin 3), ¬ (|C₀| = |C₁| ∧ |C₁| = |C₂|)`),
both retaining the `e > n²/10`, donor-degree, and tight-extension invariants.
-/

namespace OMA.R_Erdos128_erdos_128_R4_H2_R1_H1_R1

open Finset BigOperators
open scoped Classical

/-- **H1 (Equal-Class Non-Regular High-Density 3-Colorable `R4.H2`):** -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → Even (Fintype.card V) →
    (∀ R : Finset V, #R < Fintype.card V → ∃ S ⊆ R, 2 * #S + 1 ≥ #R ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ #R ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * #I + 2 * Fintype.card V < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    (∀ m r, Fintype.card V = 2 * m → r < m → ∀ H T : Finset V, #H = m + r → T ⊆ H → #T = 2 * r →
      ∃ U ⊆ T, #U = r ∧ 50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 ∧
        (∑ u ∈ U, #(H.filter (G.Adj u))) + (Fintype.card V ^ 2 / 50 + 1) ≤
          (G.induce (H : Set V)).edgeSet.ncard + 4 * r ^ 2 / 50) →
    (∀ k l m, 1 ≤ l → k + 1 ≤ Fintype.card V → ∀ W : Finset V, #W + 1 = k →
      (∀ T : Finset V, #T = k → m ≤ (G.induce (T : Set V)).edgeSet.ncard) →
      (∀ T : Finset V, #T = k → (G.induce (T : Set V)).edgeSet.ncard = m → ∀ u ∈ T, l ≤ #(T.filter (G.Adj u))) →
      (G.induce (W : Set V)).edgeSet.ncard + l = m →
      (Fintype.card V - k + 1) * l + (Fintype.card V - k - 1) ≤ ∑ p ∈ univ \ W, #(W.filter (G.Adj p))) →
    (∃ col : G.Coloring (Fin 3),
      #(univ.filter fun v => col v = 0) = #(univ.filter fun v => col v = 1) ∧
      #(univ.filter fun v => col v = 1) = #(univ.filter fun v => col v = 2)) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≠ Fintype.card V) →
    False

/-- **H2 (Unequal-Class High-Density 3-Colorable `R4.H2`):** -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → Even (Fintype.card V) →
    (∀ R : Finset V, #R < Fintype.card V → ∃ S ⊆ R, 2 * #S + 1 ≥ #R ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ #R ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * #I + 2 * Fintype.card V < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    (∀ m r, Fintype.card V = 2 * m → r < m → ∀ H T : Finset V, #H = m + r → T ⊆ H → #T = 2 * r →
      ∃ U ⊆ T, #U = r ∧ 50 * (G.induce (U : Set V)).edgeSet.ncard ≤ 4 * r ^ 2 ∧
        (∑ u ∈ U, #(H.filter (G.Adj u))) + (Fintype.card V ^ 2 / 50 + 1) ≤
          (G.induce (H : Set V)).edgeSet.ncard + 4 * r ^ 2 / 50) →
    (∀ k l m, 1 ≤ l → k + 1 ≤ Fintype.card V → ∀ W : Finset V, #W + 1 = k →
      (∀ T : Finset V, #T = k → m ≤ (G.induce (T : Set V)).edgeSet.ncard) →
      (∀ T : Finset V, #T = k → (G.induce (T : Set V)).edgeSet.ncard = m → ∀ u ∈ T, l ≤ #(T.filter (G.Adj u))) →
      (G.induce (W : Set V)).edgeSet.ncard + l = m →
      (Fintype.card V - k + 1) * l + (Fintype.card V - k - 1) ≤ ∑ p ∈ univ \ W, #(W.filter (G.Adj p))) →
    G.Colorable 3 →
    (∀ col : G.Coloring (Fin 3),
      ¬ (#(univ.filter fun v => col v = 0) = #(univ.filter fun v => col v = 1) ∧
        #(univ.filter fun v => col v = 1) = #(univ.filter fun v => col v = 2))) →
    False


/-
# Five-Colorable Sparse Halves & Pentagon Extension for Erdős Problem 128

Clean, self-contained, **zero-interval-box**, **zero-`sorry`** Lean 4 formalization of
OAI Astra Worker 3's theorem (`#7579797141`), extended to **arbitrary (even or odd) `n`**
and strengthened with a **3-line closed-form Cell 4 proof** (which also closes the
`a₁ = a₂` zero-weight boundary face in the original Cell 4 table):

1. **`five_colorable_sparse_half`**: Every finite graph `G` (even with triangles!) admitting
   a proper 5-coloring has a subset `S` of size `⌊n/2⌋` with `5 * e(G[S]) ≤ e(G)`.
2. **`low_density_chromatic_ge_six`**: Every graph `G` with `10 * e(G) ≤ n²` that admits
   a proper 5-coloring satisfies `∃ S, 2 * |S| + 1 ≥ n ∧ 50 * e(G[S]) ≤ n²`. Hence every
   counterexample to Erdős 128 with `e(G) ≤ n²/10` has `χ(G) ≥ 6`.
3. **`pentagon_extension_sparse_half`**: For any triangle-free graph `G` containing a
   pentagon `v : Fin 5 → V`, letting `U = {u | ∀ i, ¬ G.Adj u (v i)}` and `b` = number of
   edges of `G` with at least one endpoint in `U`, there exists `S` of size `⌊n/2⌋` with
   `25 * e(G[S]) ≤ 5 * e(G) + 4 * b`.
4. **`pentagon_extension_erdos128`**: Consequently, if `10 * e(G) + 8 * b ≤ n²`, then
   `∃ S, 2 * |S| + 1 ≥ n ∧ 50 * e(G[S]) ≤ n²`.
-/

namespace Erdos128FiveColorable

open Finset SimpleGraph
open scoped Classical

/-
## Part 1: Self-Contained Exact Fractional Rounding (`L1`) for Arbitrary Graphs & Sizes
-/

private lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma shift_quad_rat_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℚ) {u w : V} (huw : u ≠ w) {δ : ℚ} (hδ : 0 ≤ δ)
    (hs : (∑ x : V, if G.Adj u x then p x else 0) ≤ ∑ x : V, if G.Adj w x then p x else 0) :
    let p' : V → ℚ := fun x => if x = u then p u + δ else if x = w then p w - δ else p x
    (∑ x : V, ∑ y : V, if G.Adj x y then p' x * p' y else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then p x * p y else 0 := by
  intro p'
  let d : V → ℚ := fun x => if x = u then δ else if x = w then -δ else 0
  have hp' : ∀ x : V, p' x = p x + d x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [p', d]
    · by_cases hxw : x = w
      · subst hxw; simp [p', d, hxu]; ring
      · simp [p', d, hxu, hxw]
  have hQ : (∑ x : V, ∑ y : V, if G.Adj x y then p' x * p' y else 0) -
      (∑ x : V, ∑ y : V, if G.Adj x y then p x * p y else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then p x * d y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then d x * d y else 0) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases hxy : G.Adj x y
    · simp only [hxy, if_true, hp' x, hp' y]; ring
    · simp [hxy]
  have hsym : (∑ x : V, ∑ y : V, if G.Adj x y then p x * d y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases h : G.Adj y x
    · have h' : G.Adj x y := h.symm
      simp only [h, h', if_true]; ring
    · have h' : ¬ G.Adj x y := fun hxy => h hxy.symm
      simp [h, h']
  have hsum_d : ∀ f : V → ℚ, ∑ x : V, d x * f x = δ * (f u - f w) := by
    intro f
    have hsub : ∀ x : V, d x * f x = (if x = u then δ * f u else 0) +
        (if x = w then -δ * f w else 0) := by
      intro x
      by_cases hxu : x = u
      · subst hxu; simp [d, huw]
      · by_cases hxw : x = w
        · subst hxw; simp [d, hxu]
        · simp [d, hxu, hxw]
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hlin : (∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0) =
      δ * ((∑ x : V, if G.Adj u x then p x else 0) - (∑ x : V, if G.Adj w x then p x else 0)) := by
    have hterm : ∀ x : V, (∑ y : V, if G.Adj x y then d x * p y else 0) =
        d x * (∑ y : V, if G.Adj x y then p y else 0) := by
      intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [hterm]
    exact hsum_d _
  have hquad : (∑ x : V, ∑ y : V, if G.Adj x y then d x * d y else 0) =
      -(if G.Adj u w then 2 * δ ^ 2 else 0) := by
    have hterm : ∀ x : V, (∑ y : V, if G.Adj x y then d x * d y else 0) =
        d x * (∑ y : V, if G.Adj x y then d y else 0) := by
      intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [hterm]
    rw [hsum_d]
    have hinner : ∀ z : V, (∑ y : V, if G.Adj z y then d y else 0) =
        (if G.Adj z u then δ else 0) + (if G.Adj z w then -δ else 0) := by
      intro z
      have hsub : ∀ y : V, (if G.Adj z y then d y else 0) =
          (if y = u then (if G.Adj z u then δ else 0) else 0) +
          (if y = w then (if G.Adj z w then -δ else 0) else 0) := by
        intro y
        by_cases hyu : y = u
        · subst hyu; simp [d, huw]
        · by_cases hyw : y = w
          · subst hyw; simp [d, hyu]
          · simp [d, hyu, hyw]
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hinner u, hinner w]
    by_cases huw_adj : G.Adj u w
    · have hwu_adj : G.Adj w u := huw_adj.symm
      simp [huw_adj, hwu_adj]; ring
    · have hwu_adj : ¬ G.Adj w u := fun h => huw_adj h.symm
      simp [huw_adj, hwu_adj]
  have h1 : 2 * δ * ((∑ x : V, if G.Adj u x then p x else 0) -
      (∑ x : V, if G.Adj w x then p x else 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : (0 : ℚ) ≤ if G.Adj u w then 2 * δ ^ 2 else 0 := by split_ifs <;> positivity
  linarith

private lemma fractional_quad_le_exists_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : V → ℚ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hsum : ∑ v : V, p v = (k : ℚ)) :
    ∃ S : Finset V, S.card = k ∧
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0 := by
  suffices ∀ m : ℕ, ∀ q : V → ℚ,
      (∀ v, 0 ≤ q v) → (∀ v, q v ≤ 1) → (∑ v : V, q v = (k : ℚ)) →
      (Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)).card ≤ m →
      ∃ S : Finset V, S.card = k ∧
        2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0 by
    exact this (Fintype.card V) p hp0 hp1 hsum (Finset.card_le_univ _)
  intro m
  induction m with
  | zero =>
    intro q hq0 hq1 hqsum hfrac0
    have hbin : ∀ v : V, q v = 0 ∨ q v = 1 := by
      intro v
      by_contra h
      push Not at h
      have hv : v ∈ Finset.univ.filter (fun x : V => 0 < q x ∧ q x < 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨lt_of_le_of_ne (hq0 v) (Ne.symm h.1), lt_of_le_of_ne (hq1 v) h.2⟩
      have hpos : 0 < (Finset.univ.filter (fun x : V => 0 < q x ∧ q x < 1)).card :=
        Finset.card_pos.mpr ⟨v, hv⟩
      omega
    let S : Finset V := Finset.univ.filter (fun v : V => q v = 1)
    have hq_ind : ∀ v : V, q v = if v ∈ S then 1 else 0 := by
      intro v
      rcases hbin v with h0 | h1
      · have hnot : v ∉ S := by simp [S, h0]
        simp [h0, hnot]
      · have hmem : v ∈ S := by simp [S, h1]
        simp [h1, hmem]
    have hScard : S.card = k := by
      have h1 : ∑ v : V, q v = (S.card : ℚ) := by
        calc ∑ v : V, q v = ∑ v : V, (if v ∈ S then (1 : ℚ) else 0) :=
              Finset.sum_congr rfl (fun v _ => hq_ind v)
          _ = (S.card : ℚ) := by simp
      exact_mod_cast h1.symm.trans hqsum
    have hQeq : (∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0) =
        2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
      have h2 := two_mul_induce_edgeSet_ncard G S
      have h2q : (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) =
          ∑ u ∈ S, ((S.filter (G.Adj u)).card : ℚ) := by exact_mod_cast h2
      rw [h2q]
      have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then q u * q v else 0) =
          if u ∈ S then ((S.filter (G.Adj u)).card : ℚ) else 0 := by
        intro u
        by_cases hu : u ∈ S
        · simp only [hu, if_true]
          calc ∑ v : V, (if G.Adj u v then q u * q v else 0)
              = ∑ v : V, (if v ∈ S.filter (G.Adj u) then (1 : ℚ) else 0) := by
                apply Finset.sum_congr rfl; intro v _
                rw [hq_ind u, hq_ind v]
                simp only [hu, if_true, Finset.mem_filter]
                by_cases hadj : G.Adj u v <;> by_cases hv : v ∈ S <;> simp [hadj, hv]
            _ = ((S.filter (G.Adj u)).card : ℚ) := by
                simp only [Finset.sum_boole]
                congr 1; congr 1; ext v; simp [Finset.mem_filter]
        · simp only [hu, if_false]
          apply Finset.sum_eq_zero; intro v _
          rw [hq_ind u]; simp [hu]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
    exact ⟨S, hScard, le_of_eq hQeq.symm⟩
  | succ m ih =>
    intro q hq0 hq1 hqsum hfrac
    let F := Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)
    by_cases hFm : F.card ≤ m
    · exact ih q hq0 hq1 hqsum hFm
    · have hFge2 : 2 ≤ F.card := by
        by_contra hlt
        have hF1 : F.card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hF1
        have hu_mem : u ∈ F := by rw [hu]; simp
        have hu_frac : 0 < q u ∧ q u < 1 := (Finset.mem_filter.mp hu_mem).2
        let S1 := Finset.univ.filter (fun v : V => v ≠ u ∧ q v = 1)
        have hsum_split : ∑ v : V, q v = q u + (S1.card : ℚ) := by
          have h1 : ∑ v : V, q v = q u + ∑ v ∈ Finset.univ.erase u, q v := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          rw [h1]; congr 1
          have h2 : ∀ v ∈ Finset.univ.erase u, q v = if v ∈ S1 then (1 : ℚ) else 0 := by
            intro v hv
            have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
            have hv_notF : v ∉ F := by rw [hu]; simp [hvu]
            have hbin : q v = 0 ∨ q v = 1 := by
              by_contra h; push Not at h
              apply hv_notF
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨lt_of_le_of_ne (hq0 v) (Ne.symm h.1), lt_of_le_of_ne (hq1 v) h.2⟩
            rcases hbin with h0 | h1
            · have hnot : v ∉ S1 := by simp [S1, h0]
              simp [h0, hnot]
            · have hmem : v ∈ S1 := by simp [S1, hvu, h1]
              simp [h1, hmem]
          calc ∑ v ∈ Finset.univ.erase u, q v
              = ∑ v ∈ Finset.univ.erase u, (if v ∈ S1 then (1 : ℚ) else 0) :=
                Finset.sum_congr rfl h2
            _ = ((Finset.univ.erase u).filter (· ∈ S1)).card := by rw [Finset.sum_boole]
            _ = (S1.card : ℚ) := by
                congr 1; apply congrArg Finset.card; ext v
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, S1]
                exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
        have hqu_eq : q u = (k : ℚ) - (S1.card : ℚ) := by linarith
        have hgt : (S1.card : ℚ) < (k : ℚ) := by linarith
        have hlt1 : (k : ℚ) < (S1.card : ℚ) + 1 := by linarith
        have hgtN : S1.card < k := by exact_mod_cast hgt
        have hltN : k < S1.card + 1 := by exact_mod_cast hlt1
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
      have hchoice : ∃ u w : V, u ∈ F ∧ w ∈ F ∧ u ≠ w ∧
          (∑ x : V, if G.Adj u x then q x else 0) ≤ ∑ x : V, if G.Adj w x then q x else 0 := by
        by_cases hle : (∑ x : V, if G.Adj a x then q x else 0) ≤
            ∑ x : V, if G.Adj b x then q x else 0
        · exact ⟨a, b, ha, hb, hab, hle⟩
        · exact ⟨b, a, hb, ha, hab.symm, le_of_not_ge hle⟩
      obtain ⟨u, w, huF, hwF, huw, hlin⟩ := hchoice
      have hu_frac : 0 < q u ∧ q u < 1 := (Finset.mem_filter.mp huF).2
      have hw_frac : 0 < q w ∧ q w < 1 := (Finset.mem_filter.mp hwF).2
      let δ : ℚ := min (1 - q u) (q w)
      have hδ_pos : 0 < δ := lt_min (by linarith) hw_frac.1
      let q' : V → ℚ := fun x => if x = u then q u + δ else if x = w then q w - δ else q x
      have hq'0 : ∀ v : V, 0 ≤ q' v := by
        intro v
        by_cases hvu : v = u
        · rw [hvu]; simp only [q', if_true]; linarith
        · by_cases hvw : v = w
          · rw [hvw]; simp only [q', huw.symm, if_false, if_true]
            have : δ ≤ q w := min_le_right _ _
            linarith
          · simp only [q', hvu, hvw, if_false]; exact hq0 v
      have hq'1 : ∀ v : V, q' v ≤ 1 := by
        intro v
        by_cases hvu : v = u
        · rw [hvu]; simp only [q', if_true]
          have : δ ≤ 1 - q u := min_le_left _ _
          linarith
        · by_cases hvw : v = w
          · rw [hvw]; simp only [q', huw.symm, if_false, if_true]; linarith
          · simp only [q', hvu, hvw, if_false]; exact hq1 v
      have hq'sum : ∑ v : V, q' v = (k : ℚ) := by
        have hdiff : ∀ v : V, q' v = q v + (if v = u then δ else 0) + (if v = w then -δ else 0) := by
          intro v
          by_cases hvu : v = u
          · subst hvu; simp [q', huw]
          · by_cases hvw : v = w
            · subst hvw; simp [q', hvu]; ring
            · simp [q', hvu, hvw]
        calc ∑ v : V, q' v
            = ∑ v : V, (q v + (if v = u then δ else 0) + (if v = w then -δ else 0)) :=
              Finset.sum_congr rfl (fun v _ => hdiff v)
          _ = (∑ v : V, q v) + δ + (-δ) := by
              simp [Finset.sum_add_distrib]
          _ = (k : ℚ) := by linarith
      have hF'sub : Finset.univ.filter (fun v : V => 0 < q' v ∧ q' v < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases hvu : v = u
          · subst hvu; exact hu_frac
          · by_cases hvw : v = w
            · subst hvw; exact hw_frac
            · simp only [q', hvu, hvw, if_false] at hv; exact hv
        · intro heq
          rcases le_total (1 - q u) (q w) with hmin | hmin
          · have hδeq : δ = 1 - q u := min_eq_left hmin
            have hqu' : q' u = 1 := by simp [q', hδeq]
            have : u ∈ Finset.univ.filter (fun v : V => 0 < q' v ∧ q' v < 1) := by
              rw [heq]; exact huF
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqu'] at this
            linarith
          · have hδeq : δ = q w := min_eq_right hmin
            have hqw' : q' w = 0 := by simp [q', huw.symm, hδeq]
            have : w ∈ Finset.univ.filter (fun v : V => 0 < q' v ∧ q' v < 1) := by
              rw [heq]; exact hwF
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqw'] at this
            linarith
      have hF'card : (Finset.univ.filter (fun v : V => 0 < q' v ∧ q' v < 1)).card ≤ m := by
        have hlt := Finset.card_lt_card hF'sub
        have hFle : F.card ≤ m + 1 := hfrac
        omega
      have hQle := shift_quad_rat_le G q huw (le_of_lt hδ_pos) hlin
      obtain ⟨S, hScard, hSle⟩ := ih q' hq'0 hq'1 hq'sum hF'card
      exact ⟨S, hScard, le_trans hSle hQle⟩

private lemma fractional_half_le_exists_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℚ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hsum : ∑ v : V, p v = (Fintype.card V : ℚ) / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0 := by
  by_cases hn : Fintype.card V = 0
  · refine ⟨∅, by simp [hn], ?_⟩
    have h0 : (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G ∅
      simp at h2; omega
    have hnn : (0 : ℚ) ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0 := by
      apply Finset.sum_nonneg; intro u _
      apply Finset.sum_nonneg; intro v _
      split_ifs
      · exact mul_nonneg (hp0 u) (hp0 v)
      · exact le_refl 0
    rw [h0]
    simpa using hnn
  · have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let k : ℕ := Fintype.card V / 2
    let r : ℚ := (k : ℚ) / ((Fintype.card V : ℚ) / 2)
    have hr0 : 0 ≤ r := by
      apply div_nonneg (Nat.cast_nonneg k) (by linarith)
    have hr1 : r ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hk2 : 2 * k ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) 2
      have hk2q : (2 : ℚ) * (k : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hk2
      linarith
    let p' : V → ℚ := fun v => r * p v
    have hp'0 : ∀ v, 0 ≤ p' v := fun v => mul_nonneg hr0 (hp0 v)
    have hp'1 : ∀ v, p' v ≤ 1 := fun v => by
      calc r * p v ≤ 1 * 1 := mul_le_mul hr1 (hp1 v) (hp0 v) (by linarith)
        _ = 1 := by ring
    have hp'sum : ∑ v : V, p' v = (k : ℚ) := by
      calc ∑ v : V, r * p v = r * ∑ v : V, p v := by rw [← Finset.mul_sum]
        _ = r * ((Fintype.card V : ℚ) / 2) := by rw [hsum]
        _ = (k : ℚ) := by
            dsimp [r]
            field_simp [hn_pos.ne']
    obtain ⟨S, hScard, hSle⟩ := fractional_quad_le_exists_card G k p' hp'0 hp'1 hp'sum
    refine ⟨S, hScard, le_trans hSle ?_⟩
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    split_ifs
    · have hprod : 0 ≤ p u * p v := mul_nonneg (hp0 u) (hp0 v)
      have hr2 : r * r ≤ 1 := by nlinarith
      calc (r * p u) * (r * p v) = (r * r) * (p u * p v) := by ring
        _ ≤ 1 * (p u * p v) := mul_le_mul_of_nonneg_right hr2 hprod
        _ = p u * p v := by ring
    · exact le_refl 0

/-
## Part 2: Color-Class Reduction & Exact 5-Color Template Averaging
-/

private def bit (mask : ℕ) (i : Fin 5) : Bool := (mask >>> i.val) &&& 1 == 1

private def incRat (a : Fin 5 → ℚ) (mask : ℕ) (piv i j : Fin 5) : ℚ :=
  if bit mask i && bit mask j then a piv
  else if (bit mask i && j == piv) || (bit mask j && i == piv) then
    (1 : ℚ) / 2 - ∑ k : Fin 5, if bit mask k then a k else 0
  else 0

private lemma incRat_linear (lam : Fin 5 → ℚ) (hlam1 : ∑ b : Fin 5, lam b = 1)
    (v : Fin 5 → Fin 5 → ℚ) (a : Fin 5 → ℚ)
    (ha : ∀ i : Fin 5, a i = ∑ b : Fin 5, lam b * v b i)
    (mask : ℕ) (piv i j : Fin 5) :
    incRat a mask piv i j = ∑ b : Fin 5, lam b * incRat (v b) mask piv i j := by
  unfold incRat
  split_ifs with h1 h2
  · exact ha piv
  · have hsum : (∑ k : Fin 5, if bit mask k then a k else 0) =
        ∑ b : Fin 5, lam b * (∑ k : Fin 5, if bit mask k then v b k else 0) := by
      have hstep : ∀ k : Fin 5, (if bit mask k then a k else 0) =
          ∑ b : Fin 5, lam b * (if bit mask k then v b k else 0) := by
        intro k
        by_cases hk : bit mask k
        · simp [hk, ha k]
        · simp [hk]
      simp_rw [hstep, Finset.mul_sum]
      exact Finset.sum_comm
    calc (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit mask k then a k else 0)
        = (∑ b : Fin 5, lam b) * ((1 : ℚ) / 2) -
          ∑ b : Fin 5, lam b * (∑ k : Fin 5, if bit mask k then v b k else 0) := by
            rw [hlam1, one_mul, hsum]
      _ = ∑ b : Fin 5, lam b * ((1 : ℚ) / 2 - ∑ k : Fin 5, if bit mask k then v b k else 0) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro b _; ring
  · simp

private lemma edgePair_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x : Fin 5 → ℚ) :
    let E : Fin 5 → Fin 5 → ℕ := fun i j =>
      ∑ u ∈ Finset.univ.filter (fun v => col v = i),
        ((Finset.univ.filter (fun v => col v = j)).filter (G.Adj u)).card
    (∑ u : V, ∑ v : V, if G.Adj u v then x (col u) * x (col v) else 0) =
      2 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
        (E i j : ℚ) * (x i * x j) := by
  intro E
  have hpart : ∀ f : V → ℚ, ∑ u : V, f u =
      ∑ i : Fin 5, ∑ u ∈ Finset.univ.filter (fun v => col v = i), f u := by
    intro f
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (col u)) f
  have hstep1 : (∑ u : V, ∑ v : V, if G.Adj u v then x (col u) * x (col v) else 0) =
      ∑ i : Fin 5, ∑ j : Fin 5, (E i j : ℚ) * (x i * x j) := by
    rw [hpart]
    apply Finset.sum_congr rfl; intro i _
    have hinner : ∀ u ∈ Finset.univ.filter (fun v => col v = i),
        (∑ v : V, if G.Adj u v then x (col u) * x (col v) else 0) =
        ∑ j : Fin 5, (((Finset.univ.filter (fun v => col v = j)).filter (G.Adj u)).card : ℚ) *
          (x i * x j) := by
      intro u hu
      have hui : col u = i := (Finset.mem_filter.mp hu).2
      rw [hpart]
      apply Finset.sum_congr rfl; intro j _
      calc ∑ v ∈ Finset.univ.filter (fun w => col w = j),
              (if G.Adj u v then x (col u) * x (col v) else 0)
          = ∑ v ∈ Finset.univ.filter (fun w => col w = j),
              (if G.Adj u v then x i * x j else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            have hvj : col v = j := (Finset.mem_filter.mp hv).2
            rw [hui, hvj]
        _ = (((Finset.univ.filter (fun w => col w = j)).filter (G.Adj u)).card : ℚ) *
              (x i * x j) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_mul]
    congr 1
    dsimp [E]; push_cast; rfl
  have hEsym : ∀ i j : Fin 5, E i j = E j i := by
    intro i j
    dsimp [E]
    have h1 : ∀ a b : Fin 5,
        ∑ u ∈ Finset.univ.filter (fun v => col v = a),
          ((Finset.univ.filter (fun v => col v = b)).filter (G.Adj u)).card =
        ∑ u ∈ Finset.univ.filter (fun v => col v = a),
          ∑ v ∈ Finset.univ.filter (fun w => col w = b), if G.Adj u v then 1 else 0 := by
      intro a b
      apply Finset.sum_congr rfl; intro u _
      simp
    rw [h1 i j, h1 j i, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
      simp [h, h']
  have hEdiag : ∀ i : Fin 5, E i i = 0 := by
    intro i
    dsimp [E]
    apply Finset.sum_eq_zero; intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hadj
    have hui : col u = i := (Finset.mem_filter.mp hu).2
    have hvi : col v = i := (Finset.mem_filter.mp hv).2
    exact hcol u v hadj (hui.trans hvi.symm)
  rw [hstep1]
  have hsplit : ∀ i : Fin 5,
      (∑ j : Fin 5, (E i j : ℚ) * (x i * x j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (E i j : ℚ) * (x i * x j)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i), (E i j : ℚ) * (x i * x j)) := by
    intro i
    have h1 : ∀ j : Fin 5, (E i j : ℚ) * (x i * x j) =
        (if i < j then (E i j : ℚ) * (x i * x j) else 0) +
        (if j < i then (E i j : ℚ) * (x i * x j) else 0) := by
      intro j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · simp [hEdiag i]
      · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]
    calc ∑ j : Fin 5, (E i j : ℚ) * (x i * x j)
        = ∑ j : Fin 5, ((if i < j then (E i j : ℚ) * (x i * x j) else 0) +
            (if j < i then (E i j : ℚ) * (x i * x j) else 0)) :=
          Finset.sum_congr rfl (fun j _ => h1 j)
      _ = (∑ j : Fin 5, if i < j then (E i j : ℚ) * (x i * x j) else 0) +
          (∑ j : Fin 5, if j < i then (E i j : ℚ) * (x i * x j) else 0) :=
          Finset.sum_add_distrib
      _ = _ := by simp [Finset.sum_filter]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hrev : (∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i),
        (E i j : ℚ) * (x i * x j)) =
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
        (E i j : ℚ) * (x i * x j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · rw [hEsym j i]; ring
    · rfl
  rw [hrev]; ring

private lemma edgeSet_ncard_eq_pair_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    let E : Fin 5 → Fin 5 → ℕ := fun i j =>
      ∑ u ∈ Finset.univ.filter (fun v => col v = i),
        ((Finset.univ.filter (fun v => col v = j)).filter (G.Adj u)).card
    (G.edgeSet.ncard : ℚ) =
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (E i j : ℚ) := by
  intro E
  have h1 := edgePair_decomp G col hcol (fun _ => (1 : ℚ))
  have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) * 1 else 0) =
      2 * (G.edgeSet.ncard : ℚ) := by
    have heq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [heq]
    have hdeg := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hdegq : ∑ u : V, (G.degree u : ℚ) = 2 * (G.edgeFinset.card : ℚ) := by
      exact_mod_cast hdeg
    rw [← hdegq]
    apply Finset.sum_congr rfl; intro u _
    rw [SimpleGraph.degree]
    calc ∑ v : V, (if G.Adj u v then (1 : ℚ) * 1 else 0)
        = ∑ v : V, (if v ∈ G.neighborFinset u then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl; intro v _
          by_cases h : G.Adj u v <;> simp [SimpleGraph.mem_neighborFinset, h]
      _ = ((G.neighborFinset u).card : ℚ) := by
          simp only [Finset.sum_boole]
          congr 1; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  dsimp only [E] at h1 ⊢
  simp only [mul_one] at h1 h2
  linarith

private lemma exists_sparse_half_of_template_mix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (L : List (ℕ × Fin 5 × ℚ))
    (hvalid : ∀ e ∈ L,
      0 ≤ e.2.2 ∧
      bit e.1 e.2.1 = false ∧
      0 ≤ (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.1 k then
        ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ) else 0) ∧
      (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.1 k then
        ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ) else 0) ≤
        ((Finset.univ.filter (fun v => col v = e.2.1)).card : ℚ) / (Fintype.card V : ℚ))
    (hpos : 0 < (L.map (fun e =>
      (((Finset.univ.filter (fun v => col v = e.2.1)).card : ℚ) / (Fintype.card V : ℚ)) *
        e.2.2)).sum)
    (hexcess : ∀ i j : Fin 5, i < j →
      (L.map (fun e => e.2.2 * (5 * incRat (fun k =>
        ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ))
        e.1 e.2.1 i j -
        ((Finset.univ.filter (fun v => col v = e.2.1)).card : ℚ) / (Fintype.card V : ℚ)))).sum ≤ 0) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      5 * (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let a : Fin 5 → ℚ := fun k =>
    ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ)
  let E : Fin 5 → Fin 5 → ℕ := fun i j =>
    ∑ u ∈ Finset.univ.filter (fun v => col v = i),
      ((Finset.univ.filter (fun v => col v = j)).filter (G.Adj u)).card
  have hsum_a : ∑ k : Fin 5, a k = 1 := by
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
    have hcard : ∑ k : Fin 5, (Finset.univ.filter (fun v => col v = k)).card = Fintype.card V := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset (Fin 5)) col
      simpa using h1
    have hcardq : ∑ k : Fin 5, ((Finset.univ.filter (fun v => col v = k)).card : ℚ) =
        (Fintype.card V : ℚ) := by exact_mod_cast hcard
    dsimp [a]
    rw [← Finset.sum_div, hcardq, div_self hn_pos.ne']
  -- Total weighted defect over all pairs i < j is ≤ 0
  have htot_le : (L.map (fun e => e.2.2 *
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
        (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1))).sum ≤ 0 := by
    have hswap : (L.map (fun e => e.2.2 *
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
          (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1))).sum =
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
          (E i j : ℚ) * (L.map (fun e => e.2.2 * (5 * incRat a e.1 e.2.1 i j - a e.2.1))).sum := by
      clear hvalid hpos hexcess
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        ring
    rw [hswap]
    apply Finset.sum_nonpos; intro i _
    apply Finset.sum_nonpos; intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hexcess i j hij)
  -- There must exist some e ∈ L with a e.2.1 > 0, e.2.2 > 0, and inner sum ≤ 0
  have hex_e : ∃ e ∈ L, 0 < a e.2.1 ∧ 0 < e.2.2 ∧
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
        (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1) ≤ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero_when_a0 : ∀ e ∈ L, a e.2.1 = 0 →
        e.2.2 * (∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
          (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1)) = 0 := by
      intro e he ha0
      have hv := hvalid e he
      have hrem0 : (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.1 k then a k else 0) = 0 := by
        dsimp [a] at ha0; linarith [hv.2.2.1, hv.2.2.2]
      have hinc0 : ∀ i j, incRat a e.1 e.2.1 i j = 0 := by
        intro i j; unfold incRat; split_ifs <;> [exact ha0; exact hrem0; rfl]
      simp [hinc0, ha0]
    have hsum_pos : 0 < (L.map (fun e => e.2.2 *
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
          (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1))).sum := by
      have hall_nn : ∀ e ∈ L, 0 ≤ e.2.2 *
          ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
            (E i j : ℚ) * (5 * incRat a e.1 e.2.1 i j - a e.2.1) := by
        intro e he
        have hv := hvalid e he
        have ha_nn : 0 ≤ a e.2.1 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        by_cases ha0 : a e.2.1 = 0
        · rw [hzero_when_a0 e he ha0]
        · by_cases hc0 : e.2.2 = 0
          · simp [hc0]
          · have ha_pos : 0 < a e.2.1 := lt_of_le_of_ne ha_nn (Ne.symm ha0)
            have hc_pos : 0 < e.2.2 := lt_of_le_of_ne hv.1 (Ne.symm hc0)
            exact le_of_lt (mul_pos hc_pos (hnone e he ha_pos hc_pos))
      have hex_pos : ∃ e ∈ L, 0 < a e.2.1 * e.2.2 := by
        by_contra hno
        push Not at hno
        have hle : ∀ l : List (ℕ × Fin 5 × ℚ), (∀ e ∈ l, a e.2.1 * e.2.2 ≤ 0) →
            (l.map (fun e => a e.2.1 * e.2.2)).sum ≤ 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith [hl hd (by simp), ih (fun e he => hl e (by simp [he]))]
        exact not_lt_of_ge (hle L hno) hpos
      obtain ⟨e0, he0L, he0pos⟩ := hex_pos
      have hv0 := hvalid e0 he0L
      have ha0_nn : 0 ≤ a e0.2.1 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have ha0_pos : 0 < a e0.2.1 := by
        by_contra hle; push Not at hle
        have : a e0.2.1 = 0 := le_antisymm hle ha0_nn
        rw [this, zero_mul] at he0pos; linarith
      have hc0_pos : 0 < e0.2.2 := by
        by_contra hle; push Not at hle
        have : e0.2.2 = 0 := le_antisymm hle hv0.1
        rw [this, mul_zero] at he0pos; linarith
      have he0_strict : 0 < e0.2.2 *
          ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
            (E i j : ℚ) * (5 * incRat a e0.1 e0.2.1 i j - a e0.2.1) :=
        mul_pos hc0_pos (hnone e0 he0L ha0_pos hc0_pos)
      have hlist_pos : ∀ (l : List (ℕ × Fin 5 × ℚ)) (f : (ℕ × Fin 5 × ℚ) → ℚ),
          (∀ e ∈ l, 0 ≤ f e) → (∃ e ∈ l, 0 < f e) → 0 < (l.map f).sum := by
        intro l f hnn ⟨x, hx, hfx⟩
        induction l with
        | nil => simp at hx
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | hxtl
          · have htl_nn : ∀ t : List (ℕ × Fin 5 × ℚ), (∀ e ∈ t, 0 ≤ f e) → 0 ≤ (t.map f).sum := by
              intro t ht
              induction t with
              | nil => simp
              | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons]
                linarith [ht y (by simp), ihy (fun e he => ht e (by simp [he]))]
            linarith [htl_nn tl (fun e he => hnn e (by simp [he]))]
          · linarith [hnn hd (by simp), ih (fun e he => hnn e (by simp [he])) hxtl]
      exact hlist_pos L _ hall_nn ⟨e0, he0L, he0_strict⟩
    linarith
  obtain ⟨⟨mask, piv, c⟩, heL, hapiv_pos, _, hinner_le⟩ := hex_e
  have hv := hvalid (mask, piv, c) heL
  dsimp only at hv hapiv_pos hinner_le
  let rem : ℚ := (1 : ℚ) / 2 - ∑ k : Fin 5, if bit mask k then a k else 0
  have hrem0 : 0 ≤ rem := hv.2.2.1
  have hrem1 : rem ≤ a piv := hv.2.2.2
  have hpiv_not : bit mask piv = false := hv.2.1
  let x : Fin 5 → ℚ := fun i =>
    if bit mask i then 1 else if i = piv then rem / a piv else 0
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i; dsimp [x]; split_ifs
    · norm_num
    · exact div_nonneg hrem0 (le_of_lt hapiv_pos)
    · norm_num
  have hx1 : ∀ i, x i ≤ 1 := by
    intro i; dsimp [x]; split_ifs
    · norm_num
    · exact (div_le_one hapiv_pos).mpr hrem1
    · norm_num
  have hsum_ax : ∑ i : Fin 5, a i * x i = (1 : ℚ) / 2 := by
    have hsplit : ∀ i : Fin 5, a i * x i =
        (if bit mask i then a i else 0) + (if i = piv then rem else 0) := by
      intro i
      dsimp [x]
      by_cases hi : bit mask i
      · have hne : i ≠ piv := by intro heq; subst heq; simp [hpiv_not] at hi
        simp [hi, hne]
      · by_cases hip : i = piv
        · subst hip; simp [hi, mul_div_cancel₀ _ hapiv_pos.ne']
        · simp [hi, hip]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp [rem]; ring
  have hsum_p : ∑ v : V, x (col v) = (Fintype.card V : ℚ) / 2 := by
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
    have hfib : ∑ v : V, x (col v) =
        ∑ i : Fin 5, ((Finset.univ.filter (fun v => col v = i)).card : ℚ) * x i := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (col v))]
      apply Finset.sum_congr rfl; intro i _
      calc ∑ v ∈ Finset.univ.filter (fun w => col w = i), x (col v)
          = ∑ v ∈ Finset.univ.filter (fun w => col w = i), x i := by
            apply Finset.sum_congr rfl; intro v hv
            rw [(Finset.mem_filter.mp hv).2]
        _ = ((Finset.univ.filter (fun w => col w = i)).card : ℚ) * x i := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hmul : ∑ i : Fin 5, ((Finset.univ.filter (fun v => col v = i)).card : ℚ) * x i =
        (Fintype.card V : ℚ) * ∑ i : Fin 5, a i * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      dsimp [a]; field_simp [hn_pos.ne']
    rw [hmul, hsum_ax]; ring
  have hinc_eq : ∀ i j : Fin 5, i < j → incRat a mask piv i j = a piv * (x i * x j) := by
    intro i j hij
    have hij_ne : i ≠ j := ne_of_lt hij
    unfold incRat
    dsimp only [x]
    by_cases hi : bit mask i <;> by_cases hj : bit mask j
    · simp [hi, hj]
    · by_cases hjp : j = piv
      · rw [hjp]; simp [hi, mul_div_cancel₀ _ hapiv_pos.ne']; dsimp [rem]; ring
      · simp [hi, hj, hjp]
    · by_cases hip : i = piv
      · rw [hip]; simp [hj, mul_div_cancel₀ _ hapiv_pos.ne']; dsimp [rem]; ring
      · simp [hi, hj, hip]
    · by_cases hip : i = piv
      · rw [hip]
        have hjp : j ≠ piv := by intro h; exact hij_ne (hip.trans h.symm)
        simp [hj, hjp]
      · simp [hi, hj, hip]
  have hquad_le : 5 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
      (E i j : ℚ) * (x i * x j) ≤ (G.edgeSet.ncard : ℚ) := by
    have hmul_le : a piv * (5 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
        (E i j : ℚ) * (x i * x j) - (G.edgeSet.ncard : ℚ)) ≤ 0 := by
      rw [edgeSet_ncard_eq_pair_sum G col hcol]
      have heq : a piv * (5 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
            (E i j : ℚ) * (x i * x j) -
            ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (E i j : ℚ)) =
          ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
            (E i j : ℚ) * (5 * incRat a mask piv i j - a piv) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j hj
        have hij : i < j := (Finset.mem_filter.mp hj).2
        rw [hinc_eq i j hij]; ring
      rw [heq]; exact hinner_le
    nlinarith
  obtain ⟨S, hScard, hSle⟩ := fractional_half_le_exists_half G (fun v => x (col v))
    (fun v => hx0 (col v)) (fun v => hx1 (col v)) hsum_p
  rw [edgePair_decomp G col hcol x] at hSle
  refine ⟨S, hScard, ?_⟩
  have hq : 5 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ (G.edgeSet.ncard : ℚ) := by
    linarith
  exact_mod_cast hq

/-
## Part 3: Generic Integer-Certificate Cell Verification
-/

private structure CertEntry where
  mask : ℕ
  piv : Fin 5
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ

private def CertEntry.w (e : CertEntry) : Fin 5 → ℕ
  | ⟨0, _⟩ => e.w0
  | ⟨1, _⟩ => e.w1
  | ⟨2, _⟩ => e.w2
  | ⟨3, _⟩ => e.w3
  | ⟨4, _⟩ => e.w4

private def dInt (corners : Fin 5 → Fin 5 → ℤ) (b : Fin 5) (e : CertEntry) (i j : Fin 5) : ℤ :=
  let inc120 : ℤ :=
    if bit e.mask i && bit e.mask j then corners b e.piv
    else if (bit e.mask i && j == e.piv) || (bit e.mask j && i == e.piv) then
      60 - ∑ k : Fin 5, if bit e.mask k then corners b k else 0
    else 0
  5 * inc120 - corners b e.piv

private lemma dInt_eq_rat (corners : Fin 5 → Fin 5 → ℤ) (b : Fin 5) (e : CertEntry) (i j : Fin 5) :
    ((dInt corners b e i j : ℤ) : ℚ) / 120 =
      5 * incRat (fun k => (corners b k : ℚ) / 120) e.mask e.piv i j -
        (corners b e.piv : ℚ) / 120 := by
  unfold dInt incRat
  split_ifs with h1 h2
  · push_cast; ring
  · have hsum : ((∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ) / 120 =
        ∑ k : Fin 5, if bit e.mask k then (corners b k : ℚ) / 120 else 0 := by
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> simp
    push_cast
    rw [sub_div, mul_div_assoc, sub_div]
    rw [show (60 : ℚ) / 120 = 1 / 2 by norm_num]
    rw [← hsum]
    push_cast
    ring
  · push_cast; ring

private def checkTemplates (corners : Fin 5 → Fin 5 → ℤ) (entries : List CertEntry) : Bool :=
  entries.all fun e =>
    !bit e.mask e.piv &&
    (List.finRange 5).all fun b =>
      let rem : ℤ := 60 - ∑ k : Fin 5, if bit e.mask k then corners b k else 0
      decide (0 ≤ rem ∧ rem ≤ corners b e.piv)

private def checkPivotOnePos (entries : List CertEntry) : Bool :=
  (List.finRange 5).all fun b =>
    decide (0 < (entries.foldl (fun acc e => if e.piv == 1 then acc + e.w b else acc) 0))

private def checkSymExcess (corners : Fin 5 → Fin 5 → ℤ) (entries : List CertEntry) : Bool :=
  (List.finRange 5).all fun b =>
    (List.finRange 5).all fun c =>
      (List.finRange 5).all fun i =>
        (List.finRange 5).all fun j =>
          if i < j then
            decide ((entries.foldl (fun acc e =>
              acc + (e.w b : ℤ) * dInt corners c e i j +
                (e.w c : ℤ) * dInt corners b e i j) 0) ≤ 0)
          else true

private lemma foldl_add_eq_sum {α : Type} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc e => acc + f e) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma foldl_nat_add_eq_sum {α : Type} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc e => acc + f e) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma exists_sparse_half_of_cell_cert {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (corners : Fin 5 → Fin 5 → ℤ) (entries : List CertEntry)
    (hT : checkTemplates corners entries = true)
    (hP : checkPivotOnePos entries = true)
    (hE : checkSymExcess corners entries = true)
    (lam : Fin 5 → ℚ) (hlam0 : ∀ b, 0 ≤ lam b) (hlam1 : ∑ b : Fin 5, lam b = 1)
    (ha_eq : ∀ i : Fin 5,
      ((Finset.univ.filter (fun v => col v = i)).card : ℚ) / (Fintype.card V : ℚ) =
        ∑ b : Fin 5, lam b * ((corners b i : ℚ) / 120))
    (ha1_pos : 0 < ((Finset.univ.filter (fun v => col v = 1)).card : ℚ) / (Fintype.card V : ℚ)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      5 * (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let a : Fin 5 → ℚ := fun k =>
    ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ)
  let v : Fin 5 → Fin 5 → ℚ := fun b k => (corners b k : ℚ) / 120
  let L : List (ℕ × Fin 5 × ℚ) :=
    entries.map fun e => (e.mask, e.piv, ∑ b : Fin 5, lam b * (e.w b : ℚ))
  apply exists_sparse_half_of_template_mix G hn col hcol L
  · -- Validity of every template in L
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hTe := List.all_eq_true.mp hT e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hTe
    have hnot : bit e.mask e.piv = false := hTe.1
    have hrem_b : ∀ b : Fin 5,
        0 ≤ (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then v b k else 0) ∧
        (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then v b k else 0) ≤ v b e.piv := by
      intro b
      have hb := List.all_eq_true.mp hTe.2 b (List.mem_finRange b)
      simp only [decide_eq_true_eq] at hb
      have hb1 : (0 : ℚ) ≤ (60 - (∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ) := by
        exact_mod_cast hb.1
      have hb2 : (60 - (∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ) ≤
          (corners b e.piv : ℚ) := by
        exact_mod_cast hb.2
      have hsum : ((∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ) / 120 =
          ∑ k : Fin 5, if bit e.mask k then v b k else 0 := by
        rw [Int.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        dsimp [v]; split_ifs <;> simp
      dsimp [v]
      constructor
      · have : (0 : ℚ) ≤ (60 - ((∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ)) / 120 :=
          div_nonneg hb1 (by norm_num)
        rw [sub_div, show (60 : ℚ) / 120 = 1 / 2 by norm_num, hsum] at this
        exact this
      · have : (60 - ((∑ k : Fin 5, if bit e.mask k then corners b k else 0 : ℤ) : ℚ)) / 120 ≤
            (corners b e.piv : ℚ) / 120 :=
          div_le_div_of_nonneg_right hb2 (by norm_num)
        rw [sub_div, show (60 : ℚ) / 120 = 1 / 2 by norm_num, hsum] at this
        exact this
    have hrem_lin : (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then a k else 0) =
        ∑ b : Fin 5, lam b * ((1 : ℚ) / 2 - ∑ k : Fin 5, if bit e.mask k then v b k else 0) := by
      have hsum : (∑ k : Fin 5, if bit e.mask k then a k else 0) =
          ∑ b : Fin 5, lam b * (∑ k : Fin 5, if bit e.mask k then v b k else 0) := by
        have hstep : ∀ k : Fin 5, (if bit e.mask k then a k else 0) =
            ∑ b : Fin 5, lam b * (if bit e.mask k then v b k else 0) := by
          intro k
          by_cases hk : bit e.mask k
          · simp [hk, a, v, ha_eq k]
          · simp [hk]
        simp_rw [hstep, Finset.mul_sum]
        exact Finset.sum_comm
      calc (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then a k else 0)
          = (∑ b : Fin 5, lam b) * ((1 : ℚ) / 2) -
            ∑ b : Fin 5, lam b * (∑ k : Fin 5, if bit e.mask k then v b k else 0) := by
              rw [hlam1, one_mul, hsum]
        _ = ∑ b : Fin 5, lam b * ((1 : ℚ) / 2 - ∑ k : Fin 5, if bit e.mask k then v b k else 0) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro b _; ring
    refine ⟨?_, hnot, ?_, ?_⟩
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hlam0 b) (Nat.cast_nonneg _)
    · dsimp only
      change 0 ≤ (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then a k else 0)
      rw [hrem_lin]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hlam0 b) (hrem_b b).1
    · dsimp only
      change (1 : ℚ) / 2 - ∑ k : Fin 5, (if bit e.mask k then a k else 0) ≤ a e.piv
      rw [hrem_lin]
      dsimp only [a]
      rw [ha_eq e.piv]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hrem_b b).2 (hlam0 b)
  · -- Strict positivity of total weight via pivot 1
    have hge : (entries.map (fun e =>
        if e.piv == 1 then a 1 * (∑ b : Fin 5, lam b * (e.w b : ℚ)) else 0)).sum ≤
        (L.map (fun e => a e.2.1 * e.2.2)).sum := by
      dsimp [L]
      rw [List.map_map]
      have hle : ∀ (l : List CertEntry),
          (l.map (fun e => if e.piv == 1 then a 1 * (∑ b : Fin 5, lam b * (e.w b : ℚ)) else 0)).sum ≤
          (l.map (fun e => a e.piv * (∑ b : Fin 5, lam b * (e.w b : ℚ)))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhd : (if hd.piv == 1 then a 1 * (∑ b : Fin 5, lam b * (hd.w b : ℚ)) else 0) ≤
              a hd.piv * (∑ b : Fin 5, lam b * (hd.w b : ℚ)) := by
            split_ifs with h1
            · have hp1 : hd.piv = 1 := beq_iff_eq.mp h1
              rw [hp1]
            · apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              exact Finset.sum_nonneg (fun b _ => mul_nonneg (hlam0 b) (Nat.cast_nonneg _))
          linarith
      exact hle entries
    have hsum1 : (entries.map (fun e =>
        if e.piv == 1 then a 1 * (∑ b : Fin 5, lam b * (e.w b : ℚ)) else 0)).sum =
        a 1 * ∑ b : Fin 5, lam b *
          ((entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
      have hpull : ∀ l : List CertEntry,
          (l.map (fun e => if e.piv == 1 then a 1 * (∑ b : Fin 5, lam b * (e.w b : ℚ)) else 0)).sum =
          a 1 * ∑ b : Fin 5, lam b * ((l.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          by_cases h1 : hd.piv == 1
          · simp only [h1, if_true]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; apply Finset.sum_congr rfl; intro b _; ring
          · simp [h1]
      exact hpull entries
    have hpos_b : ∀ b : Fin 5, 1 ≤ ((entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
      intro b
      have hb := List.all_eq_true.mp hP b (List.mem_finRange b)
      simp only [decide_eq_true_eq] at hb
      have hfold : entries.foldl (fun acc e => if e.piv == 1 then acc + e.w b else acc) 0 =
          (entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum := by
        have hstep : ∀ acc (e : CertEntry),
            (if e.piv == 1 then acc + e.w b else acc) = acc + (if e.piv == 1 then e.w b else 0) := by
          intro acc e; split_ifs <;> omega
        simp_rw [hstep]
        rw [foldl_nat_add_eq_sum, zero_add]
      rw [hfold] at hb
      have hb1 : (1 : ℕ) ≤ (entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum := hb
      have hcast : ∀ l : List CertEntry,
          (((l.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℕ) : ℚ) =
          (l.map (fun e => if e.piv == 1 then (e.w b : ℚ) else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
          split_ifs <;> simp
      rw [← hcast entries]
      exact (Nat.one_le_cast (α := ℚ)).mpr hb1
    have hinner_ge : 1 ≤ ∑ b : Fin 5, lam b *
        ((entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
      calc (1 : ℚ) = ∑ b : Fin 5, lam b * 1 := by simp [hlam1]
        _ ≤ ∑ b : Fin 5, lam b * ((entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
            apply Finset.sum_le_sum; intro b _
            exact mul_le_mul_of_nonneg_left (hpos_b b) (hlam0 b)
    have hpos_lhs : 0 < a 1 * ∑ b : Fin 5, lam b *
        ((entries.map (fun e => if e.piv == 1 then e.w b else 0)).sum : ℚ) := by
      have ha1 : 0 < a 1 := ha1_pos
      nlinarith
    linarith
  · -- Symmetrized pair excess ≤ 0 for all i < j
    intro i j hij
    dsimp [L]
    rw [List.map_map]
    -- Expand linearity of 5 * incRat a - a piv = ∑ c, lam c * (dInt c / 120)
    have hlin_e : ∀ e : CertEntry,
        5 * incRat a e.mask e.piv i j - a e.piv =
          ∑ c : Fin 5, lam c * ((dInt corners c e i j : ℚ) / 120) := by
      intro e
      rw [incRat_linear lam hlam1 v a ha_eq e.mask e.piv i j]
      have hap : a e.piv = ∑ c : Fin 5, lam c * v c e.piv := ha_eq e.piv
      rw [hap]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [dInt_eq_rat corners c e i j]
      dsimp [v]; ring
    have hbilin : (entries.map (fun e =>
        (∑ b : Fin 5, lam b * (e.w b : ℚ)) *
          (5 * incRat a e.mask e.piv i j - a e.piv))).sum =
        ∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
          ((entries.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum) := by
      simp_rw [hlin_e]
      have hpull : ∀ l : List CertEntry,
          (l.map (fun e => (∑ b : Fin 5, lam b * (e.w b : ℚ)) *
            (∑ c : Fin 5, lam c * ((dInt corners c e i j : ℚ) / 120)))).sum =
          ∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((l.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rw [Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro c _; ring
      exact hpull entries
    change (entries.map (fun e =>
      (∑ b : Fin 5, lam b * (e.w b : ℚ)) *
        (5 * incRat a e.mask e.piv i j - a e.piv))).sum ≤ 0
    rw [hbilin]
    -- Symmetrize the double sum over (b, c)
    have hsym_eq : 2 * (∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
          ((entries.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum)) =
        ∑ b : Fin 5, ∑ c : Fin 5, (lam b * lam c / 120) *
          (((entries.map (fun e => (e.w b : ℤ) * dInt corners c e i j +
            (e.w c : ℤ) * dInt corners b e i j)).sum : ℤ) : ℚ) := by
      have hswap : (∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((entries.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum)) =
          ∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((entries.map (fun e => (e.w c : ℚ) * ((dInt corners b e i j : ℚ) / 120))).sum) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _; ring
      have h2 : 2 * (∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((entries.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum)) =
          (∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((entries.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum)) +
          (∑ b : Fin 5, ∑ c : Fin 5, lam b * lam c *
            ((entries.map (fun e => (e.w c : ℚ) * ((dInt corners b e i j : ℚ) / 120))).sum)) := by
        conv_lhs => rw [two_mul]
        rw [hswap]
      rw [h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      have hmap : ∀ l : List CertEntry,
          lam b * lam c * (l.map (fun e => (e.w b : ℚ) * ((dInt corners c e i j : ℚ) / 120))).sum +
          lam b * lam c * (l.map (fun e => (e.w c : ℚ) * ((dInt corners b e i j : ℚ) / 120))).sum =
          (lam b * lam c / 120) *
            ((l.map (fun e => (e.w b : ℤ) * dInt corners c e i j +
              (e.w c : ℤ) * dInt corners b e i j)).sum : ℚ) := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          linarith
      exact hmap entries
    have hnonpos : ∑ b : Fin 5, ∑ c : Fin 5, (lam b * lam c / 120) *
        (((entries.map (fun e => (e.w b : ℤ) * dInt corners c e i j +
          (e.w c : ℤ) * dInt corners b e i j)).sum : ℤ) : ℚ) ≤ 0 := by
      apply Finset.sum_nonpos; intro b _
      apply Finset.sum_nonpos; intro c _
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact div_nonneg (mul_nonneg (hlam0 b) (hlam0 c)) (by norm_num)
      · have hbc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp hE b (List.mem_finRange b)) c (List.mem_finRange c))
          i (List.mem_finRange i)) j (List.mem_finRange j)
        simp only [hij, if_true, decide_eq_true_eq] at hbc
        have hfold : entries.foldl (fun acc e =>
            acc + (e.w b : ℤ) * dInt corners c e i j +
              (e.w c : ℤ) * dInt corners b e i j) 0 =
            (entries.map (fun e => (e.w b : ℤ) * dInt corners c e i j +
              (e.w c : ℤ) * dInt corners b e i j)).sum := by
          have hstep : ∀ acc (e : CertEntry),
              acc + (e.w b : ℤ) * dInt corners c e i j + (e.w c : ℤ) * dInt corners b e i j =
              acc + ((e.w b : ℤ) * dInt corners c e i j + (e.w c : ℤ) * dInt corners b e i j) := by
            intro acc e; ring
          simp_rw [hstep]
          rw [foldl_add_eq_sum, zero_add]
        rw [hfold] at hbc
        exact_mod_cast hbc
    linarith

/-
## Part 4: The 5 Integer Cell Certificates (Cells 0, 1, 2, 3, 5) + Closed-Form Cell 4
-/

private def corners0 : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![24, 24, 24, 24, 24]
  | ⟨1, _⟩ => ![30, 30, 20, 20, 20]
  | ⟨2, _⟩ => ![30, 30, 30, 15, 15]
  | ⟨3, _⟩ => ![30, 30, 30, 30, 0]
  | ⟨4, _⟩ => ![40, 20, 20, 20, 20]

private def entries0 : List CertEntry := [
  ⟨6, ⟨0, by decide⟩, 0, 12920738648584518740, 99552906294502378800, 0, 0⟩,
  ⟨10, ⟨0, by decide⟩, 0, 0, 262619933174070195960, 0, 0⟩,
  ⟨18, ⟨0, by decide⟩, 0, 49481515006108394260, 7324140930219806820, 0, 0⟩,
  ⟨12, ⟨0, by decide⟩, 0, 0, 253203043709726235315, 0, 38198515398134106480⟩,
  ⟨20, ⟨0, by decide⟩, 0, 0, 8555503774803374145, 0, 0⟩,
  ⟨24, ⟨0, by decide⟩, 58150546281296305248, 0, 55455372624235246800, 0, 42727754411261213660⟩,
  ⟨5, ⟨1, by decide⟩, 4741146046595556792, 0, 0, 0, 0⟩,
  ⟨9, ⟨1, by decide⟩, 0, 54772973179930640870, 0, 248275964086493500470, 0⟩,
  ⟨17, ⟨1, by decide⟩, 152104014389436908256, 0, 128324334782837175840, 9040023053916233850, 0⟩,
  ⟨12, ⟨1, by decide⟩, 224353434171059334852, 167021386662429519650, 0, 282080928351781909050, 201104275925356900560⟩,
  ⟨20, ⟨1, by decide⟩, 70085196518764041480, 0, 0, 67314236188611725520, 0⟩,
  ⟨24, ⟨1, by decide⟩, 224142000372344192916, 0, 48278991625960221870, 141778627796453607960, 192780408568961629800⟩,
  ⟨3, ⟨2, by decide⟩, 0, 0, 0, 97346359917072332670, 273230242176981087780⟩,
  ⟨9, ⟨2, by decide⟩, 305637567656570056248, 0, 0, 0, 356950154390738284540⟩,
  ⟨17, ⟨2, by decide⟩, 121982396695263846000, 0, 121647331306549449315, 150818650850369841810, 537995501780710359680⟩,
  ⟨10, ⟨2, by decide⟩, 0, 3578088256450493870, 0, 67720881849628143150, 25310347846624360680⟩,
  ⟨18, ⟨2, by decide⟩, 42895735962933235308, 151347386871537926250, 264243995634772575195, 63948041312800341720, 336963628073460065220⟩,
  ⟨24, ⟨2, by decide⟩, 171495479996777656116, 0, 0, 0, 0⟩,
  ⟨3, ⟨3, by decide⟩, 402861511471827795888, 407455511102545658290, 417493142589380341380, 0, 656237913802561122820⟩,
  ⟨5, ⟨3, by decide⟩, 0, 155520738420370700670, 89686137515100201600, 131262277501412067240, 31554009475004913180⟩,
  ⟨17, ⟨3, by decide⟩, 0, 181612947812423918280, 222446106689620598265, 0, 328457834028378204500⟩,
  ⟨6, ⟨3, by decide⟩, 169127074078247911068, 110364006769878279160, 115448558258056136175, 150818650850369841810, 257534752380952455560⟩,
  ⟨18, ⟨3, by decide⟩, 113275200642203465604, 174854466639102225830, 0, 0, 291168967583972087000⟩,
  ⟨20, ⟨3, by decide⟩, 0, 86294731856637757260, 226042416477604854855, 0, 53286224634762025220⟩,
  ⟨3, ⟨4, by decide⟩, 148371356304946800972, 13854063292350098110, 92966673771085908090, 32081715348425093850, 38430596326325223000⟩,
  ⟨5, ⟨4, by decide⟩, 411104319772278321468, 323047447505752131510, 332572577642234272575, 538043764849825765890, 404946317202117082320⟩,
  ⟨9, ⟨4, by decide⟩, 93511851461658722568, 234302252364121820770, 59548396425705904950, 183150730902750687900, 199496656938517810020⟩,
  ⟨6, ⟨4, by decide⟩, 289490617566866834100, 110799316281236304570, 329929858765759959120, 0, 146985748079473651580⟩,
  ⟨10, ⟨4, by decide⟩, 62775837626949479220, 37913860335784268440, 140709634082851044480, 19219897597354394190, 0⟩,
  ⟨12, ⟨4, by decide⟩, 82171952957933682816, 7903038498304264460, 18386516305214598840, 0, 345207642695649264260⟩
]

private def corners1 : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![30, 30, 20, 20, 20]
  | ⟨1, _⟩ => ![30, 30, 30, 15, 15]
  | ⟨2, _⟩ => ![30, 30, 30, 30, 0]
  | ⟨3, _⟩ => ![40, 20, 20, 20, 20]
  | ⟨4, _⟩ => ![60, 60, 0, 0, 0]

private def entries1 : List CertEntry := [
  ⟨2, ⟨0, by decide⟩, 163367912308631104, 193710540593305989, 240820339260686712, 119755715515539012, 999991986899655840⟩,
  ⟨6, ⟨0, by decide⟩, 0, 0, 0, 64044320469978064, 106708520544179844⟩,
  ⟨10, ⟨0, by decide⟩, 54752816622239466, 64614553134901401, 201821413355415510, 0, 347594000207422428⟩,
  ⟨18, ⟨0, by decide⟩, 51024536921616748, 0, 1080381104733018, 0, 0⟩,
  ⟨12, ⟨0, by decide⟩, 53553007161544002, 63894100043929044, 11507282932825542, 79738654556107196, 48978828643063068⟩,
  ⟨20, ⟨0, by decide⟩, 0, 70611282143606436, 0, 12169562525246868, 0⟩,
  ⟨24, ⟨0, by decide⟩, 42586413608749630, 0, 0, 0, 0⟩,
  ⟨28, ⟨0, by decide⟩, 105665363244124878, 43197347331473553, 0, 135324293243892188, 319921340504882160⟩,
  ⟨1, ⟨1, by decide⟩, 0, 0, 0, 0, 0⟩,
  ⟨5, ⟨1, by decide⟩, 119599992271595844, 0, 0, 342465659024941644, 0⟩,
  ⟨9, ⟨1, by decide⟩, 82429403812636036, 0, 0, 288954295893265612, 0⟩,
  ⟨17, ⟨1, by decide⟩, 134663272754958572, 23052642398696427, 58027422566195232, 115840387132814524, 0⟩,
  ⟨12, ⟨1, by decide⟩, 0, 72575335948644840, 0, 68292300976275004, 0⟩,
  ⟨20, ⟨1, by decide⟩, 0, 0, 0, 0, 0⟩,
  ⟨24, ⟨1, by decide⟩, 0, 0, 0, 0, 21306168940522800⟩,
  ⟨28, ⟨1, by decide⟩, 7837413102417822, 0, 113724495520439796, 0, 0⟩,
  ⟨9, ⟨2, by decide⟩, 53897281864247465, 94006819227007968, 148416371585389326, 0, 545661934620633468⟩,
  ⟨17, ⟨2, by decide⟩, 27242106550693813, 117189246075476586, 79666755220176630, 144868236621482044, 452621655353894088⟩,
  ⟨10, ⟨2, by decide⟩, 81328149385690141, 117588999188790, 129328879171750836, 0, 0⟩,
  ⟨18, ⟨2, by decide⟩, 20060289412230517, 0, 202109794247881662, 0, 0⟩,
  ⟨5, ⟨3, by decide⟩, 111017071303672709, 109479008862306972, 315834289768321458, 0, 0⟩,
  ⟨17, ⟨3, by decide⟩, 136410139114616103, 115418255107788807, 247084673403108762, 205021824071568740, 431315486413371288⟩,
  ⟨6, ⟨3, by decide⟩, 185163906231069557, 28327842272427234, 193391250740616426, 0, 471897342890062596⟩,
  ⟨18, ⟨3, by decide⟩, 176703125841640063, 174819758072129706, 34691876064949530, 227769610088489396, 0⟩,
  ⟨5, ⟨4, by decide⟩, 23566027793617723, 0, 26112487862229072, 0, 589504637313107352⟩,
  ⟨9, ⟨4, by decide⟩, 41516057780710699, 10710626088131031, 0, 73383091413009580, 0⟩,
  ⟨6, ⟨4, by decide⟩, 170628757888642181, 377755999794401904, 348331819466628798, 203430485037995660, 1371962246233732464⟩,
  ⟨10, ⟨4, by decide⟩, 80681287392747821, 91433433083666118, 0, 0, 1061018079376658688⟩
]

private def corners2 : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![30, 30, 30, 15, 15]
  | ⟨1, _⟩ => ![30, 30, 30, 30, 0]
  | ⟨2, _⟩ => ![40, 20, 20, 20, 20]
  | ⟨3, _⟩ => ![60, 30, 30, 0, 0]
  | ⟨4, _⟩ => ![60, 60, 0, 0, 0]

private def entries2 : List CertEntry := [
  ⟨2, ⟨0, by decide⟩, 432503333273664, 0, 4182442609935592, 0, 33147579472786740⟩,
  ⟨4, ⟨0, by decide⟩, 7991950427878254, 6453023122344378, 5314207115202076, 0, 10659688573554876⟩,
  ⟨6, ⟨0, by decide⟩, 6280665540227940, 1019337172332258, 2551055197815824, 2586091567217430, 14877423976054392⟩,
  ⟨10, ⟨0, by decide⟩, 6426576594877035, 879707464145760, 3555605964336880, 468318118665660, 1227802600463064⟩,
  ⟨18, ⟨0, by decide⟩, 4781989916650575, 0, 4061489173702436, 682690493101422, 0⟩,
  ⟨12, ⟨0, by decide⟩, 807194451886575, 185599775558454, 2968368608510948, 0, 1217126954513328⟩,
  ⟨20, ⟨0, by decide⟩, 189843739968855, 0, 2385197518995400, 0, 12983137716288192⟩,
  ⟨24, ⟨0, by decide⟩, 572493563838996, 1825606638859488, 2945425845981032, 0, 0⟩,
  ⟨26, ⟨0, by decide⟩, 0, 86694042101070, 0, 975834241158636, 18132014142432936⟩,
  ⟨28, ⟨0, by decide⟩, 5611524083804733, 1550869665299736, 0, 2325008393563194, 4482392766841608⟩,
  ⟨1, ⟨1, by decide⟩, 0, 5568637116347778, 0, 9156059955165360, 0⟩,
  ⟨9, ⟨1, by decide⟩, 1305487801487826, 0, 4953508174296772, 629605740822576, 23642826289843068⟩,
  ⟨17, ⟨1, by decide⟩, 6478641561659838, 884386005996600, 4893040884288296, 2550856748748918, 11876815528068204⟩,
  ⟨12, ⟨1, by decide⟩, 1883980403719092, 4716553681486188, 1317626674342128, 699728250231900, 3254590166378544⟩,
  ⟨20, ⟨1, by decide⟩, 0, 1065772887256560, 0, 729773884776900, 4482392766841608⟩,
  ⟨28, ⟨1, by decide⟩, 862782947289384, 0, 7080419414826404, 0, 6727939101923460⟩,
  ⟨1, ⟨2, by decide⟩, 0, 0, 0, 5166516140059962, 0⟩,
  ⟨9, ⟨2, by decide⟩, 5905861990674222, 3105049118916042, 2294694158642668, 0, 5867805073636248⟩,
  ⟨17, ⟨2, by decide⟩, 1863676925574300, 0, 1008700407226400, 0, 3253105658246628⟩,
  ⟨10, ⟨2, by decide⟩, 0, 0, 0, 0, 0⟩,
  ⟨18, ⟨2, by decide⟩, 0, 0, 0, 0, 7862141885600856⟩,
  ⟨26, ⟨2, by decide⟩, 4353928284449736, 1467485411515236, 2493697839645536, 0, 366096819196080⟩,
  ⟨17, ⟨3, by decide⟩, 785996628169959, 1522367364568848, 0, 0, 8389611477940272⟩,
  ⟨6, ⟨3, by decide⟩, 0, 1934026144993494, 4198252249535896, 0, 4199108890208076⟩,
  ⟨9, ⟨4, by decide⟩, 1163023576924803, 0, 1815432803958024, 0, 0⟩,
  ⟨6, ⟨4, by decide⟩, 10305166479685488, 7294152525286944, 6682221102909120, 0, 0⟩
]

private def corners3 : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![30, 30, 30, 30, 0]
  | ⟨1, _⟩ => ![40, 20, 20, 20, 20]
  | ⟨2, _⟩ => ![60, 20, 20, 20, 0]
  | ⟨3, _⟩ => ![60, 30, 30, 0, 0]
  | ⟨4, _⟩ => ![60, 60, 0, 0, 0]

private def entries3 : List CertEntry := [
  ⟨2, ⟨0, by decide⟩, 134821011123921, 205446137609152, 1005331045060868, 0, 1348298791506036⟩,
  ⟨4, ⟨0, by decide⟩, 549111700640949, 218489763388416, 1070214025295876, 0, 655981348466046⟩,
  ⟨8, ⟨0, by decide⟩, 322981033105314, 194037595414004, 781300417677214, 229643778188256, 425590093578174⟩,
  ⟨6, ⟨0, by decide⟩, 0, 0, 0, 938696360651577, 0⟩,
  ⟨10, ⟨0, by decide⟩, 184524803977158, 203945765331024, 0, 20017147441473, 0⟩,
  ⟨18, ⟨0, by decide⟩, 0, 0, 0, 0, 90373402866⟩,
  ⟨12, ⟨0, by decide⟩, 37173059033910, 0, 0, 1343170056525681, 0⟩,
  ⟨20, ⟨0, by decide⟩, 0, 0, 0, 0, 0⟩,
  ⟨24, ⟨0, by decide⟩, 63903802524774, 10117756079184, 404473695874104, 0, 0⟩,
  ⟨22, ⟨0, by decide⟩, 84116108731260, 105396677120988, 326225542035082, 225570899237970, 0⟩,
  ⟨26, ⟨0, by decide⟩, 50704902392661, 103473254943640, 261424990408366, 1209050664074790, 114102245009418⟩,
  ⟨28, ⟨0, by decide⟩, 164897520804945, 151565808246120, 147322745398948, 0, 0⟩,
  ⟨1, ⟨1, by decide⟩, 0, 0, 0, 3198913156336947, 0⟩,
  ⟨17, ⟨1, by decide⟩, 445348072423299, 467196715173136, 595164481903736, 585870320946651, 809956744516752⟩,
  ⟨12, ⟨1, by decide⟩, 78000432603621, 0, 0, 0, 0⟩,
  ⟨28, ⟨1, by decide⟩, 300098071104744, 0, 0, 239355146066796, 695764126104468⟩,
  ⟨1, ⟨2, by decide⟩, 0, 0, 0, 2089974626626659, 0⟩,
  ⟨17, ⟨2, by decide⟩, 31057382906271, 0, 0, 1313677287670875, 0⟩,
  ⟨10, ⟨2, by decide⟩, 344939377177401, 0, 32537442730356, 182903013574158, 817587244259868⟩,
  ⟨26, ⟨2, by decide⟩, 0, 0, 340631667865696, 0, 0⟩,
  ⟨1, ⟨3, by decide⟩, 0, 12699328311112, 0, 1803506343651315, 0⟩,
  ⟨17, ⟨3, by decide⟩, 564786720096, 137523569297008, 0, 910614115468917, 0⟩,
  ⟨6, ⟨3, by decide⟩, 108603352465776, 0, 944268836798588, 1363628703825045, 728639161312242⟩,
  ⟨22, ⟨3, by decide⟩, 0, 71825073700328, 0, 735668132714460, 364358382039288⟩
]

private def corners5 : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![30, 30, 30, 15, 15]
  | ⟨1, _⟩ => ![30, 30, 30, 30, 0]
  | ⟨2, _⟩ => ![40, 40, 40, 0, 0]
  | ⟨3, _⟩ => ![60, 30, 30, 0, 0]
  | ⟨4, _⟩ => ![60, 60, 0, 0, 0]

private def entries5 : List CertEntry := [
  ⟨2, ⟨0, by decide⟩, 65360298840, 59925306846, 41135966080, 21958689552, 750548058528⟩,
  ⟨4, ⟨0, by decide⟩, 145697528778, 129816089076, 68593102872, 31816220604, 272656298868⟩,
  ⟨10, ⟨0, by decide⟩, 107354566701, 51370979190, 0, 10979344776, 0⟩,
  ⟨18, ⟨0, by decide⟩, 105726089937, 0, 0, 10979344776, 0⟩,
  ⟨12, ⟨0, by decide⟩, 44664000099, 13611844986, 0, 0, 0⟩,
  ⟨20, ⟨0, by decide⟩, 43596430197, 23109543516, 24036837528, 0, 0⟩,
  ⟨26, ⟨0, by decide⟩, 0, 0, 29164225032, 0, 77225840244⟩,
  ⟨28, ⟨0, by decide⟩, 56639987352, 47821038900, 0, 10979344776, 123267062748⟩,
  ⟨1, ⟨1, by decide⟩, 0, 0, 0, 0, 87339887208⟩,
  ⟨4, ⟨1, by decide⟩, 171913167924, 152840509608, 0, 0, 0⟩,
  ⟨9, ⟨1, by decide⟩, 70829580300, 88077132072, 2751176216, 0, 168443105880⟩,
  ⟨17, ⟨1, by decide⟩, 0, 94543679526, 0, 0, 0⟩,
  ⟨12, ⟨1, by decide⟩, 26596527924, 0, 0, 21958689552, 244286135904⟩,
  ⟨20, ⟨1, by decide⟩, 0, 0, 30535288232, 21958689552, 123267062748⟩,
  ⟨25, ⟨1, by decide⟩, 54759634227, 35272409550, 14125821256, 0, 104213192988⟩,
  ⟨28, ⟨1, by decide⟩, 85180141263, 71375537922, 0, 0, 28370162964⟩,
  ⟨1, ⟨2, by decide⟩, 18717355050, 0, 0, 0, 0⟩,
  ⟨2, ⟨2, by decide⟩, 12942484026, 0, 62712801424, 0, 0⟩,
  ⟨9, ⟨2, by decide⟩, 0, 3037506888, 0, 2243627448, 0⟩,
  ⟨17, ⟨2, by decide⟩, 9071115324, 1543353780, 0, 0, 136514613912⟩,
  ⟨10, ⟨2, by decide⟩, 0, 0, 0, 0, 200049647568⟩,
  ⟨18, ⟨2, by decide⟩, 29853481452, 0, 0, 0, 141856802688⟩,
  ⟨25, ⟨2, by decide⟩, 11482158711, 0, 0, 0, 195666795852⟩,
  ⟨26, ⟨2, by decide⟩, 5018735085, 0, 129726560, 0, 206918196⟩
]

private lemma cell0_ok :
    checkTemplates corners0 entries0 = true ∧
    checkPivotOnePos entries0 = true ∧
    checkSymExcess corners0 entries0 = true := by
  exact ⟨by decide, by decide, by decide⟩

private lemma cell1_ok :
    checkTemplates corners1 entries1 = true ∧
    checkPivotOnePos entries1 = true ∧
    checkSymExcess corners1 entries1 = true := by
  exact ⟨by decide, by decide, by decide⟩

private lemma cell2_ok :
    checkTemplates corners2 entries2 = true ∧
    checkPivotOnePos entries2 = true ∧
    checkSymExcess corners2 entries2 = true := by
  exact ⟨by decide, by decide, by decide⟩

private lemma cell3_ok :
    checkTemplates corners3 entries3 = true ∧
    checkPivotOnePos entries3 = true ∧
    checkSymExcess corners3 entries3 = true := by
  exact ⟨by decide, by decide, by decide⟩

private lemma cell5_ok :
    checkTemplates corners5 entries5 = true ∧
    checkPivotOnePos entries5 = true ∧
    checkSymExcess corners5 entries5 = true := by
  exact ⟨by decide, by decide, by decide⟩

/-- **Closed-form Cell 4 (`a 0 + a 4 ≥ 1/2`):**
Give `([0], j)` weight `4 * a_j` and `({1,2,3,4} \ {j}, j)` weight `1 * a_j` for `j ∈ {1,2,3,4}`.
Total weight `5 * (1 - a_0) > 0` everywhere (fixing the `a_1 = a_2` zero-weight face). -/
private lemma cell4_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hsort : ∀ i j : Fin 5, i ≤ j →
      ((Finset.univ.filter (fun v => col v = j)).card : ℚ) / (Fintype.card V : ℚ) ≤
      ((Finset.univ.filter (fun v => col v = i)).card : ℚ) / (Fintype.card V : ℚ))
    (ha0_lt : ((Finset.univ.filter (fun v => col v = 0)).card : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (h04 : (1 : ℚ) / 2 ≤
      ((Finset.univ.filter (fun v => col v = 0)).card : ℚ) / (Fintype.card V : ℚ) +
      ((Finset.univ.filter (fun v => col v = 4)).card : ℚ) / (Fintype.card V : ℚ)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      5 * (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let a : Fin 5 → ℚ := fun k =>
    ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ)
  have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 1 := by
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
    have hcard : ∑ k : Fin 5, (Finset.univ.filter (fun v => col v = k)).card = Fintype.card V := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset (Fin 5)) col
    have hcardq : ∑ k : Fin 5, ((Finset.univ.filter (fun v => col v = k)).card : ℚ) =
        (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have h1 : ∑ k : Fin 5, a k = 1 := by
      dsimp [a]; rw [← Finset.sum_div, hcardq, div_self hn_pos.ne']
    simpa [Fin.sum_univ_five] using h1
  have h01 : a 1 ≤ a 0 := hsort 0 1 (by decide)
  have h12 : a 2 ≤ a 1 := hsort 1 2 (by decide)
  have h23 : a 3 ≤ a 2 := hsort 2 3 (by decide)
  have h34 : a 4 ≤ a 3 := hsort 3 4 (by decide)
  have ha4_nn : 0 ≤ a 4 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Note: 3 * a 0 ≥ 1 because a 0 + a 4 ≥ 1/2 => 4 * a 4 ≥ 2 - 4 * a 0, and 1 = a 0 + a 1 + a 2 + a 3 + a 4 ≥ a 0 + 4 * a 4
  have h3a0 : (1 : ℚ) ≤ 3 * a 0 := by linarith
  -- Bitmasks: {0}=1, {2,3,4}=28, {1,3,4}=26, {1,2,4}=22, {1,2,3}=14
  let L : List (ℕ × Fin 5 × ℚ) := [
    (1, 1, 4), (1, 2, 4), (1, 3, 4), (1, 4, 4),
    (28, 1, 1), (26, 2, 1), (22, 3, 1), (14, 4, 1)
  ]
  apply exists_sparse_half_of_template_mix G hn col hcol L
  · intro e he
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_five, bit] <;>
      dsimp [a] at hsum h01 h12 h23 h34 ha4_nn ha0_lt h04 <;>
      linarith
  · simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [a] at hsum ha0_lt
    linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ < _) hij)
    all_goals
      simp [L, incRat, bit, Fin.sum_univ_five]
      dsimp [a] at hsum h01 h12 h23 h34 ha4_nn ha0_lt h04 h3a0
      linarith

/-
## Part 5: Main Theorems
-/

/-- **Theorem 1 (5-Colorable Sparse Half — Arbitrary `n`, Even with Triangles):**
Every finite graph `G` admitting a proper 5-coloring has a subset `S` of size `⌊n/2⌋`
with `5 * e(G[S]) ≤ e(G)`. -/
private theorem five_colorable_sparse_half {V : Type} [Fintype V]
    (G : SimpleGraph V) (col : V → Fin 5)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      5 * (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨∅, by simp [hn0], ?_⟩
    have h0 : (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G ∅
      simp at h2; omega
    rw [h0]; simp
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
  -- Permute colors so class sizes are non-increasing: a 0 ≥ a 1 ≥ a 2 ≥ a 3 ≥ a 4
  let raw : Fin 5 → ℚ := fun k =>
    ((Finset.univ.filter (fun v => col v = k)).card : ℚ) / (Fintype.card V : ℚ)
  let σ : Equiv.Perm (Fin 5) := Tuple.sort (fun k => OrderDual.toDual (raw k))
  let col' : V → Fin 5 := fun v => σ.symm (col v)
  have hcol' : ∀ u v, G.Adj u v → col' u ≠ col' v := by
    intro u v hadj heq
    exact hcol u v hadj (σ.symm.injective heq)
  let a : Fin 5 → ℚ := fun k =>
    ((Finset.univ.filter (fun v => col' v = k)).card : ℚ) / (Fintype.card V : ℚ)
  have ha_raw : ∀ k : Fin 5, a k = raw (σ k) := by
    intro k
    dsimp [a, raw, col']
    congr 1; congr 1; congr 1
    ext v
    simp [Equiv.symm_apply_eq]
  have hsort : ∀ i j : Fin 5, i ≤ j → a j ≤ a i := by
    intro i j hij
    rw [ha_raw i, ha_raw j]
    have hmono := Tuple.monotone_sort (fun k => OrderDual.toDual (raw k)) hij
    exact hmono
  have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 1 := by
    have hcard : ∑ k : Fin 5, (Finset.univ.filter (fun v => col' v = k)).card = Fintype.card V := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset (Fin 5)) col'
    have hcardq : ∑ k : Fin 5, ((Finset.univ.filter (fun v => col' v = k)).card : ℚ) =
        (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have h1 : ∑ k : Fin 5, a k = 1 := by
      dsimp [a]; rw [← Finset.sum_div, hcardq, div_self hn_pos.ne']
    simpa [Fin.sum_univ_five] using h1
  have h01 : a 1 ≤ a 0 := hsort 0 1 (by decide)
  have h12 : a 2 ≤ a 1 := hsort 1 2 (by decide)
  have h23 : a 3 ≤ a 2 := hsort 2 3 (by decide)
  have h34 : a 4 ≤ a 3 := hsort 3 4 (by decide)
  have ha4_nn : 0 ≤ a 4 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Trivial case: largest color class has size ≥ n/2
  by_cases ha0_ge : (1 : ℚ) / 2 ≤ a 0
  · let C0 := Finset.univ.filter (fun v => col' v = 0)
    have hC0_ge : Fintype.card V / 2 ≤ C0.card := by
      have h1 : (Fintype.card V : ℚ) / 2 ≤ (C0.card : ℚ) := by
        dsimp [a, C0] at ha0_ge ⊢
        have h1' := (le_div_iff₀ hn_pos).mp ha0_ge
        linarith
      have h2 : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) / 2 := by
        have hk : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
        have hkq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
          exact_mod_cast hk
        linarith
      have h3 : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (C0.card : ℚ) := le_trans h2 h1
      exact_mod_cast h3
    obtain ⟨S, hSC0, hScard⟩ := Finset.exists_subset_card_eq hC0_ge
    refine ⟨S, hScard, ?_⟩
    have hS0 : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G S
      have hsum0 : ∑ u ∈ S, (S.filter (G.Adj u)).card = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hadj
        have hu0 : col' u = 0 := (Finset.mem_filter.mp (hSC0 hu)).2
        have hv0 : col' v = 0 := (Finset.mem_filter.mp (hSC0 hv)).2
        exact hcol' u v hadj (hu0.trans hv0.symm)
      omega
    omega
  push Not at ha0_ge
  have ha1_pos : 0 < a 1 := by linarith
  -- Dispatch into the 6 simplices covering {a_0 ≥ ... ≥ a_4 ≥ 0, ∑ a = 1, a_0 < 1/2}
  by_cases h01_le : a 0 + a 1 ≤ 1 / 2
  · -- Cell 0: a0 + a1 ≤ 1/2
    let lam : Fin 5 → ℚ := ![
      -5 * a 0 - 5 * a 1 + 5 * a 2 + 5 * a 3 + 5 * a 4,
      12 * a 1 - 12 * a 2,
      8 * a 2 - 8 * a 3,
      4 * a 3 - 4 * a 4,
      6 * a 0 - 6 * a 1
    ]
    exact exists_sparse_half_of_cell_cert G hn col' hcol' corners0 entries0
      cell0_ok.1 cell0_ok.2.1 cell0_ok.2.2 lam
      (by intro b; fin_cases b <;> dsimp [lam] <;> linarith)
      (by simp [Fin.sum_univ_five, lam]; linarith)
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_five, lam, corners0] <;>
          change a _ = _ <;> linarith)
      ha1_pos
  push Not at h01_le
  by_cases h02_le : a 0 + a 2 ≤ 1 / 2
  · -- Cell 1: a0 + a1 > 1/2, a0 + a2 ≤ 1/2
    let lam : Fin 5 → ℚ := ![
      -6 * a 0 + 6 * a 1 - 6 * a 2 + 6 * a 3 + 6 * a 4,
      8 * a 2 - 8 * a 3,
      4 * a 3 - 4 * a 4,
      6 * a 0 - 6 * a 1,
      a 0 + a 1 - a 2 - a 3 - a 4
    ]
    exact exists_sparse_half_of_cell_cert G hn col' hcol' corners1 entries1
      cell1_ok.1 cell1_ok.2.1 cell1_ok.2.2 lam
      (by intro b; fin_cases b <;> dsimp [lam] <;> linarith)
      (by simp [Fin.sum_univ_five, lam]; linarith)
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_five, lam, corners1] <;>
          change a _ = _ <;> linarith)
      ha1_pos
  push Not at h02_le
  by_cases h12_ge : 1 / 2 ≤ a 1 + a 2
  · -- Cell 5: a1 + a2 ≥ 1/2 (implies a0 + a3 ≤ 1/2)
    let lam : Fin 5 → ℚ := ![
      8 * a 4,
      4 * a 3 - 4 * a 4,
      -3 * a 0 + 3 * a 1 + 3 * a 2 - 3 * a 3 - 3 * a 4,
      4 * a 0 - 4 * a 1,
      2 * a 1 - 2 * a 2
    ]
    exact exists_sparse_half_of_cell_cert G hn col' hcol' corners5 entries5
      cell5_ok.1 cell5_ok.2.1 cell5_ok.2.2 lam
      (by intro b; fin_cases b <;> dsimp [lam] <;> linarith)
      (by simp [Fin.sum_univ_five, lam]; linarith)
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_five, lam, corners5] <;>
          change a _ = _ <;> linarith)
      ha1_pos
  push Not at h12_ge
  by_cases h03_le : a 0 + a 3 ≤ 1 / 2
  · -- Cell 2: a0 + a2 > 1/2, a1 + a2 < 1/2, a0 + a3 ≤ 1/2
    let lam : Fin 5 → ℚ := ![
      -4 * a 0 + 4 * a 1 + 4 * a 2 - 4 * a 3 + 4 * a 4,
      4 * a 3 - 4 * a 4,
      3 * a 0 - 3 * a 1 - 3 * a 2 + 3 * a 3 + 3 * a 4,
      2 * a 0 - 2 * a 1 + 2 * a 2 - 2 * a 3 - 2 * a 4,
      2 * a 1 - 2 * a 2
    ]
    exact exists_sparse_half_of_cell_cert G hn col' hcol' corners2 entries2
      cell2_ok.1 cell2_ok.2.1 cell2_ok.2.2 lam
      (by intro b; fin_cases b <;> dsimp [lam] <;> linarith)
      (by simp [Fin.sum_univ_five, lam]; linarith)
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_five, lam, corners2] <;>
          change a _ = _ <;> linarith)
      ha1_pos
  push Not at h03_le
  by_cases h04_le : a 0 + a 4 ≤ 1 / 2
  · -- Cell 3: a0 + a3 > 1/2, a1 + a2 < 1/2, a0 + a4 ≤ 1/2
    let lam : Fin 5 → ℚ := ![
      -2 * a 0 + 2 * a 1 + 2 * a 2 + 2 * a 3 - 2 * a 4,
      6 * a 4,
      3 * a 0 - 3 * a 1 - 3 * a 2 + 3 * a 3 - 3 * a 4,
      4 * a 2 - 4 * a 3,
      2 * a 1 - 2 * a 2
    ]
    exact exists_sparse_half_of_cell_cert G hn col' hcol' corners3 entries3
      cell3_ok.1 cell3_ok.2.1 cell3_ok.2.2 lam
      (by intro b; fin_cases b <;> dsimp [lam] <;> linarith)
      (by simp [Fin.sum_univ_five, lam]; linarith)
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_five, lam, corners3] <;>
          change a _ = _ <;> linarith)
      ha1_pos
  · -- Cell 4: a0 + a4 > 1/2 (closed-form 8-template proof)
    exact cell4_sparse_half G hn col' hcol' hsort ha0_ge (le_of_not_ge h04_le)

/-- **Corollary 2 (Low-Density Counterexamples Have `χ(G) ≥ 6`):**
If `10 * e(G) ≤ n²` and `G` admits a proper 5-coloring, then `G` admits a half-set
`V'` (`2 * |V'| + 1 ≥ n`) with `50 * e(G[V']) ≤ n²`. -/
private theorem low_density_chromatic_ge_six {V : Type} [Fintype V]
    (G : SimpleGraph V) (he : 10 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (col : V → Fin 5) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hScard, hSle⟩ := five_colorable_sparse_half G col hcol
  refine ⟨(S : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, hScard]; omega
  · omega

/-- **Theorem 3 (Pentagon Extension Sparse Half):**
For any triangle-free graph `G` containing a pentagon `v : Fin 5 → V`, letting
`U = {u | ∀ i, ¬ G.Adj u (v i)}` and `b` = number of edges of `G` with at least one
endpoint in `U`, there exists `S : Finset V` of size `⌊n/2⌋` with
`25 * e(G[S]) ≤ 5 * e(G) + 4 * b`. -/
private theorem pentagon_extension_sparse_half {V : Type} [Fintype V]
    (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (v : Fin 5 → V) :
    let U : Finset V := Finset.univ.filter (fun u => ∀ i : Fin 5, ¬ G.Adj u (v i))
    let b : ℕ := (G.edgeFinset.filter (fun e => ∃ u ∈ U, u ∈ e)).card
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      25 * (G.induce (S : Set V)).edgeSet.ncard ≤ 5 * G.edgeSet.ncard + 4 * b := by
  classical
  intro U b
  -- For every u ∉ U, choose a pentagon neighbor index f u : Fin 5
  have hcov : ∀ u : V, u ∉ U → ∃ i : Fin 5, G.Adj u (v i) := by
    intro u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hu
    exact hu
  let f : V → Fin 5 := fun u => if h : u ∉ U then Classical.choose (hcov u h) else 0
  have hf_adj : ∀ u : V, u ∉ U → G.Adj u (v (f u)) := by
    intro u hu
    dsimp [f]; rw [dif_pos hu]; exact Classical.choose_spec (hcov u hu)
  have hf_proper : ∀ x y : V, x ∉ U → y ∉ U → G.Adj x y → f x ≠ f y := by
    intro x y hx hy hadj heq
    have hxv : G.Adj x (v (f x)) := hf_adj x hx
    have hyv : G.Adj y (v (f x)) := heq ▸ hf_adj y hy
    exact htf {x, y, v (f x)} (by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hxv
        · exact hadj.symm
        · exact absurd rfl hab
        · exact hyv
        · exact hxv.symm
        · exact hyv.symm
        · exact absurd rfl hab
      · have hxy : x ≠ y := hadj.ne
        have hxv_ne : x ≠ v (f x) := hxv.ne
        have hyv_ne : y ≠ v (f x) := hyv.ne
        simp [Finset.card_insert_of_notMem, hxy, hxv_ne, hyv_ne])
  -- Colorings g : U → Fin 5
  let colOf (g : {u // u ∈ U} → Fin 5) (u : V) : Fin 5 :=
    if h : u ∈ U then g ⟨u, h⟩ else f u
  let monoEdges (g : {u // u ∈ U} → Fin 5) : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => Sym2.lift ⟨fun x y => colOf g x = colOf g y,
      fun _ _ => propext eq_comm⟩ e)
  let badEdges : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ u ∈ U, u ∈ e)
  have hmono_sub : ∀ g, monoEdges g ⊆ badEdges := by
    intro g e he
    simp only [monoEdges, badEdges, Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    revert he
    refine Sym2.inductionOn e (fun x y he => ?_)
    have hadj : G.Adj x y := G.mem_edgeFinset.mp he.1
    have hce : colOf g x = colOf g y := he.2
    by_contra hnone
    push Not at hnone
    have hx : x ∉ U := fun h => hnone x h (Sym2.mem_mk_left x y)
    have hy : y ∉ U := fun h => hnone y h (Sym2.mem_mk_right x y)
    simp only [colOf, dif_neg hx, dif_neg hy] at hce
    exact hf_proper x y hx hy hadj hce
  -- Averaging over all g : {u // u ∈ U} → Fin 5
  have hcount_edge : ∀ e ∈ badEdges,
      5 * (Finset.univ.filter (fun g : {u // u ∈ U} → Fin 5 => e ∈ monoEdges g)).card =
        Fintype.card ({u // u ∈ U} → Fin 5) := by
    intro e he
    refine Sym2.inductionOn e (fun x y => ?_) he
    intro he
    have heG : s(x, y) ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
    have hadj : G.Adj x y := G.mem_edgeFinset.mp heG
    have hxy : x ≠ y := hadj.ne
    have hexU : ∃ u ∈ U, u ∈ s(x, y) := (Finset.mem_filter.mp he).2
    -- WLOG one endpoint is in U; pick u0 ∈ U ∩ {x, y} and other endpoint w ≠ u0
    have hmemU : x ∈ U ∨ y ∈ U := by
      rcases hexU with ⟨u, hu, huxy⟩
      rcases Sym2.mem_iff.mp huxy with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
    -- Build an explicit 5-to-1 bijection via shifting g at the chosen U-endpoint by c : Fin 5
    have hshift : ∀ (u0 : {u // u ∈ U}) (target : ({u // u ∈ U} → Fin 5) → Fin 5),
        (∀ g (c : Fin 5), target (Function.update g u0 (g u0 + c)) = target g) →
        5 * (Finset.univ.filter (fun g : {u // u ∈ U} → Fin 5 => g u0 = target g)).card =
          Fintype.card ({u // u ∈ U} → Fin 5) := by
      intro u0 target hinv
      let Good := Finset.univ.filter (fun g : {u // u ∈ U} → Fin 5 => g u0 = target g)
      have hcard_prod : (Good ×ˢ (Finset.univ : Finset (Fin 5))).card =
          Fintype.card ({u // u ∈ U} → Fin 5) := by
        let φ : ({u // u ∈ U} → Fin 5) × Fin 5 → ({u // u ∈ U} → Fin 5) :=
          fun p => Function.update p.1 u0 (p.1 u0 + p.2)
        have hbij : Finset.card (Good ×ˢ (Finset.univ : Finset (Fin 5))) =
            Finset.card (Finset.univ : Finset ({u // u ∈ U} → Fin 5)) := by
          apply Finset.card_bij (fun p _ => φ p)
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨g1, c1⟩ h1 ⟨g2, c2⟩ h2 heq
            have hg1 : g1 u0 = target g1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have hg2 : g2 u0 = target g2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            have hne_eq : ∀ z, z ≠ u0 → g1 z = g2 z := by
              intro z hz
              have := congrFun heq z
              simp [φ, Function.update_of_ne hz] at this
              exact this
            have ht1 : target (φ (g1, c1)) = target g1 := hinv g1 c1
            have ht2 : target (φ (g2, c2)) = target g2 := hinv g2 c2
            have hteq : target g1 = target g2 := by rw [← ht1, heq, ht2]
            have hg_eq : g1 = g2 := by
              funext z
              by_cases hz : z = u0
              · subst hz; rw [hg1, hg2, hteq]
              · exact hne_eq z hz
            subst hg_eq
            have hc : c1 = c2 := by
              have := congrFun heq u0
              simp [φ] at this
              exact this
            subst hc; rfl
          · intro h _
            let c : Fin 5 := h u0 - target h
            let g : {u // u ∈ U} → Fin 5 := Function.update h u0 (target h)
            have hg_inv : target g = target h := by
              have : g = Function.update h u0 (h u0 + (-c)) := by
                funext z
                by_cases hz : z = u0
                · subst hz; simp only [g, c, Function.update_self]; abel
                · simp only [g, Function.update_of_ne hz]
              rw [this]; exact hinv h (-c)
            have hg_good : g ∈ Good := by
              simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hg_inv]; simp only [g, Function.update_self]
            refine ⟨(g, c), Finset.mem_product.mpr ⟨hg_good, Finset.mem_univ c⟩, ?_⟩
            funext z
            by_cases hz : z = u0
            · subst hz; simp only [φ, g, c, Function.update_self]; abel
            · dsimp only [φ]
              rw [Function.update_of_ne hz]
              dsimp only [g]
              rw [Function.update_of_ne hz]
        rw [Finset.card_univ] at hbij
        exact hbij
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard_prod
      exact hcard_prod
    have hmem_iff : ∀ g : {u // u ∈ U} → Fin 5,
        s(x, y) ∈ monoEdges g ↔ colOf g x = colOf g y := by
      intro g; simp [monoEdges, heG]
    simp_rw [hmem_iff]
    rcases hmemU with hxU | hyU
    · have h1 := hshift ⟨x, hxU⟩ (fun g => colOf g y) (by
        intro g c
        by_cases hyU' : y ∈ U
        · have hne : (⟨y, hyU'⟩ : {u // u ∈ U}) ≠ ⟨x, hxU⟩ := by
            intro h; exact hxy (congrArg Subtype.val h).symm
          simp [colOf, dif_pos hyU', Function.update_of_ne hne]
        · simp [colOf, dif_neg hyU'])
      have hcolx : ∀ g : {u // u ∈ U} → Fin 5, colOf g x = g ⟨x, hxU⟩ := by
        intro g; simp [colOf, dif_pos hxU]
      simp_rw [hcolx]
      exact h1
    · have h1 := hshift ⟨y, hyU⟩ (fun g => colOf g x) (by
        intro g c
        by_cases hxU' : x ∈ U
        · have hne : (⟨x, hxU'⟩ : {u // u ∈ U}) ≠ ⟨y, hyU⟩ := by
            intro h; exact hxy (congrArg Subtype.val h)
          simp [colOf, dif_pos hxU', Function.update_of_ne hne]
        · simp [colOf, dif_neg hxU'])
      have hcoly : ∀ g : {u // u ∈ U} → Fin 5, colOf g y = g ⟨y, hyU⟩ := by
        intro g; simp [colOf, dif_pos hyU]
      have hswap : ∀ g : {u // u ∈ U} → Fin 5, (colOf g x = colOf g y) ↔ (g ⟨y, hyU⟩ = colOf g x) := by
        intro g; rw [hcoly g]; exact eq_comm
      simp_rw [hswap]
      exact h1
  -- Sum over all g: 5 * ∑_g (monoEdges g).card = |G_col| * b
  have hsum_mono : 5 * ∑ g : {u // u ∈ U} → Fin 5, (monoEdges g).card =
      Fintype.card ({u // u ∈ U} → Fin 5) * b := by
    have hdouble : ∑ g : {u // u ∈ U} → Fin 5, (monoEdges g).card =
        ∑ e ∈ badEdges, (Finset.univ.filter (fun g : {u // u ∈ U} → Fin 5 => e ∈ monoEdges g)).card := by
      have h1 : ∀ g, (monoEdges g).card = ∑ e ∈ badEdges, if e ∈ monoEdges g then 1 else 0 := by
        intro g
        rw [Finset.sum_boole]
        congr 1; ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hmono_sub g h, h⟩, fun h => h.2⟩
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      simp [Finset.sum_boole]
    rw [hdouble, Finset.mul_sum]
    calc ∑ e ∈ badEdges, 5 * (Finset.univ.filter (fun g => e ∈ monoEdges g)).card
        = ∑ e ∈ badEdges, Fintype.card ({u // u ∈ U} → Fin 5) :=
          Finset.sum_congr rfl (fun e he => hcount_edge e he)
      _ = badEdges.card * Fintype.card ({u // u ∈ U} → Fin 5) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card ({u // u ∈ U} → Fin 5) * b := by
          dsimp [b, badEdges]; ring
  -- Pick g0 with 5 * (monoEdges g0).card ≤ b
  have hex_g : ∃ g : {u // u ∈ U} → Fin 5, 5 * (monoEdges g).card ≤ b := by
    by_contra hno
    push Not at hno
    have hgt : Fintype.card ({u // u ∈ U} → Fin 5) * b <
        ∑ g : {u // u ∈ U} → Fin 5, 5 * (monoEdges g).card := by
      have hne : (Finset.univ : Finset ({u // u ∈ U} → Fin 5)).Nonempty :=
        ⟨fun _ => 0, Finset.mem_univ _⟩
      calc Fintype.card ({u // u ∈ U} → Fin 5) * b
          = ∑ _g : {u // u ∈ U} → Fin 5, b := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ < ∑ g : {u // u ∈ U} → Fin 5, 5 * (monoEdges g).card :=
            Finset.sum_lt_sum_of_nonempty hne (fun g _ => hno g)
    rw [← Finset.mul_sum] at hgt
    omega
  obtain ⟨g0, hg0⟩ := hex_g
  -- Delete monochromatic edges of colOf g0 to get properly 5-colored subgraph G'
  let G' : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ colOf g0 x ≠ colOf g0 y
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun x h => G.ne_of_adj h.1 rfl⟩
  }
  have hG'_col : ∀ x y, G'.Adj x y → colOf g0 x ≠ colOf g0 y := fun _ _ h => h.2
  obtain ⟨S, hScard, hSle⟩ := five_colorable_sparse_half G' (colOf g0) hG'_col
  -- Relate e(G'), e(G), e(G[S]), e(G'[S])
  have hG'_card : G'.edgeSet.ncard + (monoEdges g0).card = G.edgeSet.ncard := by
    have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, h2]
    have hdisj : Disjoint G'.edgeFinset (monoEdges g0) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      revert he1 he2
      refine Sym2.inductionOn e (fun x y he1 he2 => ?_)
      have h1' : G.Adj x y ∧ colOf g0 x ≠ colOf g0 y := G'.mem_edgeFinset.mp he1
      have h2' : colOf g0 x = colOf g0 y := (Finset.mem_filter.mp he2).2
      exact h1'.2 h2'
    have hunion : G'.edgeFinset ∪ monoEdges g0 = G.edgeFinset := by
      ext e
      refine Sym2.inductionOn e (fun x y => ?_)
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, monoEdges, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hadj
        by_cases hce : colOf g0 x = colOf g0 y
        · exact Or.inr ⟨hadj, hce⟩
        · exact Or.inl ⟨hadj, hce⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_bound : (G.induce (S : Set V)).edgeSet.ncard ≤
      (G'.induce (S : Set V)).edgeSet.ncard + (monoEdges g0).card := by
    have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have h2 : (G'.induce (S : Set V)).edgeSet.ncard = (G'.induce (S : Set V)).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, h2]
    let emb : Sym2 {x // x ∈ S} ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hsub : (G.induce (S : Set V)).edgeFinset.map emb ⊆
        (G'.induce (S : Set V)).edgeFinset.map emb ∪ monoEdges g0 := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      revert he'
      refine Sym2.inductionOn e' (fun x y he' => ?_)
      have hadj : G.Adj x.1 y.1 := (G.induce (S : Set V)).mem_edgeFinset.mp he'
      simp only [Finset.mem_union, Finset.mem_map, monoEdges, Finset.mem_filter]
      by_cases hce : colOf g0 x.1 = colOf g0 y.1
      · right
        exact ⟨G.mem_edgeFinset.mpr hadj, hce⟩
      · left
        refine ⟨s(x, y), ?_, rfl⟩
        exact (G'.induce (S : Set V)).mem_edgeFinset.mpr ⟨hadj, hce⟩
    have hle := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le ((G'.induce (S : Set V)).edgeFinset.map emb) (monoEdges g0)
    simp only [Finset.card_map] at hle hle2
    omega
  refine ⟨S, hScard, ?_⟩
  omega

/-- **Corollary 4 (Pentagon Extension Erdős 128 Bound):**
If `G` is triangle-free, contains a pentagon `v : Fin 5 → V`, and `10 * e(G) + 8 * b ≤ n²`
where `b` is the number of edges with at least one endpoint outside `⋃_i N(v_i)`, then
`G` admits a half-set `V'` (`2 * |V'| + 1 ≥ n`) with `50 * e(G[V']) ≤ n²`. -/
private theorem pentagon_extension_erdos128 {V : Type} [Fintype V]
    (G : SimpleGraph V) (htf : G.CliqueFree 3) (v : Fin 5 → V)
    (hb : 10 * G.edgeSet.ncard + 8 *
      (G.edgeFinset.filter (fun e => ∃ u ∈ Finset.univ.filter (fun u => ∀ i : Fin 5, ¬ G.Adj u (v i)),
        u ∈ e)).card ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hScard, hSle⟩ := pentagon_extension_sparse_half G htf v
  refine ⟨(S : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, hScard]; omega
  · have hSle' : 25 * (G.induce (S : Set V)).edgeSet.ncard ≤ 5 * G.edgeSet.ncard +
        4 * (G.edgeFinset.filter (fun e =>
          ∃ u ∈ Finset.univ.filter (fun u => ∀ i : Fin 5, ¬ G.Adj u (v i)), u ∈ e)).card := by
      convert hSle using 2
      congr 1; congr 1; ext e
      simp only [Finset.mem_filter]
    omega

end Erdos128FiveColorable


/-
# Complete Proof of the Balanced `k = n / 3` Regular Tripartite Boundary of Erdős Problem 128

Proves unconditionally that every triangle-free `k`-regular tripartite graph `G`
on `n = 3k` vertices (`k` even) with three equal independent classes `|A| = |B| = |C| = k`
and `5 * α(G) < 2 * n` (`5 * α(G) < 6 * k`) admits a half `S` (`2 * S.card = 3 * k`)
with `50 * e(G[S]) ≤ (3 * k) ^ 2` (equivalently `e(G[S]) ≤ (9 / 50) * k ^ 2`).

Pure algebraic proof (zero interval-arithmetic boxes, zero `sorry`):
- **Part 1:** Exact rational polynomial certificates for:
  1. `downward_cut_acyclic_contra` (First Astra's `#7577197516` `(a, b, 1/2)` cut)
  2. `jumping_scc_case1` (1-line Magic Half identity for `1/2 ≤ m_i + m_j ≤ 18/25`)
  3. `jumping_scc_case2` (5-line `c`-independent polynomial certificate for `m_i + m_j ≥ 18/25`)
  4. `jumping_scc_case3` (constant-`f = c` `Below`-cut certificate for `c ≤ 1/2`, `m_i + m_j < 1/2`)
-/

namespace Erdos128BalancedTripartite

section AlgebraicCertificates

/-- **Certificate 1a (Cyclic order `(a, b, 1/2)` with `a ≥ 1/2 ≥ b`):**
    First Astra's downward-closed cut inequality (`#7577197516`). -/
private lemma downward_cut_order1_contra
    (a b : ℚ) (ha : 1 / 2 ≤ a) (hb : b ≤ 1 / 2)
    (ha_hi : a < 7 / 10) (hb_lo : 3 / 10 < b)
    (hab : a - b < 1 / 5)
    (hcut1 : (9 / 25 * a) / (a * b) + (16 / 25 * b - 7 / 50) / (b * (1 / 2)) +
        (9 / 50) / ((1 / 2) * a) ≤ 2)
    (hcut2 : (9 / 25 * (1 - b)) / ((1 - b) * (1 - a)) +
        (16 / 25 * (1 - a) - 7 / 50) / ((1 - a) * (1 / 2)) +
        (9 / 50) / ((1 / 2) * (1 - b)) ≤ 2) : False := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have h1b_pos : 0 < 1 - b := by linarith
  have h1 : 2 * a + 9 * b ≤ 18 * a * b := by
    have h1' : (9 / 25 * a) / (a * b) + (16 / 25 * b - 7 / 50) / (b * (1 / 2)) +
        (9 / 50) / ((1 / 2) * a) = 32 / 25 + (2 / 25) / b + (9 / 25) / a := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    rw [h1'] at hcut1
    have hmul : (32 / 25 + (2 / 25) / b + (9 / 25) / a) * (25 * a * b) ≤ 2 * (25 * a * b) :=
      mul_le_mul_of_nonneg_right hcut1 (by positivity)
    have hsimp : (32 / 25 + (2 / 25) / b + (9 / 25) / a) * (25 * a * b) =
        32 * a * b + 2 * a + 9 * b := by
      field_simp [ha_pos.ne', hb_pos.ne']
    linarith
  have h2 : 2 * (1 - b) + 9 * (1 - a) ≤ 18 * (1 - b) * (1 - a) := by
    have h2' : (9 / 25 * (1 - b)) / ((1 - b) * (1 - a)) +
        (16 / 25 * (1 - a) - 7 / 50) / ((1 - a) * (1 / 2)) +
        (9 / 50) / ((1 / 2) * (1 - b)) =
        32 / 25 + (2 / 25) / (1 - a) + (9 / 25) / (1 - b) := by
      field_simp [h1a_pos.ne', h1b_pos.ne']; ring
    rw [h2'] at hcut2
    have hmul : (32 / 25 + (2 / 25) / (1 - a) + (9 / 25) / (1 - b)) *
        (25 * (1 - b) * (1 - a)) ≤ 2 * (25 * (1 - b) * (1 - a)) :=
      mul_le_mul_of_nonneg_right hcut2 (by positivity)
    have hsimp : (32 / 25 + (2 / 25) / (1 - a) + (9 / 25) / (1 - b)) *
        (25 * (1 - b) * (1 - a)) =
        32 * (1 - b) * (1 - a) + 2 * (1 - b) + 9 * (1 - a) := by
      field_simp [h1a_pos.ne', h1b_pos.ne']
    linarith
  set s : ℚ := (1 + a - b) / 2
  have hs_lo : 1 / 2 ≤ s := by dsimp [s]; linarith
  have hs_hi : s < 3 / 5 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have hcs1 : 2 / s ≤ 1 / a + 1 / (1 - b) := by
    have hsq : 0 ≤ (a - (1 - b)) ^ 2 := sq_nonneg _
    have hden : a + (1 - b) = 2 * s := by dsimp [s]; ring
    rw [div_le_iff₀ hs_pos]
    have hrewrite : (1 / a + 1 / (1 - b)) * s = (a + (1 - b)) * s / (a * (1 - b)) := by
      field_simp [ha_pos.ne', h1b_pos.ne']; ring
    rw [hrewrite, hden, le_div_iff₀ (by positivity)]
    nlinarith
  have hcs2 : 2 / (1 - s) ≤ 1 / b + 1 / (1 - a) := by
    have hsq : 0 ≤ (b - (1 - a)) ^ 2 := sq_nonneg _
    have hden : b + (1 - a) = 2 * (1 - s) := by dsimp [s]; ring
    rw [div_le_iff₀ h1s_pos]
    have hrewrite : (1 / b + 1 / (1 - a)) * (1 - s) =
        (b + (1 - a)) * (1 - s) / (b * (1 - a)) := by
      field_simp [hb_pos.ne', h1a_pos.ne']; ring
    rw [hrewrite, hden, le_div_iff₀ (by positivity)]
    nlinarith
  have hsum_le : 2 * (1 / b + 1 / (1 - a)) + 9 * (1 / a + 1 / (1 - b)) ≤ 36 := by
    have h1d : 2 * (1 / b) + 9 * (1 / a) ≤ 18 := by
      have heq : 2 * (1 / b) + 9 * (1 / a) = (2 * a + 9 * b) / (a * b) := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [heq, div_le_iff₀ (by positivity)]; linarith
    have h2d : 2 * (1 / (1 - a)) + 9 * (1 / (1 - b)) ≤ 18 := by
      have heq : 2 * (1 / (1 - a)) + 9 * (1 / (1 - b)) =
          (2 * (1 - b) + 9 * (1 - a)) / ((1 - b) * (1 - a)) := by
        field_simp [h1a_pos.ne', h1b_pos.ne']
      rw [heq, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hcomb : 4 / (1 - s) + 18 / s ≤ 36 := by
    have h1' : 4 / (1 - s) = 2 * (2 / (1 - s)) := by ring
    have h2' : 18 / s = 9 * (2 / s) := by ring
    linarith
  have hmul : (4 / (1 - s) + 18 / s) * (s * (1 - s)) ≤ 36 * (s * (1 - s)) :=
    mul_le_mul_of_nonneg_right hcomb (by positivity)
  have hsimp : (4 / (1 - s) + 18 / s) * (s * (1 - s)) = 4 * s + 18 * (1 - s) := by
    field_simp [hs_pos.ne', h1s_pos.ne']
  nlinarith

/-- **Certificate 1b (Cyclic order `(b, a, 1/2)` with `a ≥ 1/2 ≥ b`, WLOG `a + b ≤ 1`):**
    First Astra's downward-closed cut inequality (`#7577197516`). -/
private lemma downward_cut_order2_contra
    (a b : ℚ) (ha : 1 / 2 ≤ a) (hb : b ≤ 1 / 2)
    (ha_hi : a < 7 / 10) (hb_lo : 3 / 10 < b)
    (hab_sum : a + b ≤ 1)
    (hcut : (16 / 25 * b - 7 / 50) / (b * a) + (9 / 25 * a) / (a * (1 / 2)) +
        (9 / 50) / ((1 / 2) * b) ≤ 2) : False := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hrewrite : (16 / 25 * b - 7 / 50) / (b * a) + (9 / 25 * a) / (a * (1 / 2)) +
      (9 / 50) / ((1 / 2) * b) =
      (36 * a * b + 32 * b + 18 * a - 7) / (50 * a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [hrewrite, div_le_iff₀ (by positivity)] at hcut
  -- hcut: 36ab + 32b + 18a - 7 ≤ 100ab  <=>  64ab - 32b - 18a + 7 ≥ 0!
  -- Wait: since a ≥ 1/2, (64a - 32) ≥ 0, so 64ab - 32b ≤ (64a - 32)(1 - a) = -64a^2 + 96a - 32!
  -- Thus 64ab - 32b - 18a + 7 ≤ -64a^2 + 78a - 25 = -(8a - 39/8)^2 - 79/64 < 0!
  nlinarith [sq_nonneg (8 * a - 39 / 8)]

/-- **Certificate 2 (Jumping SCC Case 1 — 1-line Magic Half Identity):**
    If `1/2 ≤ m_i + m_j ≤ 18/25`, then one of the two Magic Halves costs `≤ 9/50`. -/
private lemma jumping_scc_case1 (m1 m2 : ℚ) (hsum : m1 + m2 ≤ 18 / 25) :
    min ((1 / 2 + m1 - m2) * m2) ((1 / 2 + m2 - m1) * m1) ≤ 9 / 50 := by
  have havg : (1 / 2 + m1 - m2) * m2 + (1 / 2 + m2 - m1) * m1 ≤ 9 / 25 := by
    nlinarith [sq_nonneg (m1 - m2)]
  rcases le_total ((1 / 2 + m1 - m2) * m2) ((1 / 2 + m2 - m1) * m1) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **Certificate 3 (Jumping SCC Case 2 — 5-line `c`-Independent Polynomial Certificate):**
    If all three pairs satisfy `m_i + m_j ≥ 18/25` and `m_A + m_B + m_C < 6/5`,
    then the weighted sum `∑ (r_1 + r_2)² (Q(p_i) - 9/50)` is strictly negative,
    so at least one of the three `U_0 + p_i (R_1 ∪ R_2)` fractional halves costs `< 9/50`! -/
private lemma jumping_scc_case2
    (c mA mB mC : ℚ)
    (hAB : 18 / 25 ≤ mA + mB) (hBC : 18 / 25 ≤ mB + mC) (hCA : 18 / 25 ≤ mC + mA)
    (hM : mA + mB + mC < 6 / 5) :
    let a_lo := c - mA
    let b_lo := c - mB
    let c_lo := c - mC
    let a_hi := 1 - c - mA
    let b_hi := 1 - c - mB
    let c_hi := 1 - c - mC
    let rA := 1 - 2 * mA
    let rB := 1 - 2 * mB
    let rC := 1 - 2 * mC
    let uA := a_lo * mC + a_hi * mB
    let uB := b_lo * mA + b_hi * mC
    let uC := c_lo * mB + c_hi * mA
    let eAB := 1 / 2 - 2 * mA * mB - 2 * mA * b_lo - 2 * mB * a_hi
    let eBC := 1 / 2 - 2 * mB * mC - 2 * mB * c_lo - 2 * mC * b_hi
    let eCA := 1 / 2 - 2 * mC * mA - 2 * mC * a_lo - 2 * mA * c_hi
    let need := 3 / 2 - (mA + mB + mC)
    (need * (rA + rB) * (uA + uB) + need ^ 2 * eAB - 9 / 50 * (rA + rB) ^ 2) +
    (need * (rB + rC) * (uB + uC) + need ^ 2 * eBC - 9 / 50 * (rB + rC) ^ 2) +
    (need * (rC + rA) * (uC + uA) + need ^ 2 * eCA - 9 / 50 * (rC + rA) ^ 2) < 0 := by
  intro a_lo b_lo c_lo a_hi b_hi c_hi rA rB rC uA uB uC eAB eBC eCA need
  set x : ℚ := mA + mB - 18 / 25
  set y : ℚ := mB + mC - 18 / 25
  set z : ℚ := mC + mA - 18 / 25
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  set s : ℚ := x + y + z
  have hs_lo : 0 ≤ s := by dsimp [s]; linarith
  have hs_hi : s < 6 / 25 := by dsimp [s, x, y, z]; linarith
  -- Exact polynomial identity (100% independent of c!):
  have hid :
      (need * (rA + rB) * (uA + uB) + need ^ 2 * eAB - 9 / 50 * (rA + rB) ^ 2) +
      (need * (rB + rC) * (uB + uC) + need ^ 2 * eBC - 9 / 50 * (rB + rC) ^ 2) +
      (need * (rC + rA) * (uC + uA) + need ^ 2 * eCA - 9 / 50 * (rC + rA) ^ 2) =
      -3969 / 625000
      - 861 / 6250 * s
      + 1259 / 2500 * (x ^ 2 + y ^ 2 + z ^ 2)
      + 259 / 625 * (x * y + y * z + z * x)
      - 43 / 50 * (x ^ 3 + y ^ 3 + z ^ 3)
      - 29 / 50 * (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
      + 84 / 25 * (x * y * z)
      - 1 / 8 * (x ^ 4 + y ^ 4 + z ^ 4)
      + 1 / 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)
      - 2 * x * y * z * s := by
    dsimp [a_lo, b_lo, c_lo, a_hi, b_hi, c_hi, rA, rB, rC, uA, uB, uC, eAB, eBC, eCA, need, s, x, y, z]
    ring
  rw [hid]
  clear hid a_lo b_lo c_lo a_hi b_hi c_hi rA rB rC uA uB uC eAB eBC eCA need
  -- Bound deg 2 ≤ (1259/2500) * s^2 ≤ (1259/2500) * (6/25) * s:
  have hdeg2 : 1259 / 2500 * (x ^ 2 + y ^ 2 + z ^ 2) + 259 / 625 * (x * y + y * z + z * x) ≤
      1259 / 2500 * (6 / 25) * s := by
    have h1 : x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + y * z + z * x) = s ^ 2 := by dsimp [s]; ring
    have h2 : 0 ≤ x * y + y * z + z * x := by positivity
    have h3 : s ^ 2 ≤ (6 / 25) * s := by nlinarith
    linarith
  -- Bound deg 3 ≤ 0 via x(y-z)^2 + y(z-x)^2 + z(x-y)^2 ≥ 0:
  have hdeg3 : -43 / 50 * (x ^ 3 + y ^ 3 + z ^ 3)
      - 29 / 50 * (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
      + 84 / 25 * (x * y * z) ≤ 0 := by
    have hschur : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by positivity
    have hschur_exp : x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 =
        (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2) -
        6 * (x * y * z) := by ring
    have hcub : 0 ≤ x ^ 3 + y ^ 3 + z ^ 3 := by positivity
    have hxyz : 0 ≤ x * y * z := by positivity
    linarith
  -- Bound deg 4 ≤ (1/8) * (6/25)^3 * s:
  have hdeg4 : -1 / 8 * (x ^ 4 + y ^ 4 + z ^ 4)
      + 1 / 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)
      - 2 * x * y * z * s ≤ 1 / 8 * (6 / 25) ^ 3 * s := by
    have hsq : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
      have h0 : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (z ^ 2 - x ^ 2) ^ 2 := by positivity
      linarith [h0]
    have h4 : x ^ 4 + y ^ 4 + z ^ 4 ≤ s ^ 4 := by
      have hxs : x ≤ s := by dsimp [s]; linarith
      have hys : y ≤ s := by dsimp [s]; linarith
      have hzs : z ≤ s := by dsimp [s]; linarith
      have h1 : x ^ 4 ≤ x * s ^ 3 := by
        have h' : x ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hx hxs 3
        calc x ^ 4 = x * x ^ 3 := by ring
          _ ≤ x * s ^ 3 := mul_le_mul_of_nonneg_left h' hx
      have h2 : y ^ 4 ≤ y * s ^ 3 := by
        have h' : y ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hy hys 3
        calc y ^ 4 = y * y ^ 3 := by ring
          _ ≤ y * s ^ 3 := mul_le_mul_of_nonneg_left h' hy
      have h3 : z ^ 4 ≤ z * s ^ 3 := by
        have h' : z ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hz hzs 3
        calc z ^ 4 = z * z ^ 3 := by ring
          _ ≤ z * s ^ 3 := mul_le_mul_of_nonneg_left h' hz
      have hsum : (x + y + z) * s ^ 3 = s ^ 4 := by dsimp [s]; ring
      linarith
    have hs4 : s ^ 4 ≤ (6 / 25) ^ 3 * s := by
      have h' : s ^ 3 ≤ (6 / 25) ^ 3 := pow_le_pow_left₀ hs_lo (le_of_lt hs_hi) 3
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ s * (6 / 25) ^ 3 := mul_le_mul_of_nonneg_left h' hs_lo
        _ = (6 / 25) ^ 3 * s := by ring
    have hxyzs : 0 ≤ x * y * z * s := by positivity
    linarith
  linarith

/-- **Certificate 4a (Jumping SCC Case 3, Subcase `2c - cl ≥ 1/2`, i.e. all 3 classes jump):**
    Schur's inequality + `q ≥ s²/3 - 1/75` gives `E_sym > 0` in 10 lines! -/
private lemma jumping_scc_case3_all_jump
    (c a b cl : ℚ)
    (ha_lt : a < c) (hb_lt : b < c) (hcl_lt : cl < c)
    (hc_gt : 9 / 25 < c) (_hc_le : c ≤ 1 / 2)
    (hAB : 2 * c - a - b < 1 / 2) (hBC : 2 * c - b - cl < 1 / 2) (hCA : 2 * c - cl - a < 1 / 2)
    (hdiffAB : a - b < 1 / 5) (hdiffBA : b - a < 1 / 5)
    (hdiffBC : b - cl < 1 / 5) (hdiffCB : cl - b < 1 / 5)
    (hdiffCA : cl - a < 1 / 5) (hdiffAC : a - cl < 1 / 5) :
    2 * a * b * cl <
      cl * (9 / 50 - (1 / 2 - a) * c) + a * (9 / 50 - (1 / 2 - b) * c) +
      b * (9 / 50 - (1 / 2 - cl) * c) := by
  set t : ℚ := 1 / 2 - c
  set x : ℚ := c - a
  set y : ℚ := c - b
  set z : ℚ := c - cl
  have ht_ge : 0 ≤ t := by dsimp [t]; linarith
  have ht_lt : t < 7 / 50 := by dsimp [t]; linarith
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hz : 0 < z := by dsimp [z]; linarith
  set s : ℚ := x + y + z
  set q : ℚ := x * y + y * z + z * x
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt : s < 3 / 4 := by dsimp [s, x, y, z]; linarith
  -- Exact identity: E_sym = 1/50 + 7/100*s - 1/2*q + 2*x*y*z + t*(21/100 - s/2 + q - t^2)
  have hE : cl * (9 / 50 - (1 / 2 - a) * c) + a * (9 / 50 - (1 / 2 - b) * c) +
      b * (9 / 50 - (1 / 2 - cl) * c) - 2 * a * b * cl =
      1 / 50 + 7 / 100 * s - 1 / 2 * q + 2 * (x * y * z) +
      t * (21 / 100 - s / 2 + q - t ^ 2) := by
    dsimp [s, q, x, y, z, t]; ring
  -- Schur's inequality: 9*x*y*z ≥ 4*s*q - s^3
  have hschur : 4 * s * q - s ^ 3 ≤ 9 * (x * y * z) := by
    -- Proof: x(x-y)(x-z) + y(y-z)(y-x) + z(z-x)(z-y) ≥ 0
    have h1 : ∀ u v w : ℚ, 0 ≤ u → 0 ≤ v → 0 ≤ w → w ≤ v → v ≤ u →
        0 ≤ u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v) := by
      intro u v w _ _ hw hvw huv
      have hterm1 : 0 ≤ (u - v) ^ 2 * (u + v - w) := by
        have : 0 ≤ u + v - w := by linarith only [hw, hvw, huv]
        positivity
      have hterm2 : 0 ≤ w * (u - w) * (v - w) := by
        have h1 : 0 ≤ u - w := by linarith only [hvw, huv]
        have h2 : 0 ≤ v - w := by linarith only [hvw]
        positivity
      linarith only [hterm1, hterm2,
        show u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v) =
          (u - v) ^ 2 * (u + v - w) + w * (u - w) * (v - w) by ring]
    have hnn : 0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := by
      rcases le_total x y with hxy | hyx
      · rcases le_total y z with hyz | hzy
        · linarith [h1 z y x (le_of_lt hz) (le_of_lt hy) (le_of_lt hx) hxy hyz]
        · rcases le_total x z with hxz | hzx
          · linarith [h1 y z x (le_of_lt hy) (le_of_lt hz) (le_of_lt hx) hxz hzy]
          · linarith [h1 y x z (le_of_lt hy) (le_of_lt hx) (le_of_lt hz) hzx hxy]
      · rcases le_total x z with hxz | hzx
        · linarith [h1 z x y (le_of_lt hz) (le_of_lt hx) (le_of_lt hy) hyx hxz]
        · rcases le_total y z with hyz | hzy
          · linarith [h1 x z y (le_of_lt hx) (le_of_lt hz) (le_of_lt hy) hyz hzx]
          · linarith [h1 x y z (le_of_lt hx) (le_of_lt hy) (le_of_lt hz) hzy hyx]
    have hid : x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) =
        s ^ 3 - 4 * s * q + 9 * (x * y * z) := by dsimp [s, q]; ring
    linarith
  have hq_le : q ≤ s ^ 2 / 3 := by
    have h0 : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
    have hid : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 2 * (s ^ 2 - 3 * q) := by dsimp [s, q]; ring
    linarith
  have hq_ge : s ^ 2 / 3 - 1 / 75 ≤ q := by
    have hxy_d : x - y ≤ 1 / 5 := by dsimp [x, y]; linarith only [hdiffBA]
    have hyx_d : y - x ≤ 1 / 5 := by dsimp [x, y]; linarith only [hdiffAB]
    have hyz_d : y - z ≤ 1 / 5 := by dsimp [y, z]; linarith only [hdiffCB]
    have hzy_d : z - y ≤ 1 / 5 := by dsimp [y, z]; linarith only [hdiffBC]
    have hzx_d : z - x ≤ 1 / 5 := by dsimp [z, x]; linarith only [hdiffAC]
    have hxz_d : x - z ≤ 1 / 5 := by dsimp [z, x]; linarith only [hdiffCA]
    have hspread : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 2 / 25 := by
      have htri : ∀ u v w : ℚ, w ≤ v → v ≤ u → u - w ≤ 1 / 5 →
          (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 ≤ 2 / 25 := by
        intro u v w hvw huv huw
        have h1 : 0 ≤ (u - v) * (v - w) := mul_nonneg (by linarith only [huv]) (by linarith only [hvw])
        have h2 : (u - w) ^ 2 ≤ (1 / 5) ^ 2 :=
          sq_le_sq' (by linarith only [hvw, huv]) huw
        linarith only [h1, h2,
          show (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 =
            2 * (u - w) ^ 2 - 2 * (u - v) * (v - w) by ring]
      rcases le_total x y with hxy | hyx
      · rcases le_total y z with hyz | hzy
        · linarith only [htri z y x hxy hyz hzx_d,
            show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
              (z - y) ^ 2 + (y - x) ^ 2 + (x - z) ^ 2 by ring]
        · rcases le_total x z with hxz | hzx
          · linarith only [htri y z x hxz hzy hyx_d,
              show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
                (y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2 by ring]
          · linarith only [htri y x z hzx hxy hyz_d,
              show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
                (y - x) ^ 2 + (x - z) ^ 2 + (z - y) ^ 2 by ring]
      · rcases le_total x z with hxz | hzx
        · linarith only [htri z x y hyx hxz hzy_d,
            show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
              (z - x) ^ 2 + (x - y) ^ 2 + (y - z) ^ 2 by ring]
        · rcases le_total y z with hyz | hzy
          · linarith only [htri x z y hyz hzx hxy_d,
              show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
                (x - z) ^ 2 + (z - y) ^ 2 + (y - x) ^ 2 by ring]
          · linarith only [htri x y z hzy hyx hxz_d]
    have hid : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 2 * (s ^ 2 - 3 * q) := by dsimp [s, q]; ring
    linarith only [hspread, hid]
  -- Combine into pure (s, t) inequality:
  have hlb : 1 / 50 + 7 / 100 * s - 2 / 9 * s ^ 3 + t * (21 / 100 - s / 2 - t ^ 2) +
      (8 / 9 * s + t - 1 / 2) * q ≤
      1 / 50 + 7 / 100 * s - 1 / 2 * q + 2 * (x * y * z) +
      t * (21 / 100 - s / 2 + q - t ^ 2) := by linarith
  have ht3 : t ^ 3 ≤ (7 / 50) ^ 2 * t := by
    have : t ^ 2 ≤ (7 / 50) ^ 2 := sq_le_sq' (by linarith) (le_of_lt ht_lt)
    nlinarith only [this, ht_ge]
  have hs3_le : s ^ 3 ≤ (3 / 4) * s ^ 2 := by
    have : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith only [this, hs_lt]
  suffices hpos : 0 < 1 / 50 + 7 / 100 * s - 2 / 9 * s ^ 3 + t * (21 / 100 - s / 2 - t ^ 2) +
      (8 / 9 * s + t - 1 / 2) * q by linarith only [hE, hlb, hpos]
  by_cases hcq : 8 / 9 * s + t - 1 / 2 ≤ 0
  · -- Replace q by s^2/3:
    have hq_sub : (8 / 9 * s + t - 1 / 2) * (s ^ 2 / 3) ≤ (8 / 9 * s + t - 1 / 2) * q :=
      mul_le_mul_of_nonpos_left hq_le hcq
    -- Poly is 1/50 + 7/100*s - 1/6*s^2 + 2/27*s^3 + t*(21/100 - s/2 + s^2/3 - t^2)
    -- Note 21/100 - s/2 + s^2/3 - t^2 = 1/3*(s - 3/4)^2 + 9/400 - t^2 > 0 since t < 7/50 => t^2 < 49/2500 < 9/400 = 225/10000!
    have ht_term : 0 ≤ t * (21 / 100 - s / 2 + s ^ 2 / 3 - t ^ 2) := by
      have hsq : 0 ≤ (s - 3 / 4) ^ 2 := sq_nonneg _
      have ht2 : t ^ 2 ≤ (7 / 50) ^ 2 := sq_le_sq' (by linarith) (le_of_lt ht_lt)
      have hinner : 0 ≤ 21 / 100 - s / 2 + s ^ 2 / 3 - t ^ 2 := by nlinarith only [hsq, ht2]
      exact mul_nonneg ht_ge hinner
    have hs_term : 0 < 1 / 50 + 7 / 100 * s - 1 / 6 * s ^ 2 + 2 / 27 * s ^ 3 := by
      have h1 : 0 ≤ s * (s - 9 / 16) ^ 2 := by positivity
      have h2 : 0 ≤ (s - 9 / 16) ^ 2 := sq_nonneg _
      have hs_ub : s ≤ 9 / 16 := by linarith only [hcq, ht_ge]
      nlinarith only [h1, h2, hs_pos, hs_ub]
    linarith only [hq_sub, ht_term, hs_term,
      show 1 / 50 + 7 / 100 * s - 2 / 9 * s ^ 3 + t * (21 / 100 - s / 2 - t ^ 2) +
        (8 / 9 * s + t - 1 / 2) * (s ^ 2 / 3) =
        (1 / 50 + 7 / 100 * s - 1 / 6 * s ^ 2 + 2 / 27 * s ^ 3) +
        t * (21 / 100 - s / 2 + s ^ 2 / 3 - t ^ 2) by ring]
  · -- 8/9*s + t - 1/2 > 0: replace q by s^2/3 - 1/75:
    push Not at hcq
    have hq_sub : (8 / 9 * s + t - 1 / 2) * (s ^ 2 / 3 - 1 / 75) ≤ (8 / 9 * s + t - 1 / 2) * q :=
      mul_le_mul_of_nonneg_left hq_ge (le_of_lt hcq)
    -- Poly is (1/50 + 7/100*s - 1/6*s^2 + 2/27*s^3 - (8/9*s - 1/2)/75) + t*(21/100 - 1/75 - s/2 + s^2/3 - t^2)
    have ht_term : (11 / 1200 - 49 / 2500) * (7 / 50) ≤
        t * (21 / 100 - 1 / 75 - s / 2 + s ^ 2 / 3 - t ^ 2) := by
      have hsq : 0 ≤ (s - 3 / 4) ^ 2 := sq_nonneg _
      have ht2 : t ^ 2 ≤ (7 / 50) ^ 2 := sq_le_sq' (by linarith only [ht_ge, ht_lt]) (le_of_lt ht_lt)
      have h1 : 11 / 1200 - 49 / 2500 ≤ 21 / 100 - 1 / 75 - s / 2 + s ^ 2 / 3 - t ^ 2 := by
        nlinarith only [hsq, ht2]
      have h2 : t * (11 / 1200 - 49 / 2500) ≤ t * (21 / 100 - 1 / 75 - s / 2 + s ^ 2 / 3 - t ^ 2) :=
        mul_le_mul_of_nonneg_left h1 ht_ge
      linarith only [h2, ht_lt]
    have hs_term : 1 / 200 <
        1 / 50 + 7 / 100 * s - 1 / 6 * s ^ 2 + 2 / 27 * s ^ 3 - (8 / 9 * s - 1 / 2) / 75 := by
      -- For s ∈ (0, 3/4), rewrite at s = 3/4: val = 7/900 = 0.00778 > 0.005 = 1/200!
      -- Derivative in s: 7/100 - 8/675 - s/3 + 2/9*s^2 = 2/9*(s - 3/4)^2 - 17/2700 + ...
      -- Actually expand in d = 3/4 - s > 0:
      set d : ℚ := 3 / 4 - s
      have hd_pos : 0 < d := by dsimp [d]; linarith only [hs_lt]
      have hd_lt : d < 3 / 4 := by dsimp [d]; linarith only [hs_pos]
      have hid' : 1 / 50 + 7 / 100 * s - 1 / 6 * s ^ 2 + 2 / 27 * s ^ 3 - (8 / 9 * s - 1 / 2) / 75 =
          7 / 900 + 361 / 5400 * d - 2 / 27 * d ^ 3 := by dsimp [d]; ring
      rw [hid']
      -- 361/5400 * d - 2/27 * d^3 = d * (361/5400 - 2/27 * d^2) >= d * (361/5400 - 2/27 * 9/16) = d * (0.06685 - 0.04167) > 0!!
      have hd2 : d ^ 2 ≤ (3 / 4) ^ 2 := sq_le_sq' (by linarith only [hd_pos, hd_lt]) (le_of_lt hd_lt)
      have hprod : 0 ≤ d * (361 / 5400 - 2 / 27 * d ^ 2) :=
        mul_nonneg (le_of_lt hd_pos) (by nlinarith only [hd2])
      linarith only [hprod]
    linarith only [hq_sub, ht_term, hs_term,
      show 1 / 50 + 7 / 100 * s - 2 / 9 * s ^ 3 + t * (21 / 100 - s / 2 - t ^ 2) +
        (8 / 9 * s + t - 1 / 2) * (s ^ 2 / 3 - 1 / 75) =
        (1 / 50 + 7 / 100 * s - 1 / 6 * s ^ 2 + 2 / 27 * s ^ 3 - (8 / 9 * s - 1 / 2) / 75) +
        t * (21 / 100 - 1 / 75 - s / 2 + s ^ 2 / 3 - t ^ 2) by ring]

/-- **Certificate 4b (Jumping SCC Case 3, Subcase `2c - cl < 1/2`, i.e. `z = c - cl < t = 1/2 - c`):**
    Multilinear in `(x, y, z)` on `z ∈ (0, t)`, `0 < x, y < 1/5 + t`, `x + y < 1/2`! -/
private lemma jumping_scc_case3_two_jump
    (c a b cl : ℚ)
    (ha_lt : a < c) (hb_lt : b < c) (hcl_lt : cl < c)
    (hc_gt : 9 / 25 < c) (_hc_le : c ≤ 1 / 2)
    (hnojumpC : 2 * c - cl < 1 / 2)
    (hAB : 2 * c - a - b < 1 / 2)
    (hdiffCA : cl - a < 1 / 5) (hdiffCB : cl - b < 1 / 5) :
    2 * a * b * cl <
      cl * (9 / 50 - (1 / 2 - a) * c) + a * (9 / 50 - (1 / 2 - b) * c) +
      b * (16 / 25 * cl - 7 / 50) := by
  set t : ℚ := 1 / 2 - c
  set x : ℚ := c - a
  set y : ℚ := c - b
  set z : ℚ := c - cl
  have ht_pos : 0 < t := by dsimp [t, z]; linarith
  have ht_lt : t < 7 / 50 := by dsimp [t]; linarith
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hz_pos : 0 < z := by dsimp [z]; linarith
  have hz_lt : z < t := by dsimp [z, t]; linarith
  have hxy : x + y < 1 / 2 := by dsimp [x, y]; linarith
  have hx_ub : x < 1 / 5 + t := by dsimp [x, z, t]; linarith
  have hy_ub : y < 1 / 5 + t := by dsimp [y, z, t]; linarith
  -- Define F(x, y, z) = LHS_diff, which is linear in each of x, y, z!
  let F : ℚ → ℚ → ℚ → ℚ := fun x' y' z' =>
    (1 / 2 - z' - t) * (9 / 50 - (x' + t) * (1 / 2 - t)) +
    (1 / 2 - x' - t) * (9 / 50 - (y' + t) * (1 / 2 - t)) +
    (1 / 2 - y' - t) * (16 / 25 * (1 / 2 - z' - t) - 7 / 50) -
    2 * (1 / 2 - x' - t) * (1 / 2 - y' - t) * (1 / 2 - z' - t)
  have hFeq : cl * (9 / 50 - (1 / 2 - a) * c) + a * (9 / 50 - (1 / 2 - b) * c) +
      b * (16 / 25 * cl - 7 / 50) - 2 * a * b * cl = F x y z := by
    dsimp [F, x, y, z, t]; ring
  suffices hFpos : 0 < F x y z by linarith only [hFeq, hFpos]
  -- Helper: affine function on [L, U] is > 0 if > 0 at L and U:
  have haff : ∀ (p q L U r : ℚ), L ≤ r → r ≤ U → 0 < p + q * L → 0 < p + q * U → 0 < p + q * r := by
    intro p q L U r hL hU h1 h2
    rcases le_total 0 q with hq | hq
    · nlinarith only [hL, hq, h1]
    · nlinarith only [hU, hq, h2]
  -- Step 1: F(x, y, z) is affine in z ∈ [0, t]!
  have hF_z : ∀ x' y' : ℚ, 0 < F x' y' 0 → 0 < F x' y' t → 0 < F x' y' z := by
    intro x' y' h0 ht'
    have hlin : ∀ z', F x' y' z' = F x' y' 0 + (F x' y' 1 - F x' y' 0) * z' := by
      intro z'; dsimp [F]; ring
    rw [hlin z]
    apply haff _ _ 0 t z (le_of_lt hz_pos) (le_of_lt hz_lt)
    · rw [← hlin 0]; exact h0
    · rw [← hlin t]; exact ht'
  -- Step 2: For any fixed z' ∈ {0, t}, F(x, y, z') is affine in y ∈ [0, min(1/5 + t, 1/2 - x)],
  -- and at each y-endpoint it is affine (or quadratic when y = 1/2 - x!) in x!
  have hcorner : ∀ z' : ℚ, (z' = 0 ∨ z' = t) → 0 < F x y z' := by
    intro z' hz'
    -- Affine in y on [0, min(1/5 + t, 1/2 - x)]:
    have hlin_y : ∀ x' y', F x' y' z' = F x' 0 z' + (F x' 1 z' - F x' 0 z') * y' := by
      intro x' y'; dsimp [F]; ring
    have hF_y0 : 0 < F x 0 z' := by
      have hlin_x : ∀ x', F x' 0 z' = F 0 0 z' + (F 1 0 z' - F 0 0 z') * x' := by
        intro x'; dsimp [F]; ring
      rw [hlin_x x]
      apply haff _ _ 0 (1 / 5 + t) x (le_of_lt hx_pos) (le_of_lt hx_ub)
      · rw [← hlin_x 0]
        rcases hz' with rfl | rfl <;> (dsimp [F]; nlinarith only [ht_pos, ht_lt, sq_nonneg t])
      · rw [← hlin_x (1 / 5 + t)]
        rcases hz' with rfl | rfl <;> (dsimp [F]; nlinarith only [ht_pos, ht_lt, sq_nonneg t])
    by_cases hmin : 1 / 5 + t ≤ 1 / 2 - x
    · -- y ∈ [0, 1/5 + t], x ∈ [0, 3/10 - t]:
      rw [hlin_y x y]
      apply haff _ _ 0 (1 / 5 + t) y (le_of_lt hy_pos) (le_of_lt hy_ub)
      · rw [← hlin_y x 0]; exact hF_y0
      · rw [← hlin_y x (1 / 5 + t)]
        have hlin_x : ∀ x', F x' (1 / 5 + t) z' =
            F 0 (1 / 5 + t) z' + (F 1 (1 / 5 + t) z' - F 0 (1 / 5 + t) z') * x' := by
          intro x'; dsimp [F]; ring
        rw [hlin_x x]
        apply haff _ _ 0 (3 / 10 - t) x (le_of_lt hx_pos) (by linarith only [hmin])
        · rw [← hlin_x 0]
          rcases hz' with rfl | rfl <;> (dsimp [F]; nlinarith only [ht_pos, ht_lt, sq_nonneg t])
        · rw [← hlin_x (3 / 10 - t)]
          rcases hz' with rfl | rfl <;> (dsimp [F]; nlinarith only [ht_pos, ht_lt, sq_nonneg t])
    · -- y ∈ [0, 1/2 - x], x ∈ [3/10 - t, 1/5 + t]:
      push Not at hmin
      rw [hlin_y x y]
      apply haff _ _ 0 (1 / 2 - x) y (le_of_lt hy_pos) (by linarith only [hxy])
      · rw [← hlin_y x 0]; exact hF_y0
      · rw [← hlin_y x (1 / 2 - x)]
        -- F(x, 1/2 - x, z') is a QUADRATIC in x with leading coeff +2*(1/2 - z' - t) > 0?
        -- Actually check: -2*(1/2-x-t)*(x-t)*(1/2-z'-t) has coeff +2*(1/2-z'-t) > 0 on x^2!
        -- Better: directly bound via nlinarith on (x, t) with x ∈ [3/10 - t, 1/5 + t], t ∈ (0, 7/50)!
        rcases hz' with rfl | rfl
        · dsimp [F]
          have h1 : 0 ≤ (x - 1 / 4) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ t ^ 2 := sq_nonneg t
          have ht3 : t ^ 3 ≤ (7 / 50) * t ^ 2 := by nlinarith only [ht_pos, ht_lt, h2]
          nlinarith only [ht_pos, ht_lt, hmin, hx_ub, h1, h2, ht3]
        · dsimp [F]
          have h1 : 0 ≤ (x - 1 / 4) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ t ^ 2 := sq_nonneg t
          have ht3 : t ^ 3 ≤ (7 / 50) * t ^ 2 := by nlinarith only [ht_pos, ht_lt, h2]
          nlinarith only [ht_pos, ht_lt, hmin, hx_ub, h1, h2, ht3]
  exact hF_z x y (hcorner 0 (Or.inl rfl)) (hcorner t (Or.inr rfl))

end AlgebraicCertificates

section BalancedTripartiteGraph

open Finset SimpleGraph

/-- Bundled hypotheses for a balanced `k`-regular triangle-free tripartite graph
    on `n = 3k` vertices (`k` even). -/
private structure BalTri {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) where
  hTF : G.CliqueFree 3
  A : Finset V
  B : Finset V
  C : Finset V
  hAB : Disjoint A B
  hBC : Disjoint B C
  hCA : Disjoint C A
  hABC : A ∪ B ∪ C = Finset.univ
  hA_ind : G.IsIndepSet (A : Set V)
  hB_ind : G.IsIndepSet (B : Set V)
  hC_ind : G.IsIndepSet (C : Set V)
  hk_pos : 0 < k
  hk_even : Even k
  hcardA : A.card = k
  hcardB : B.card = k
  hcardC : C.card = k
  hreg : ∀ v : V, (G.neighborFinset v).card = k

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

private lemma BalTri.not_triangle (T : BalTri G k) {u v z : V}
    (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : False := by
  have hcl : G.IsNClique 3 ({u, v, z} : Finset V) := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨huv, huz, hvz⟩
  exact T.hTF {u, v, z} hcl

/-- Every vertex belongs to `A`, `B`, or `C`. -/
private lemma BalTri.mem_tri (T : BalTri G k) (v : V) : v ∈ T.A ∨ v ∈ T.B ∨ v ∈ T.C := by
  have hv : v ∈ T.A ∪ T.B ∪ T.C := by rw [T.hABC]; exact Finset.mem_univ v
  simp only [Finset.mem_union] at hv
  rcases hv with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma BalTri.not_adj_A (T : BalTri G k) {u v : V} (hu : u ∈ T.A) (hv : v ∈ T.A) : ¬ G.Adj u v := by
  intro hadj
  exact T.hA_ind hu hv (G.ne_of_adj hadj) hadj

private lemma BalTri.not_adj_B (T : BalTri G k) {u v : V} (hu : u ∈ T.B) (hv : v ∈ T.B) : ¬ G.Adj u v := by
  intro hadj
  exact T.hB_ind hu hv (G.ne_of_adj hadj) hadj

private lemma BalTri.not_adj_C (T : BalTri G k) {u v : V} (hu : u ∈ T.C) (hv : v ∈ T.C) : ¬ G.Adj u v := by
  intro hadj
  exact T.hC_ind hu hv (G.ne_of_adj hadj) hadj

/-- Cyclic forward orientation `A → B → C → A`. -/
private def BalTri.FwdEdge (T : BalTri G k) (u v : V) : Prop :=
  (u ∈ T.A ∧ v ∈ T.B ∧ G.Adj u v) ∨
  (u ∈ T.B ∧ v ∈ T.C ∧ G.Adj u v) ∨
  (u ∈ T.C ∧ v ∈ T.A ∧ G.Adj u v)

/-- Forward degree `f(u)` in the cyclic orientation `A → B → C → A`. -/
private def BalTri.fwdDeg (T : BalTri G k) (u : V) : ℕ :=
  if u ∈ T.A then (T.B.filter (G.Adj u)).card
  else if u ∈ T.B then (T.C.filter (G.Adj u)).card
  else (T.A.filter (G.Adj u)).card

/-- Backward degree `b(u)` in the cyclic orientation `A → B → C → A`. -/
private def BalTri.bwdDeg (T : BalTri G k) (u : V) : ℕ :=
  if u ∈ T.A then (T.C.filter (G.Adj u)).card
  else if u ∈ T.B then (T.A.filter (G.Adj u)).card
  else (T.B.filter (G.Adj u)).card

private lemma BalTri.fwdDeg_A (T : BalTri G k) {u : V} (hu : u ∈ T.A) :
    T.fwdDeg u = (T.B.filter (G.Adj u)).card := by
  simp [BalTri.fwdDeg, hu]

private lemma BalTri.fwdDeg_B (T : BalTri G k) {u : V} (hu : u ∈ T.B) :
    T.fwdDeg u = (T.C.filter (G.Adj u)).card := by
  have huA : u ∉ T.A := Finset.disjoint_right.mp T.hAB hu
  simp [BalTri.fwdDeg, huA, hu]

private lemma BalTri.fwdDeg_C (T : BalTri G k) {u : V} (hu : u ∈ T.C) :
    T.fwdDeg u = (T.A.filter (G.Adj u)).card := by
  have huA : u ∉ T.A := Finset.disjoint_left.mp T.hCA hu
  have huB : u ∉ T.B := Finset.disjoint_right.mp T.hBC hu
  simp [BalTri.fwdDeg, huA, huB]

private lemma BalTri.bwdDeg_A (T : BalTri G k) {u : V} (hu : u ∈ T.A) :
    T.bwdDeg u = (T.C.filter (G.Adj u)).card := by
  simp [BalTri.bwdDeg, hu]

private lemma BalTri.bwdDeg_B (T : BalTri G k) {u : V} (hu : u ∈ T.B) :
    T.bwdDeg u = (T.A.filter (G.Adj u)).card := by
  have huA : u ∉ T.A := Finset.disjoint_right.mp T.hAB hu
  simp [BalTri.bwdDeg, huA, hu]

private lemma BalTri.bwdDeg_C (T : BalTri G k) {u : V} (hu : u ∈ T.C) :
    T.bwdDeg u = (T.B.filter (G.Adj u)).card := by
  have huA : u ∉ T.A := Finset.disjoint_left.mp T.hCA hu
  have huB : u ∉ T.B := Finset.disjoint_right.mp T.hBC hu
  simp [BalTri.bwdDeg, huA, huB]

/-- Every vertex has `fwdDeg u + bwdDeg u = k`. -/
private lemma BalTri.fwdDeg_add_bwdDeg (T : BalTri G k) (u : V) :
    T.fwdDeg u + T.bwdDeg u = k := by
  have hpart : ∀ (X Y Z : Finset V),
      Disjoint X Y → Disjoint Y Z → Disjoint Z X → X ∪ Y ∪ Z = Finset.univ →
      (∀ w ∈ X, ¬ G.Adj u w) →
      (Y.filter (G.Adj u)).card + (Z.filter (G.Adj u)).card = k := by
    intro X Y Z _ hYZ _ hXYZ hnoX
    rw [← Finset.card_union_of_disjoint (hYZ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have heq : Y.filter (G.Adj u) ∪ Z.filter (G.Adj u) = G.neighborFinset u := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hadj
        have hw : w ∈ X ∪ Y ∪ Z := by rw [hXYZ]; exact Finset.mem_univ w
        simp only [Finset.mem_union] at hw
        rcases hw with (hX | hY) | hZ
        · exact False.elim (hnoX w hX hadj)
        · exact Or.inl ⟨hY, hadj⟩
        · exact Or.inr ⟨hZ, hadj⟩
    rw [heq, T.hreg u]
  rcases T.mem_tri u with hu | hu | hu
  · rw [T.fwdDeg_A hu, T.bwdDeg_A hu]
    exact hpart T.A T.B T.C T.hAB T.hBC T.hCA T.hABC (fun w hw => T.not_adj_A hu hw)
  · rw [T.fwdDeg_B hu, T.bwdDeg_B hu]
    have hBCA : T.B ∪ T.C ∪ T.A = Finset.univ := by
      rw [← T.hABC]; ext w; simp only [Finset.mem_union]; tauto
    exact hpart T.B T.C T.A T.hBC T.hCA T.hAB hBCA (fun w hw => T.not_adj_B hu hw)
  · rw [T.fwdDeg_C hu, T.bwdDeg_C hu]
    have hCAB : T.C ∪ T.A ∪ T.B = Finset.univ := by
      rw [← T.hABC]; ext w; simp only [Finset.mem_union]; tauto
    exact hpart T.C T.A T.B T.hCA T.hAB T.hBC hCAB (fun w hw => T.not_adj_C hu hw)

/-- **Key Monotonicity Law:** Along any forward edge `u → v`, `fwdDeg v ≤ fwdDeg u`. -/
private lemma BalTri.fwdDeg_mono (T : BalTri G k) {u v : V} (h : T.FwdEdge u v) :
    T.fwdDeg v ≤ T.fwdDeg u := by
  have hstep : ∀ (Z : Finset V) (hz : Z.card = k), G.Adj u v →
      (Z.filter (G.Adj u)).card + (Z.filter (G.Adj v)).card ≤ k := by
    intro Z hz hadj
    have hdisj : Disjoint (Z.filter (G.Adj u)) (Z.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      simp only [Finset.mem_filter] at hzu hzv
      exact T.not_triangle hadj hzu.2 hzv.2
    rw [← Finset.card_union_of_disjoint hdisj, ← hz]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hu := T.fwdDeg_add_bwdDeg u
  rcases h with ⟨huA, hvB, hadj⟩ | ⟨huB, hvC, hadj⟩ | ⟨huC, hvA, hadj⟩
  · have h1 := hstep T.C T.hcardC hadj
    rw [← T.bwdDeg_A huA, ← T.fwdDeg_B hvB] at h1
    omega
  · have h1 := hstep T.A T.hcardA hadj
    rw [← T.bwdDeg_B huB, ← T.fwdDeg_C hvC] at h1
    omega
  · have h1 := hstep T.B T.hcardB hadj
    rw [← T.bwdDeg_C huC, ← T.fwdDeg_A hvA] at h1
    omega

/-- **Tight-Edge Partition Law:** If `u → v` and `fwdDeg u = fwdDeg v`, then the neighborhoods
    of `u` and `v` in the third class partition the entire third class. -/
private lemma BalTri.fwdDeg_eq_partition_C (T : BalTri G k) {u v : V}
    (huA : u ∈ T.A) (hvB : v ∈ T.B) (hadj : G.Adj u v)
    (heq : T.fwdDeg u = T.fwdDeg v) :
    ∀ z ∈ T.C, G.Adj u z ↔ ¬ G.Adj v z := by
  have hdisj : Disjoint (T.C.filter (G.Adj u)) (T.C.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    simp only [Finset.mem_filter] at hzu hzv
    exact T.not_triangle hadj hzu.2 hzv.2
  have hsub : T.C.filter (G.Adj u) ∪ T.C.filter (G.Adj v) ⊆ T.C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (T.C.filter (G.Adj u) ∪ T.C.filter (G.Adj v)).card = T.C.card := by
    rw [Finset.card_union_of_disjoint hdisj, ← T.bwdDeg_A huA, ← T.fwdDeg_B hvB, T.hcardC]
    have hu := T.fwdDeg_add_bwdDeg u
    omega
  have hunion : T.C.filter (G.Adj u) ∪ T.C.filter (G.Adj v) = T.C :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro z hz
  constructor
  · intro huz hvz
    exact T.not_triangle hadj huz hvz
  · intro hnvz
    rw [← hunion] at hz
    simp only [Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with ⟨_, huz⟩ | ⟨_, hvz⟩
    · exact huz
    · exact False.elim (hnvz hvz)

private lemma BalTri.fwdDeg_eq_partition_A (T : BalTri G k) {u v : V}
    (huB : u ∈ T.B) (hvC : v ∈ T.C) (hadj : G.Adj u v)
    (heq : T.fwdDeg u = T.fwdDeg v) :
    ∀ z ∈ T.A, G.Adj u z ↔ ¬ G.Adj v z := by
  have hdisj : Disjoint (T.A.filter (G.Adj u)) (T.A.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    simp only [Finset.mem_filter] at hzu hzv
    exact T.not_triangle hadj hzu.2 hzv.2
  have hsub : T.A.filter (G.Adj u) ∪ T.A.filter (G.Adj v) ⊆ T.A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (T.A.filter (G.Adj u) ∪ T.A.filter (G.Adj v)).card = T.A.card := by
    rw [Finset.card_union_of_disjoint hdisj, ← T.bwdDeg_B huB, ← T.fwdDeg_C hvC, T.hcardA]
    have hu := T.fwdDeg_add_bwdDeg u
    omega
  have hunion : T.A.filter (G.Adj u) ∪ T.A.filter (G.Adj v) = T.A :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro z hz
  constructor
  · intro huz hvz
    exact T.not_triangle hadj huz hvz
  · intro hnvz
    rw [← hunion] at hz
    simp only [Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with ⟨_, huz⟩ | ⟨_, hvz⟩
    · exact huz
    · exact False.elim (hnvz hvz)

private lemma BalTri.fwdDeg_eq_partition_B (T : BalTri G k) {u v : V}
    (huC : u ∈ T.C) (hvA : v ∈ T.A) (hadj : G.Adj u v)
    (heq : T.fwdDeg u = T.fwdDeg v) :
    ∀ z ∈ T.B, G.Adj u z ↔ ¬ G.Adj v z := by
  have hdisj : Disjoint (T.B.filter (G.Adj u)) (T.B.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    simp only [Finset.mem_filter] at hzu hzv
    exact T.not_triangle hadj hzu.2 hzv.2
  have hsub : T.B.filter (G.Adj u) ∪ T.B.filter (G.Adj v) ⊆ T.B :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (T.B.filter (G.Adj u) ∪ T.B.filter (G.Adj v)).card = T.B.card := by
    rw [Finset.card_union_of_disjoint hdisj, ← T.bwdDeg_C huC, ← T.fwdDeg_A hvA, T.hcardB]
    have hu := T.fwdDeg_add_bwdDeg u
    omega
  have hunion : T.B.filter (G.Adj u) ∪ T.B.filter (G.Adj v) = T.B :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro z hz
  constructor
  · intro huz hvz
    exact T.not_triangle hadj huz hvz
  · intro hnvz
    rw [← hunion] at hz
    simp only [Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with ⟨_, huz⟩ | ⟨_, hvz⟩
    · exact huz
    · exact False.elim (hnvz hvz)

/-- Reachability in the cyclic forward orientation `A → B → C → A`. -/
private def BalTri.Reach (T : BalTri G k) : V → V → Prop :=
  Relation.ReflTransGen T.FwdEdge

private lemma BalTri.reach_fwdDeg_le (T : BalTri G k) {u v : V} (h : T.Reach u v) :
    T.fwdDeg v ≤ T.fwdDeg u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (T.fwdDeg_mono hstep) ih

/-- Downward-closed set: no forward edge leaves `P`. -/
private def BalTri.DownwardClosed (T : BalTri G k) (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v : V, T.FwdEdge u v → v ∈ P

/-- Number of classes in `{A, B, C}` where `P` has at least `k / 2` vertices. -/
private def BalTri.geHalfCount (T : BalTri G k) (P : Finset V) : ℕ :=
  (if k ≤ 2 * (P ∩ T.A).card then 1 else 0) +
  (if k ≤ 2 * (P ∩ T.B).card then 1 else 0) +
  (if k ≤ 2 * (P ∩ T.C).card then 1 else 0)

/-- **Crossing SCC Existence (25-line sink-SCC construction, no topological sort needed!):**
    There exists a downward-closed prefix `P` with `geHalfCount P ≤ 1` and a sink SCC `K ⊆ Pᶜ`
    such that `P ∪ K` is downward-closed and `geHalfCount (P ∪ K) ≥ 2`. -/
private lemma BalTri.exists_crossing_scc (T : BalTri G k) :
    ∃ (P K : Finset V),
      Disjoint P K ∧
      T.DownwardClosed P ∧
      T.DownwardClosed (P ∪ K) ∧
      T.geHalfCount P ≤ 1 ∧
      2 ≤ T.geHalfCount (P ∪ K) ∧
      K.Nonempty ∧
      (∀ u ∈ K, ∀ v ∈ K, T.Reach u v) ∧
      (∀ u ∈ K, ∀ y : V, T.Reach u y → T.Reach y u → y ∈ K) := by
  classical
  let valid : Finset (Finset V) :=
    Finset.univ.filter (fun P : Finset V => T.DownwardClosed P ∧ T.geHalfCount P ≤ 1)
  have hempty : (∅ : Finset V) ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ hu => absurd hu (Finset.notMem_empty _), ?_⟩
    have hk := T.hk_pos
    simp only [BalTri.geHalfCount, Finset.empty_inter, Finset.card_empty, mul_zero,
      show ¬ k ≤ 0 by omega, if_false]
    omega
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hPmem
  obtain ⟨hPdc, hPge⟩ := hPmem
  have hPc_ne : Pᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    subst h
    have h3 : T.geHalfCount Finset.univ = 3 := by
      simp only [BalTri.geHalfCount, Finset.univ_inter, T.hcardA, T.hcardB, T.hcardC]
      have hk := T.hk_pos
      simp [show k ≤ 2 * k by omega]
    omega
  -- Pick a sink SCC K ⊆ Pᶜ by minimizing |{w ∈ Pᶜ | Reach v w}|!
  let reachIn (v : V) : Finset V := Pᶜ.filter (fun w => T.Reach v w)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image Pᶜ (fun v => (reachIn v).card) hPc_ne
  let K : Finset V := reachIn v₀
  have hK_sub : K ⊆ Pᶜ := Finset.filter_subset _ _
  have hdisj : Disjoint P K := disjoint_compl_right.mono_right hK_sub
  have hv₀_in_K : v₀ ∈ K := by
    simp only [K, reachIn, Finset.mem_filter]
    exact ⟨hv₀_mem, Relation.ReflTransGen.refl⟩
  have hK_ne : K.Nonempty := ⟨v₀, hv₀_in_K⟩
  have hPK_dc : T.DownwardClosed (P ∪ K) := by
    intro u hu w hedge
    simp only [Finset.mem_union] at hu ⊢
    rcases hu with huP | huK
    · exact Or.inl (hPdc u huP w hedge)
    · by_cases hwP : w ∈ P
      · exact Or.inl hwP
      · right
        simp only [K, reachIn, Finset.mem_filter] at huK ⊢
        exact ⟨Finset.mem_compl.mpr hwP, Relation.ReflTransGen.tail huK.2 hedge⟩
  have hK_scc : ∀ u ∈ K, ∀ w ∈ K, T.Reach u w := by
    intro u huK w hwK
    have hu_sub : reachIn u ⊆ K := by
      intro x hx
      simp only [K, reachIn, Finset.mem_filter] at huK hx ⊢
      exact ⟨hx.1, Relation.ReflTransGen.trans huK.2 hx.2⟩
    have hu_mem_Pc : u ∈ Pᶜ := hK_sub huK
    have hcard_le : K.card ≤ (reachIn u).card := hv₀_min u hu_mem_Pc
    have heq : reachIn u = K := Finset.eq_of_subset_of_card_le hu_sub hcard_le
    rw [← heq] at hwK
    exact (Finset.mem_filter.mp hwK).2
  have hPK_ge : 2 ≤ T.geHalfCount (P ∪ K) := by
    by_contra hlt
    push Not at hlt
    have hPK_valid : P ∪ K ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hPK_dc, by omega⟩
    have hle := hPmax (P ∪ K) hPK_valid
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hKpos : 0 < K.card := hK_ne.card_pos
    omega
  have hK_closed : ∀ u ∈ K, ∀ y : V, T.Reach u y → T.Reach y u → y ∈ K := by
    intro u huK y huy hyu
    have hreach_dc : ∀ {a b : V}, T.Reach a b → a ∈ P → b ∈ P := by
      intro a b hab haP
      induction hab with
      | refl => exact haP
      | tail _ hstep ih => exact hPdc _ ih _ hstep
    have hyP : y ∉ P := fun hyP => (Finset.disjoint_left.mp hdisj (hreach_dc hyu hyP)) huK
    simp only [K, reachIn, Finset.mem_filter] at huK ⊢
    exact ⟨Finset.mem_compl.mpr hyP, Relation.ReflTransGen.trans huK.2 huy⟩
  exact ⟨P, K, hdisj, hPdc, hPK_dc, hPge, hPK_ge, hK_ne, hK_scc, hK_closed⟩

/-- Number of edges between two subsets `X` and `Y` (ordered pairs `(x, y) ∈ X × Y` with `G.Adj x y`). -/
private def BalTri.crossEdges (_T : BalTri G k) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (Y.filter (G.Adj x)).card

/-- **Transversal Triangle-Free Bound (10-line triple count):**
    For any `LA ⊆ A, LB ⊆ B, LC ⊆ C`,
    `|LC| * e(LA, LB) + |LA| * e(LB, LC) + |LB| * e(LC, LA) ≤ 2 * |LA| * |LB| * |LC|`. -/
private lemma BalTri.transversal_tf_bound (T : BalTri G k) (LA LB LC : Finset V) :
    LC.card * T.crossEdges LA LB + LA.card * T.crossEdges LB LC + LB.card * T.crossEdges LC LA ≤
      2 * LA.card * LB.card * LC.card := by
  have hpt : ∀ a ∈ LA, ∀ b ∈ LB, ∀ c ∈ LC,
      (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj c a then 1 else 0) ≤ 2 := by
    intro a _ b _ c _
    by_cases hab : G.Adj a b <;> by_cases hbc : G.Adj b c <;> by_cases hca : G.Adj c a
    · exact False.elim (T.not_triangle hab hca.symm hbc)
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
    · simp [hab, hbc, hca]
  have hsum : ∑ a ∈ LA, ∑ b ∈ LB, ∑ c ∈ LC,
      ((if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj c a then 1 else 0)) ≤
      ∑ _a ∈ LA, ∑ _b ∈ LB, ∑ _c ∈ LC, (2 : ℕ) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun c hc => hpt a ha b hb c hc
  have hrhs : (∑ _a ∈ LA, ∑ _b ∈ LB, ∑ _c ∈ LC, (2 : ℕ)) = 2 * LA.card * LB.card * LC.card := by
    simp [Finset.sum_const, smul_eq_mul]; ring
  have hlhs1 : (∑ a ∈ LA, ∑ b ∈ LB, ∑ _c ∈ LC, if G.Adj a b then (1 : ℕ) else 0) =
      LC.card * T.crossEdges LA LB := by
    simp only [Finset.sum_const, smul_eq_mul, BalTri.crossEdges, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hlhs2 : (∑ _a ∈ LA, ∑ b ∈ LB, ∑ c ∈ LC, if G.Adj b c then (1 : ℕ) else 0) =
      LA.card * T.crossEdges LB LC := by
    simp only [Finset.sum_const, smul_eq_mul, BalTri.crossEdges]
    congr 1
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hlhs3 : (∑ a ∈ LA, ∑ _b ∈ LB, ∑ c ∈ LC, if G.Adj c a then (1 : ℕ) else 0) =
      LB.card * T.crossEdges LC LA := by
    have hswap : (∑ a ∈ LA, ∑ _b ∈ LB, ∑ c ∈ LC, if G.Adj c a then (1 : ℕ) else 0) =
        LB.card * ∑ c ∈ LC, ∑ a ∈ LA, if G.Adj c a then (1 : ℕ) else 0 := by
      simp only [Finset.sum_const, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap, BalTri.crossEdges]
    congr 1
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsplit : (∑ a ∈ LA, ∑ b ∈ LB, ∑ c ∈ LC,
      ((if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj c a then 1 else 0))) =
      (∑ a ∈ LA, ∑ b ∈ LB, ∑ _c ∈ LC, if G.Adj a b then (1 : ℕ) else 0) +
      (∑ _a ∈ LA, ∑ b ∈ LB, ∑ c ∈ LC, if G.Adj b c then (1 : ℕ) else 0) +
      (∑ a ∈ LA, ∑ _b ∈ LB, ∑ c ∈ LC, if G.Adj c a then (1 : ℕ) else 0) := by
    simp only [Finset.sum_add_distrib]
  linarith

/-- **Non-trivial SCC meets all three classes `A, B, C` and has constant forward degree `c ∈ (0, k)`.** -/
private lemma BalTri.nontrivial_scc_props (T : BalTri G k) (K : Finset V)
    (hK_scc : ∀ u ∈ K, ∀ v ∈ K, T.Reach u v)
    (hK_closed : ∀ u ∈ K, ∀ y : V, T.Reach u y → T.Reach y u → y ∈ K)
    (hK_nontriv : 2 ≤ K.card) :
    ∃ c : ℕ, 0 < c ∧ c < k ∧
      (∀ u ∈ K, T.fwdDeg u = c) ∧
      (K ∩ T.A).Nonempty ∧ (K ∩ T.B).Nonempty ∧ (K ∩ T.C).Nonempty ∧
      (∀ u ∈ K, ∃ v ∈ K, T.FwdEdge u v) ∧
      (∀ v ∈ K, ∃ u ∈ K, T.FwdEdge u v) := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := Finset.one_lt_card.mp hK_nontriv
  have hconst : ∀ u ∈ K, T.fwdDeg u = T.fwdDeg u₀ := fun u hu =>
    le_antisymm (T.reach_fwdDeg_le (hK_scc u₀ hu₀ u hu)) (T.reach_fwdDeg_le (hK_scc u hu u₀ hu₀))
  have hout : ∀ u ∈ K, ∃ v ∈ K, T.FwdEdge u v := by
    intro u hu
    obtain ⟨w, hw, huw⟩ : ∃ w ∈ K, u ≠ w := by
      by_cases h : u = u₀
      · exact ⟨u₁, hu₁, h ▸ hne⟩
      · exact ⟨u₀, hu₀, h⟩
    have hreach := hK_scc u hu w hw
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨y, huy, hyw⟩
    · exact False.elim (huw rfl)
    · have hyK : y ∈ K := hK_closed u hu y (Relation.ReflTransGen.single huy)
        (Relation.ReflTransGen.trans hyw (hK_scc w hw u hu))
      exact ⟨y, hyK, huy⟩
  have hin : ∀ v ∈ K, ∃ u ∈ K, T.FwdEdge u v := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ : ∃ w ∈ K, w ≠ v := by
      by_cases h : v = u₀
      · exact ⟨u₁, hu₁, h ▸ hne.symm⟩
      · exact ⟨u₀, hu₀, Ne.symm h⟩
    have hreach := hK_scc w hw v hv
    rcases Relation.ReflTransGen.cases_tail hreach with rfl | ⟨x, hwx, hxv⟩
    · exact False.elim (hvw rfl)
    · have hxK : x ∈ K := hK_closed w hw x hwx
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hxv) (hK_scc v hv w hw))
      exact ⟨x, hxK, hxv⟩
  -- Nonemptiness of K ∩ A, K ∩ B, K ∩ C by following 2 forward steps from u₀:
  have hstep_AB : ∀ u ∈ K, u ∈ T.A → ∃ v ∈ K, v ∈ T.B := by
    intro u hu huA
    obtain ⟨v, hv, hedge⟩ := hout u hu
    rcases hedge with ⟨_, hvB, _⟩ | ⟨huB, _, _⟩ | ⟨huC, _, _⟩
    · exact ⟨v, hv, hvB⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hAB huA) huB)
    · exact False.elim ((Finset.disjoint_right.mp T.hCA huA) huC)
  have hstep_BC : ∀ u ∈ K, u ∈ T.B → ∃ v ∈ K, v ∈ T.C := by
    intro u hu huB
    obtain ⟨v, hv, hedge⟩ := hout u hu
    rcases hedge with ⟨huA, _, _⟩ | ⟨_, hvC, _⟩ | ⟨huC, _, _⟩
    · exact False.elim ((Finset.disjoint_right.mp T.hAB huB) huA)
    · exact ⟨v, hv, hvC⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hBC huB) huC)
  have hstep_CA : ∀ u ∈ K, u ∈ T.C → ∃ v ∈ K, v ∈ T.A := by
    intro u hu huC
    obtain ⟨v, hv, hedge⟩ := hout u hu
    rcases hedge with ⟨huA, _, _⟩ | ⟨huB, _, _⟩ | ⟨_, hvA, _⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hCA huC) huA)
    · exact False.elim ((Finset.disjoint_right.mp T.hBC huC) huB)
    · exact ⟨v, hv, hvA⟩
  have hne_all : (K ∩ T.A).Nonempty ∧ (K ∩ T.B).Nonempty ∧ (K ∩ T.C).Nonempty := by
    rcases T.mem_tri u₀ with hA | hB | hC
    · obtain ⟨b, hbK, hbB⟩ := hstep_AB u₀ hu₀ hA
      obtain ⟨c, hcK, hcC⟩ := hstep_BC b hbK hbB
      exact ⟨⟨u₀, Finset.mem_inter.mpr ⟨hu₀, hA⟩⟩,
             ⟨b, Finset.mem_inter.mpr ⟨hbK, hbB⟩⟩,
             ⟨c, Finset.mem_inter.mpr ⟨hcK, hcC⟩⟩⟩
    · obtain ⟨c, hcK, hcC⟩ := hstep_BC u₀ hu₀ hB
      obtain ⟨a, haK, haA⟩ := hstep_CA c hcK hcC
      exact ⟨⟨a, Finset.mem_inter.mpr ⟨haK, haA⟩⟩,
             ⟨u₀, Finset.mem_inter.mpr ⟨hu₀, hB⟩⟩,
             ⟨c, Finset.mem_inter.mpr ⟨hcK, hcC⟩⟩⟩
    · obtain ⟨a, haK, haA⟩ := hstep_CA u₀ hu₀ hC
      obtain ⟨b, hbK, hbB⟩ := hstep_AB a haK haA
      exact ⟨⟨a, Finset.mem_inter.mpr ⟨haK, haA⟩⟩,
             ⟨b, Finset.mem_inter.mpr ⟨hbK, hbB⟩⟩,
             ⟨u₀, Finset.mem_inter.mpr ⟨hu₀, hC⟩⟩⟩
  -- 0 < c and c < k because u₀ has both an outgoing edge and an incoming edge:
  obtain ⟨v, _, huv⟩ := hout u₀ hu₀
  have hc_pos : 0 < T.fwdDeg u₀ := by
    rcases huv with ⟨huA, hvB, hadj⟩ | ⟨huB, hvC, hadj⟩ | ⟨huC, hvA, hadj⟩
    · rw [T.fwdDeg_A huA]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hadj⟩⟩
    · rw [T.fwdDeg_B huB]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, hadj⟩⟩
    · rw [T.fwdDeg_C huC]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hadj⟩⟩
  obtain ⟨w, _, hwu⟩ := hin u₀ hu₀
  have hbwd_pos : 0 < T.bwdDeg u₀ := by
    rcases hwu with ⟨hwA, huB, hadj⟩ | ⟨hwB, huC, hadj⟩ | ⟨hwC, huA, hadj⟩
    · rw [T.bwdDeg_B huB]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, hadj.symm⟩⟩
    · rw [T.bwdDeg_C huC]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB, hadj.symm⟩⟩
    · rw [T.bwdDeg_A huA]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwC, hadj.symm⟩⟩
  have hc_lt : T.fwdDeg u₀ < k := by
    have := T.fwdDeg_add_bwdDeg u₀; omega
  exact ⟨T.fwdDeg u₀, hc_pos, hc_lt, hconst, hne_all.1, hne_all.2.1, hne_all.2.2, hout, hin⟩

/-- **6-Fiber Rigidity & `Below / K / Above` Partition for any non-trivial SCC `K`:**
    Splits `K` into 6 fibers `(A₀, A₁, B₀, B₁, C₀, C₁)` with exact `XOR` adjacencies,
    and splits `V \ K` into `Below` (downward-closed, `f ≤ c`) and `Above` (upward-closed, `f ≥ c`)
    such that `|A₀| = |A₁| = c - |BelowA|`, `|B₀| = |B₁| = c - |BelowB|`, `|C₀| = |C₁| = c - |BelowC|`. -/
private structure SCCDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (T : BalTri G k) (K : Finset V) where
  c : ℕ
  hc_pos : 0 < c
  hc_lt : c < k
  hconst : ∀ u ∈ K, T.fwdDeg u = c
  A₀ : Finset V
  A₁ : Finset V
  B₀ : Finset V
  B₁ : Finset V
  C₀ : Finset V
  C₁ : Finset V
  BelowA : Finset V
  AboveA : Finset V
  BelowB : Finset V
  AboveB : Finset V
  BelowC : Finset V
  AboveC : Finset V
  -- Disjointness & partitions of K ∩ class:
  hA_K : A₀ ∪ A₁ = K ∩ T.A
  hA_K_disj : Disjoint A₀ A₁
  hB_K : B₀ ∪ B₁ = K ∩ T.B
  hB_K_disj : Disjoint B₀ B₁
  hC_K : C₀ ∪ C₁ = K ∩ T.C
  hC_K_disj : Disjoint C₀ C₁
  -- Disjointness & partitions of A, B, C into Below ⊔ (K ∩ class) ⊔ Above:
  hA_part : BelowA ∪ (K ∩ T.A) ∪ AboveA = T.A
  hA_disj1 : Disjoint BelowA (K ∩ T.A)
  hA_disj2 : Disjoint BelowA AboveA
  hA_disj3 : Disjoint (K ∩ T.A) AboveA
  hB_part : BelowB ∪ (K ∩ T.B) ∪ AboveB = T.B
  hB_disj1 : Disjoint BelowB (K ∩ T.B)
  hB_disj2 : Disjoint BelowB AboveB
  hB_disj3 : Disjoint (K ∩ T.B) AboveB
  hC_part : BelowC ∪ (K ∩ T.C) ∪ AboveC = T.C
  hC_disj1 : Disjoint BelowC (K ∩ T.C)
  hC_disj2 : Disjoint BelowC AboveC
  hC_disj3 : Disjoint (K ∩ T.C) AboveC
  -- Exact XOR adjacencies inside K:
  hAB_00 : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b
  hAB_11 : ∀ a ∈ A₁, ∀ b ∈ B₁, ¬ G.Adj a b
  hAB_01 : ∀ a ∈ A₀, ∀ b ∈ B₁, G.Adj a b
  hAB_10 : ∀ a ∈ A₁, ∀ b ∈ B₀, G.Adj a b
  hBC_00 : ∀ b ∈ B₀, ∀ z ∈ C₀, ¬ G.Adj b z
  hBC_11 : ∀ b ∈ B₁, ∀ z ∈ C₁, ¬ G.Adj b z
  hBC_01 : ∀ b ∈ B₀, ∀ z ∈ C₁, G.Adj b z
  hBC_10 : ∀ b ∈ B₁, ∀ z ∈ C₀, G.Adj b z
  hCA_00 : ∀ z ∈ C₀, ∀ a ∈ A₀, ¬ G.Adj z a
  hCA_11 : ∀ z ∈ C₁, ∀ a ∈ A₁, ¬ G.Adj z a
  hCA_01 : ∀ z ∈ C₀, ∀ a ∈ A₁, G.Adj z a
  hCA_10 : ∀ z ∈ C₁, ∀ a ∈ A₀, G.Adj z a
  -- Complete / empty adjacencies between Below, K, Above:
  hBelowA_KC : ∀ a ∈ BelowA, ∀ z ∈ K ∩ T.C, G.Adj z a
  hBelowA_KB : ∀ a ∈ BelowA, ∀ b ∈ K ∩ T.B, ¬ G.Adj a b
  hAboveA_KB : ∀ a ∈ AboveA, ∀ b ∈ K ∩ T.B, G.Adj a b
  hAboveA_KC : ∀ a ∈ AboveA, ∀ z ∈ K ∩ T.C, ¬ G.Adj z a
  hBelowB_KA : ∀ b ∈ BelowB, ∀ a ∈ K ∩ T.A, G.Adj a b
  hBelowB_KC : ∀ b ∈ BelowB, ∀ z ∈ K ∩ T.C, ¬ G.Adj b z
  hAboveB_KC : ∀ b ∈ AboveB, ∀ z ∈ K ∩ T.C, G.Adj b z
  hAboveB_KA : ∀ b ∈ AboveB, ∀ a ∈ K ∩ T.A, ¬ G.Adj a b
  hBelowC_KB : ∀ z ∈ BelowC, ∀ b ∈ K ∩ T.B, G.Adj b z
  hBelowC_KA : ∀ z ∈ BelowC, ∀ a ∈ K ∩ T.A, ¬ G.Adj z a
  hAboveC_KA : ∀ z ∈ AboveC, ∀ a ∈ K ∩ T.A, G.Adj z a
  hAboveC_KB : ∀ z ∈ AboveC, ∀ b ∈ K ∩ T.B, ¬ G.Adj b z
  -- No forward edge from Below to Above:
  hBelowA_AboveB : ∀ a ∈ BelowA, ∀ b ∈ AboveB, ¬ G.Adj a b
  hBelowB_AboveC : ∀ b ∈ BelowB, ∀ z ∈ AboveC, ¬ G.Adj b z
  hBelowC_AboveA : ∀ z ∈ BelowC, ∀ a ∈ AboveA, ¬ G.Adj z a
  -- Forward-degree bounds on Below and Above:
  hBelowA_deg : ∀ a ∈ BelowA, T.fwdDeg a ≤ c
  hBelowB_deg : ∀ b ∈ BelowB, T.fwdDeg b ≤ c
  hBelowC_deg : ∀ z ∈ BelowC, T.fwdDeg z ≤ c
  hAboveA_deg : ∀ a ∈ AboveA, c ≤ T.fwdDeg a
  hAboveB_deg : ∀ b ∈ AboveB, c ≤ T.fwdDeg b
  hAboveC_deg : ∀ z ∈ AboveC, c ≤ T.fwdDeg z
  -- Equal fiber widths and exact level sums:
  hA_eq : A₀.card = A₁.card
  hB_eq : B₀.card = B₁.card
  hC_eq : C₀.card = C₁.card
  hA_sum : BelowA.card + A₀.card = c
  hB_sum : BelowB.card + B₀.card = c
  hC_sum : BelowC.card + C₀.card = c
  hA_pos : 0 < A₀.card
  hB_pos : 0 < B₀.card
  hC_pos : 0 < C₀.card

/-- Construct the full `SCCDecomp` for any non-trivial SCC `K`. -/
private noncomputable def BalTri.buildSCCDecomp (T : BalTri G k) (K : Finset V)
    (hK_scc : ∀ u ∈ K, ∀ v ∈ K, T.Reach u v)
    (hK_closed : ∀ u ∈ K, ∀ y : V, T.Reach u y → T.Reach y u → y ∈ K)
    (hK_nontriv : 2 ≤ K.card) : SCCDecomp T K := by
  classical
  have hprops := T.nontrivial_scc_props K hK_scc hK_closed hK_nontriv
  choose c hc_pos hc_lt hconst hKA_ne hKB_ne hKC_ne hout hin using hprops
  -- Even parity on (K ∩ A) × (K ∩ B) × (K ∩ C):
  have hparity : ∀ a ∈ K ∩ T.A, ∀ b ∈ K ∩ T.B, ∀ z ∈ K ∩ T.C,
      decide (G.Adj a b) = xor (decide (G.Adj b z)) (decide (G.Adj z a)) := by
    intro a ha b hb z hz
    have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
    have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
    have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
    by_cases hab : G.Adj a b
    · have hpart := T.fwdDeg_eq_partition_C haA hbB hab (by rw [hconst a haK, hconst b hbK]) z hzC
      by_cases hbz : G.Adj b z
      · have hna : ¬ G.Adj a z := fun haz => (hpart.mp haz) hbz
        have hnz : ¬ G.Adj z a := fun hza => hna hza.symm
        simp [hab, hbz, hnz]
      · have haz : G.Adj a z := hpart.mpr hbz
        simp [hab, hbz, haz.symm]
    · by_cases hbz : G.Adj b z
      · have hpart := T.fwdDeg_eq_partition_A hbB hzC hbz (by rw [hconst b hbK, hconst z hzK]) a haA
        have hza : G.Adj z a := by
          have hnba : ¬ G.Adj b a := fun hba => hab hba.symm
          by_contra hnz
          exact hnba (hpart.mpr hnz)
        simp [hab, hbz, hza]
      · by_cases hza : G.Adj z a
        · have hpart := T.fwdDeg_eq_partition_B hzC haA hza (by rw [hconst z hzK, hconst a haK]) b hbB
          have hzb : G.Adj z b := hpart.mpr (fun hab' => hab hab')
          exact False.elim (hbz hzb.symm)
        · simp [hab, hbz, hza]
  -- Pick anchor vertices a₀ ∈ K ∩ A, c₀ ∈ K ∩ C:
  let a₀ : V := hKA_ne.choose
  have ha₀ : a₀ ∈ K ∩ T.A := hKA_ne.choose_spec
  let c₀ : V := hKC_ne.choose
  have hc₀ : c₀ ∈ K ∩ T.C := hKC_ne.choose_spec
  let bitA (a : V) : Bool := decide (G.Adj c₀ a)
  let bitB (b : V) : Bool := decide (G.Adj b c₀)
  let bitC (z : V) : Bool := xor (decide (G.Adj z a₀)) (decide (G.Adj c₀ a₀))
  have hxor_AB : ∀ a ∈ K ∩ T.A, ∀ b ∈ K ∩ T.B, decide (G.Adj a b) = xor (bitA a) (bitB b) := by
    intro a ha b hb
    have hp := hparity a ha b hb c₀ hc₀
    simp only [bitA, bitB]
    rw [hp, Bool.xor_comm]
  have hxor_BC : ∀ b ∈ K ∩ T.B, ∀ z ∈ K ∩ T.C, decide (G.Adj b z) = xor (bitB b) (bitC z) := by
    intro b hb z hz
    have hp1 := hparity a₀ ha₀ b hb z hz
    have hp2 := hparity a₀ ha₀ b hb c₀ hc₀
    simp only [bitB, bitC]
    rw [hp2] at hp1
    revert hp1
    cases decide (G.Adj b z) <;> cases decide (G.Adj z a₀) <;>
      cases decide (G.Adj b c₀) <;> cases decide (G.Adj c₀ a₀) <;> decide
  have hxor_CA : ∀ z ∈ K ∩ T.C, ∀ a ∈ K ∩ T.A, decide (G.Adj z a) = xor (bitC z) (bitA a) := by
    intro z hz a ha
    let b₀ : V := hKB_ne.choose
    have hb₀ : b₀ ∈ K ∩ T.B := hKB_ne.choose_spec
    have hp := hparity a ha b₀ hb₀ z hz
    have h1 := hxor_AB a ha b₀ hb₀
    have h2 := hxor_BC b₀ hb₀ z hz
    rw [h1, h2] at hp
    revert hp
    cases bitA a <;> cases bitB b₀ <;> cases bitC z <;> cases decide (G.Adj z a) <;> decide
  let A₀ := (K ∩ T.A).filter (fun a => bitA a = false)
  let A₁ := (K ∩ T.A).filter (fun a => bitA a = true)
  let B₀ := (K ∩ T.B).filter (fun b => bitB b = false)
  let B₁ := (K ∩ T.B).filter (fun b => bitB b = true)
  let C₀ := (K ∩ T.C).filter (fun z => bitC z = false)
  let C₁ := (K ∩ T.C).filter (fun z => bitC z = true)
  let BelowA := (T.A \ K).filter (fun a => ∀ z ∈ K ∩ T.C, G.Adj z a)
  let AboveA := (T.A \ K).filter (fun a => ∀ b ∈ K ∩ T.B, G.Adj a b)
  let BelowB := (T.B \ K).filter (fun b => ∀ a ∈ K ∩ T.A, G.Adj a b)
  let AboveB := (T.B \ K).filter (fun b => ∀ z ∈ K ∩ T.C, G.Adj b z)
  let BelowC := (T.C \ K).filter (fun z => ∀ b ∈ K ∩ T.B, G.Adj b z)
  let AboveC := (T.C \ K).filter (fun z => ∀ a ∈ K ∩ T.A, G.Adj z a)
  -- Helper: every vertex in K ∩ A has an edge from K ∩ C and to K ∩ B, etc.
  have hin_A : ∀ a ∈ K ∩ T.A, ∃ z ∈ K ∩ T.C, G.Adj z a := by
    intro a ha
    obtain ⟨u, huK, hedge⟩ := hin a (Finset.mem_inter.mp ha).1
    have haA := (Finset.mem_inter.mp ha).2
    rcases hedge with ⟨_, haB, _⟩ | ⟨_, haC, _⟩ | ⟨huC, _, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hAB haA) haB)
    · exact False.elim ((Finset.disjoint_right.mp T.hCA haA) haC)
    · exact ⟨u, Finset.mem_inter.mpr ⟨huK, huC⟩, hadj⟩
  have hout_A : ∀ a ∈ K ∩ T.A, ∃ b ∈ K ∩ T.B, G.Adj a b := by
    intro a ha
    obtain ⟨v, hvK, hedge⟩ := hout a (Finset.mem_inter.mp ha).1
    have haA := (Finset.mem_inter.mp ha).2
    rcases hedge with ⟨_, hvB, hadj⟩ | ⟨haB, _, _⟩ | ⟨haC, _, _⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvK, hvB⟩, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hAB haA) haB)
    · exact False.elim ((Finset.disjoint_right.mp T.hCA haA) haC)
  have hin_B : ∀ b ∈ K ∩ T.B, ∃ a ∈ K ∩ T.A, G.Adj a b := by
    intro b hb
    obtain ⟨u, huK, hedge⟩ := hin b (Finset.mem_inter.mp hb).1
    have hbB := (Finset.mem_inter.mp hb).2
    rcases hedge with ⟨huA, _, hadj⟩ | ⟨_, hbC, _⟩ | ⟨_, hbA, _⟩
    · exact ⟨u, Finset.mem_inter.mpr ⟨huK, huA⟩, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hBC hbB) hbC)
    · exact False.elim ((Finset.disjoint_right.mp T.hAB hbB) hbA)
  have hout_B : ∀ b ∈ K ∩ T.B, ∃ z ∈ K ∩ T.C, G.Adj b z := by
    intro b hb
    obtain ⟨v, hvK, hedge⟩ := hout b (Finset.mem_inter.mp hb).1
    have hbB := (Finset.mem_inter.mp hb).2
    rcases hedge with ⟨hbA, _, _⟩ | ⟨_, hvC, hadj⟩ | ⟨hbC, _, _⟩
    · exact False.elim ((Finset.disjoint_right.mp T.hAB hbB) hbA)
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvK, hvC⟩, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hBC hbB) hbC)
  have hin_C : ∀ z ∈ K ∩ T.C, ∃ b ∈ K ∩ T.B, G.Adj b z := by
    intro z hz
    obtain ⟨u, huK, hedge⟩ := hin z (Finset.mem_inter.mp hz).1
    have hzC := (Finset.mem_inter.mp hz).2
    rcases hedge with ⟨_, hzB, _⟩ | ⟨huB, _, hadj⟩ | ⟨_, hzA, _⟩
    · exact False.elim ((Finset.disjoint_right.mp T.hBC hzC) hzB)
    · exact ⟨u, Finset.mem_inter.mpr ⟨huK, huB⟩, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hCA hzC) hzA)
  have hout_C : ∀ z ∈ K ∩ T.C, ∃ a ∈ K ∩ T.A, G.Adj z a := by
    intro z hz
    obtain ⟨v, hvK, hedge⟩ := hout z (Finset.mem_inter.mp hz).1
    have hzC := (Finset.mem_inter.mp hz).2
    rcases hedge with ⟨hzA, _, _⟩ | ⟨hzB, _, _⟩ | ⟨_, hvA, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hCA hzC) hzA)
    · exact False.elim ((Finset.disjoint_right.mp T.hBC hzC) hzB)
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvK, hvA⟩, hadj⟩
  -- Outside classification on A \ K:
  have hout_A_dich : ∀ a ∈ T.A \ K,
      (∀ z ∈ K ∩ T.C, G.Adj z a) ∧ (∀ b ∈ K ∩ T.B, ¬ G.Adj a b) ∨
      (∀ b ∈ K ∩ T.B, G.Adj a b) ∧ (∀ z ∈ K ∩ T.C, ¬ G.Adj z a) := by
    intro a ha
    have haA := (Finset.mem_sdiff.mp ha).1
    have haK := (Finset.mem_sdiff.mp ha).2
    have hno_both : ∀ b ∈ K ∩ T.B, ∀ z ∈ K ∩ T.C, ¬ (G.Adj a b ∧ G.Adj z a) := by
      intro b hb z hz ⟨hab, hza⟩
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have h1 : T.Reach z a := Relation.ReflTransGen.single (Or.inr (Or.inr ⟨hzC, haA, hza⟩))
      have h2 : T.Reach a z := Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inl ⟨haA, hbB, hab⟩)) (hK_scc b hbK z hzK)
      exact haK (hK_closed z hzK a h1 h2)
    by_cases hex : ∃ b ∈ K ∩ T.B, G.Adj a b
    · right
      obtain ⟨b₁, hb₁, hab₁⟩ := hex
      have hnoC : ∀ z ∈ K ∩ T.C, ¬ G.Adj z a := fun z hz hza => hno_both b₁ hb₁ z hz ⟨hab₁, hza⟩
      refine ⟨fun b hb => ?_, hnoC⟩
      obtain ⟨z, hz, hbz⟩ := hout_B b hb
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have hpart := T.fwdDeg_eq_partition_A hbB hzC hbz (by rw [hconst b hbK, hconst z hzK]) a haA
      exact (hpart.mpr (hnoC z hz)).symm
    · left
      push Not at hex
      refine ⟨fun z hz => ?_, hex⟩
      obtain ⟨b, hb, hbz⟩ := hin_C z hz
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have hpart := T.fwdDeg_eq_partition_A hbB hzC hbz (by rw [hconst b hbK, hconst z hzK]) a haA
      by_contra hnz
      exact hex b hb (hpart.mpr hnz).symm
  -- Outside classification on B \ K:
  have hout_B_dich : ∀ b ∈ T.B \ K,
      (∀ a ∈ K ∩ T.A, G.Adj a b) ∧ (∀ z ∈ K ∩ T.C, ¬ G.Adj b z) ∨
      (∀ z ∈ K ∩ T.C, G.Adj b z) ∧ (∀ a ∈ K ∩ T.A, ¬ G.Adj a b) := by
    intro b hb
    have hbB := (Finset.mem_sdiff.mp hb).1
    have hbK := (Finset.mem_sdiff.mp hb).2
    have hno_both : ∀ z ∈ K ∩ T.C, ∀ a ∈ K ∩ T.A, ¬ (G.Adj b z ∧ G.Adj a b) := by
      intro z hz a ha ⟨hbz, hab⟩
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have h1 : T.Reach a b := Relation.ReflTransGen.single (Or.inl ⟨haA, hbB, hab⟩)
      have h2 : T.Reach b a := Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨hbB, hzC, hbz⟩))) (hK_scc z hzK a haK)
      exact hbK (hK_closed a haK b h1 h2)
    by_cases hex : ∃ z ∈ K ∩ T.C, G.Adj b z
    · right
      obtain ⟨z₁, hz₁, hbz₁⟩ := hex
      have hnoA : ∀ a ∈ K ∩ T.A, ¬ G.Adj a b := fun a ha hab => hno_both z₁ hz₁ a ha ⟨hbz₁, hab⟩
      refine ⟨fun z hz => ?_, hnoA⟩
      obtain ⟨a, ha, hza⟩ := hout_C z hz
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have hpart := T.fwdDeg_eq_partition_B hzC haA hza (by rw [hconst z hzK, hconst a haK]) b hbB
      exact (hpart.mpr (fun hab => hnoA a ha hab)).symm
    · left
      push Not at hex
      refine ⟨fun a ha => ?_, hex⟩
      obtain ⟨z, hz, hza⟩ := hin_A a ha
      have hzK := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have hpart := T.fwdDeg_eq_partition_B hzC haA hza (by rw [hconst z hzK, hconst a haK]) b hbB
      by_contra hna
      exact hex z hz (hpart.mpr hna).symm
  -- Outside classification on C \ K:
  have hout_C_dich : ∀ z ∈ T.C \ K,
      (∀ b ∈ K ∩ T.B, G.Adj b z) ∧ (∀ a ∈ K ∩ T.A, ¬ G.Adj z a) ∨
      (∀ a ∈ K ∩ T.A, G.Adj z a) ∧ (∀ b ∈ K ∩ T.B, ¬ G.Adj b z) := by
    intro z hz
    have hzC := (Finset.mem_sdiff.mp hz).1
    have hzK := (Finset.mem_sdiff.mp hz).2
    have hno_both : ∀ a ∈ K ∩ T.A, ∀ b ∈ K ∩ T.B, ¬ (G.Adj z a ∧ G.Adj b z) := by
      intro a ha b hb ⟨hza, hbz⟩
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have h1 : T.Reach b z := Relation.ReflTransGen.single (Or.inr (Or.inl ⟨hbB, hzC, hbz⟩))
      have h2 : T.Reach z b := Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨hzC, haA, hza⟩))) (hK_scc a haK b hbK)
      exact hzK (hK_closed b hbK z h1 h2)
    by_cases hex : ∃ a ∈ K ∩ T.A, G.Adj z a
    · right
      obtain ⟨a₁, ha₁, hza₁⟩ := hex
      have hnoB : ∀ b ∈ K ∩ T.B, ¬ G.Adj b z := fun b hb hbz => hno_both a₁ ha₁ b hb ⟨hza₁, hbz⟩
      refine ⟨fun a ha => ?_, hnoB⟩
      obtain ⟨b, hb, hab⟩ := hout_A a ha
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have hpart := T.fwdDeg_eq_partition_C haA hbB hab (by rw [hconst a haK, hconst b hbK]) z hzC
      exact (hpart.mpr (fun hbz => hnoB b hb hbz)).symm
    · left
      push Not at hex
      refine ⟨fun b hb => ?_, hex⟩
      obtain ⟨a, ha, hab⟩ := hin_B b hb
      have haK := (Finset.mem_inter.mp ha).1; have haA := (Finset.mem_inter.mp ha).2
      have hbK := (Finset.mem_inter.mp hb).1; have hbB := (Finset.mem_inter.mp hb).2
      have hpart := T.fwdDeg_eq_partition_C haA hbB hab (by rw [hconst a haK, hconst b hbK]) z hzC
      by_contra hnb
      exact hex a ha (hpart.mpr hnb).symm
  -- Nonemptiness of all 6 fibers (following a 6-step path flips bits at every step!):
  have hfib_ne : A₀.Nonempty ∧ A₁.Nonempty ∧ B₀.Nonempty ∧ B₁.Nonempty ∧ C₀.Nonempty ∧ C₁.Nonempty := by
    have hstepA : ∀ a ∈ K ∩ T.A, ∃ b ∈ K ∩ T.B, bitB b = !bitA a := by
      intro a ha; obtain ⟨b, hb, hab⟩ := hout_A a ha
      have hx := hxor_AB a ha b hb; simp only [hab, decide_true] at hx
      exact ⟨b, hb, by revert hx; cases bitA a <;> cases bitB b <;> decide⟩
    have hstepB : ∀ b ∈ K ∩ T.B, ∃ z ∈ K ∩ T.C, bitC z = !bitB b := by
      intro b hb; obtain ⟨z, hz, hbz⟩ := hout_B b hb
      have hx := hxor_BC b hb z hz; simp only [hbz, decide_true] at hx
      exact ⟨z, hz, by revert hx; cases bitB b <;> cases bitC z <;> decide⟩
    have hstepC : ∀ z ∈ K ∩ T.C, ∃ a ∈ K ∩ T.A, bitA a = !bitC z := by
      intro z hz; obtain ⟨a, ha, hza⟩ := hout_C z hz
      have hx := hxor_CA z hz a ha; simp only [hza, decide_true] at hx
      exact ⟨a, ha, by revert hx; cases bitC z <;> cases bitA a <;> decide⟩
    obtain ⟨b1, hb1, h1⟩ := hstepA a₀ ha₀
    obtain ⟨c1, hc1, h2⟩ := hstepB b1 hb1
    obtain ⟨a1, ha1, h3⟩ := hstepC c1 hc1
    obtain ⟨b2, hb2, h4⟩ := hstepA a1 ha1
    obtain ⟨c2, hc2, h5⟩ := hstepB b2 hb2
    cases h0 : bitA a₀
    · exact ⟨⟨a₀, Finset.mem_filter.mpr ⟨ha₀, h0⟩⟩,
             ⟨a1, Finset.mem_filter.mpr ⟨ha1, by simp [h3, h2, h1, h0]⟩⟩,
             ⟨b2, Finset.mem_filter.mpr ⟨hb2, by simp [h4, h3, h2, h1, h0]⟩⟩,
             ⟨b1, Finset.mem_filter.mpr ⟨hb1, by simp [h1, h0]⟩⟩,
             ⟨c1, Finset.mem_filter.mpr ⟨hc1, by simp [h2, h1, h0]⟩⟩,
             ⟨c2, Finset.mem_filter.mpr ⟨hc2, by simp [h5, h4, h3, h2, h1, h0]⟩⟩⟩
    · exact ⟨⟨a1, Finset.mem_filter.mpr ⟨ha1, by simp [h3, h2, h1, h0]⟩⟩,
             ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, h0⟩⟩,
             ⟨b1, Finset.mem_filter.mpr ⟨hb1, by simp [h1, h0]⟩⟩,
             ⟨b2, Finset.mem_filter.mpr ⟨hb2, by simp [h4, h3, h2, h1, h0]⟩⟩,
             ⟨c2, Finset.mem_filter.mpr ⟨hc2, by simp [h5, h4, h3, h2, h1, h0]⟩⟩,
             ⟨c1, Finset.mem_filter.mpr ⟨hc1, by simp [h2, h1, h0]⟩⟩⟩
  -- Compute exact neighbor sets in B of a ∈ A₀ and a ∈ A₁ (giving BelowB.card + B₁.card = c and BelowB.card + B₀.card = c!):
  have hB_part_eq : BelowB ∪ (K ∩ T.B) ∪ AboveB = T.B := by
    ext b; simp only [Finset.mem_union, BelowB, AboveB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((⟨⟨hb, _⟩, _⟩ | ⟨_, hb⟩) | ⟨⟨hb, _⟩, _⟩) <;> exact hb
    · intro hb
      by_cases hbK : b ∈ K
      · exact Or.inl (Or.inr ⟨hbK, hb⟩)
      · rcases hout_B_dich b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Or.inl ⟨⟨hb, hbK⟩, fun a ha => h1 a (Finset.mem_inter.mpr ha)⟩)
        · exact Or.inr ⟨⟨hb, hbK⟩, fun z hz => h2 z (Finset.mem_inter.mpr hz)⟩
  have hA_part_eq : BelowA ∪ (K ∩ T.A) ∪ AboveA = T.A := by
    ext a; simp only [Finset.mem_union, BelowA, AboveA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((⟨⟨ha, _⟩, _⟩ | ⟨_, ha⟩) | ⟨⟨ha, _⟩, _⟩) <;> exact ha
    · intro ha
      by_cases haK : a ∈ K
      · exact Or.inl (Or.inr ⟨haK, ha⟩)
      · rcases hout_A_dich a (Finset.mem_sdiff.mpr ⟨ha, haK⟩) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Or.inl ⟨⟨ha, haK⟩, fun z hz => h1 z (Finset.mem_inter.mpr hz)⟩)
        · exact Or.inr ⟨⟨ha, haK⟩, fun b hb => h2 b (Finset.mem_inter.mpr hb)⟩
  have hC_part_eq : BelowC ∪ (K ∩ T.C) ∪ AboveC = T.C := by
    ext z; simp only [Finset.mem_union, BelowC, AboveC, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((⟨⟨hz, _⟩, _⟩ | ⟨_, hz⟩) | ⟨⟨hz, _⟩, _⟩) <;> exact hz
    · intro hz
      by_cases hzK : z ∈ K
      · exact Or.inl (Or.inr ⟨hzK, hz⟩)
      · rcases hout_C_dich z (Finset.mem_sdiff.mpr ⟨hz, hzK⟩) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Or.inl ⟨⟨hz, hzK⟩, fun b hb => h1 b (Finset.mem_inter.mpr hb)⟩)
        · exact Or.inr ⟨⟨hz, hzK⟩, fun a ha => h2 a (Finset.mem_inter.mpr ha)⟩
  have hB_sums : BelowB.card + B₁.card = c ∧ BelowB.card + B₀.card = c := by
    have hcount : ∀ (a : V) (ba : Bool), a ∈ K ∩ T.A → bitA a = ba →
        BelowB.card + ((K ∩ T.B).filter (fun b => bitB b = !ba)).card = c := by
      intro a ba ha hba
      have hdisj : Disjoint BelowB ((K ∩ T.B).filter (fun b => bitB b = !ba)) := by
        rw [Finset.disjoint_left]; intro b hb1 hb2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hb2).1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      have heq : BelowB ∪ (K ∩ T.B).filter (fun b => bitB b = !ba) = T.B.filter (G.Adj a) := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (hb | ⟨hbK, hbb⟩)
          · refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2 a ha⟩
          · have hx := hxor_AB a ha b hbK
            rw [hba, hbb] at hx
            have hadj : G.Adj a b := of_decide_eq_true (by rw [hx]; cases ba <;> decide)
            exact ⟨(Finset.mem_inter.mp hbK).2, hadj⟩
        · rintro ⟨hbB, hadj⟩
          by_cases hbK : b ∈ K
          · right
            have hbi : b ∈ K ∩ T.B := Finset.mem_inter.mpr ⟨hbK, hbB⟩
            have hx := hxor_AB a ha b hbi
            simp only [hadj, decide_true, hba] at hx
            exact ⟨hbi, by revert hx; cases ba <;> cases bitB b <;> decide⟩
          · left
            rcases hout_B_dich b (Finset.mem_sdiff.mpr ⟨hbB, hbK⟩) with ⟨h1, _⟩ | ⟨_, hnoA⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbB, hbK⟩, h1⟩
            · exact False.elim (hnoA a ha hadj)
      rw [heq, ← T.fwdDeg_A (Finset.mem_inter.mp ha).2, hconst a (Finset.mem_inter.mp ha).1]
    obtain ⟨x0, hx0⟩ := hfib_ne.1
    obtain ⟨x1, hx1⟩ := hfib_ne.2.1
    exact ⟨hcount x0 false (Finset.mem_filter.mp hx0).1 (Finset.mem_filter.mp hx0).2,
           hcount x1 true (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2⟩
  have hC_sums : BelowC.card + C₁.card = c ∧ BelowC.card + C₀.card = c := by
    have hcount : ∀ (b : V) (bb : Bool), b ∈ K ∩ T.B → bitB b = bb →
        BelowC.card + ((K ∩ T.C).filter (fun z => bitC z = !bb)).card = c := by
      intro b bb hb hbb
      have hdisj : Disjoint BelowC ((K ∩ T.C).filter (fun z => bitC z = !bb)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hz2).1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      have heq : BelowC ∪ (K ∩ T.C).filter (fun z => bitC z = !bb) = T.C.filter (G.Adj b) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (hz | ⟨hzK, hzb⟩)
          · refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2 b hb⟩
          · have hx := hxor_BC b hb z hzK
            rw [hbb, hzb] at hx
            have hadj : G.Adj b z := of_decide_eq_true (by rw [hx]; cases bb <;> decide)
            exact ⟨(Finset.mem_inter.mp hzK).2, hadj⟩
        · rintro ⟨hzC, hadj⟩
          by_cases hzK : z ∈ K
          · right
            have hzi : z ∈ K ∩ T.C := Finset.mem_inter.mpr ⟨hzK, hzC⟩
            have hx := hxor_BC b hb z hzi
            simp only [hadj, decide_true, hbb] at hx
            exact ⟨hzi, by revert hx; cases bb <;> cases bitC z <;> decide⟩
          · left
            rcases hout_C_dich z (Finset.mem_sdiff.mpr ⟨hzC, hzK⟩) with ⟨h1, _⟩ | ⟨_, hnoB⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzC, hzK⟩, h1⟩
            · exact False.elim (hnoB b hb hadj)
      rw [heq, ← T.fwdDeg_B (Finset.mem_inter.mp hb).2, hconst b (Finset.mem_inter.mp hb).1]
    obtain ⟨y0, hy0⟩ := hfib_ne.2.2.1
    obtain ⟨y1, hy1⟩ := hfib_ne.2.2.2.1
    exact ⟨hcount y0 false (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2,
           hcount y1 true (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy1).2⟩
  have hA_sums : BelowA.card + A₁.card = c ∧ BelowA.card + A₀.card = c := by
    have hcount : ∀ (z : V) (bz : Bool), z ∈ K ∩ T.C → bitC z = bz →
        BelowA.card + ((K ∩ T.A).filter (fun a => bitA a = !bz)).card = c := by
      intro z bz hz hbz
      have hdisj : Disjoint BelowA ((K ∩ T.A).filter (fun a => bitA a = !bz)) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp ha2).1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      have heq : BelowA ∪ (K ∩ T.A).filter (fun a => bitA a = !bz) = T.A.filter (G.Adj z) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (ha | ⟨haK, hab⟩)
          · refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2 z hz⟩
          · have hx := hxor_CA z hz a haK
            rw [hbz, hab] at hx
            have hadj : G.Adj z a := of_decide_eq_true (by rw [hx]; cases bz <;> decide)
            exact ⟨(Finset.mem_inter.mp haK).2, hadj⟩
        · rintro ⟨haA, hadj⟩
          by_cases haK : a ∈ K
          · right
            have hai : a ∈ K ∩ T.A := Finset.mem_inter.mpr ⟨haK, haA⟩
            have hx := hxor_CA z hz a hai
            simp only [hadj, decide_true, hbz] at hx
            exact ⟨hai, by revert hx; cases bz <;> cases bitA a <;> decide⟩
          · left
            rcases hout_A_dich a (Finset.mem_sdiff.mpr ⟨haA, haK⟩) with ⟨h1, _⟩ | ⟨_, hnoC⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, haK⟩, h1⟩
            · exact False.elim (hnoC z hz hadj)
      rw [heq, ← T.fwdDeg_C (Finset.mem_inter.mp hz).2, hconst z (Finset.mem_inter.mp hz).1]
    obtain ⟨z0, hz0⟩ := hfib_ne.2.2.2.2.1
    obtain ⟨z1, hz1⟩ := hfib_ne.2.2.2.2.2
    exact ⟨hcount z0 false (Finset.mem_filter.mp hz0).1 (Finset.mem_filter.mp hz0).2,
           hcount z1 true (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz1).2⟩
  refine
    { c := c, hc_pos := hc_pos, hc_lt := hc_lt, hconst := hconst
      A₀ := A₀, A₁ := A₁, B₀ := B₀, B₁ := B₁, C₀ := C₀, C₁ := C₁
      BelowA := BelowA, AboveA := AboveA, BelowB := BelowB, AboveB := AboveB,
      BelowC := BelowC, AboveC := AboveC
      hA_K := by ext a; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; cases bitA a <;> simp
      hA_K_disj := by rw [Finset.disjoint_left]; intro a h1 h2; simp [A₀, A₁] at h1 h2; rw [h1.2] at h2; cases h2.2
      hB_K := by ext b; simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]; cases bitB b <;> simp
      hB_K_disj := by rw [Finset.disjoint_left]; intro b h1 h2; simp [B₀, B₁] at h1 h2; rw [h1.2] at h2; cases h2.2
      hC_K := by ext z; simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter]; cases bitC z <;> simp
      hC_K_disj := by rw [Finset.disjoint_left]; intro z h1 h2; simp [C₀, C₁] at h1 h2; rw [h1.2] at h2; cases h2.2
      hA_part := hA_part_eq
      hA_disj1 := by rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).1
      hA_disj2 := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rcases hout_A_dich a (Finset.mem_filter.mp h1).1 with ⟨_, hnoB⟩ | ⟨_, hnoC⟩
        · obtain ⟨b, hb⟩ := hKB_ne; exact hnoB b hb ((Finset.mem_filter.mp h2).2 b hb)
        · obtain ⟨z, hz⟩ := hKC_ne; exact hnoC z hz ((Finset.mem_filter.mp h1).2 z hz)
      hA_disj3 := by rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      hB_part := hB_part_eq
      hB_disj1 := by rw [Finset.disjoint_left]; intro b h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).1
      hB_disj2 := by
        rw [Finset.disjoint_left]; intro b h1 h2
        rcases hout_B_dich b (Finset.mem_filter.mp h1).1 with ⟨_, hnoC⟩ | ⟨_, hnoA⟩
        · obtain ⟨z, hz⟩ := hKC_ne; exact hnoC z hz ((Finset.mem_filter.mp h2).2 z hz)
        · obtain ⟨a, ha⟩ := hKA_ne; exact hnoA a ha ((Finset.mem_filter.mp h1).2 a ha)
      hB_disj3 := by rw [Finset.disjoint_left]; intro b h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      hC_part := hC_part_eq
      hC_disj1 := by rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).1
      hC_disj2 := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases hout_C_dich z (Finset.mem_filter.mp h1).1 with ⟨_, hnoA⟩ | ⟨_, hnoB⟩
        · obtain ⟨a, ha⟩ := hKA_ne; exact hnoA a ha ((Finset.mem_filter.mp h2).2 a ha)
        · obtain ⟨b, hb⟩ := hKB_ne; exact hnoB b hb ((Finset.mem_filter.mp h1).2 b hb)
      hC_disj3 := by rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      hAB_00 := fun a ha b hb hadj => by
        have hx := hxor_AB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        simp [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hadj] at hx
      hAB_11 := fun a ha b hb hadj => by
        have hx := hxor_AB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        simp [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hadj] at hx
      hAB_01 := fun a ha b hb => by
        have hx := hxor_AB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hx
        exact of_decide_eq_true hx
      hAB_10 := fun a ha b hb => by
        have hx := hxor_AB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hx
        exact of_decide_eq_true hx
      hBC_00 := fun b hb z hz hadj => by
        have hx := hxor_BC b (Finset.mem_filter.mp hb).1 z (Finset.mem_filter.mp hz).1
        simp [(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hz).2, hadj] at hx
      hBC_11 := fun b hb z hz hadj => by
        have hx := hxor_BC b (Finset.mem_filter.mp hb).1 z (Finset.mem_filter.mp hz).1
        simp [(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hz).2, hadj] at hx
      hBC_01 := fun b hb z hz => by
        have hx := hxor_BC b (Finset.mem_filter.mp hb).1 z (Finset.mem_filter.mp hz).1
        rw [(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hz).2] at hx
        exact of_decide_eq_true hx
      hBC_10 := fun b hb z hz => by
        have hx := hxor_BC b (Finset.mem_filter.mp hb).1 z (Finset.mem_filter.mp hz).1
        rw [(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hz).2] at hx
        exact of_decide_eq_true hx
      hCA_00 := fun z hz a ha hadj => by
        have hx := hxor_CA z (Finset.mem_filter.mp hz).1 a (Finset.mem_filter.mp ha).1
        simp [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp ha).2, hadj] at hx
      hCA_11 := fun z hz a ha hadj => by
        have hx := hxor_CA z (Finset.mem_filter.mp hz).1 a (Finset.mem_filter.mp ha).1
        simp [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp ha).2, hadj] at hx
      hCA_01 := fun z hz a ha => by
        have hx := hxor_CA z (Finset.mem_filter.mp hz).1 a (Finset.mem_filter.mp ha).1
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp ha).2] at hx
        exact of_decide_eq_true hx
      hCA_10 := fun z hz a ha => by
        have hx := hxor_CA z (Finset.mem_filter.mp hz).1 a (Finset.mem_filter.mp ha).1
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp ha).2] at hx
        exact of_decide_eq_true hx
      hBelowA_KC := fun a ha z hz => (Finset.mem_filter.mp ha).2 z hz
      hBelowA_KB := fun a ha b hb => by
        rcases hout_A_dich a (Finset.mem_filter.mp ha).1 with ⟨_, hnoB⟩ | ⟨_, hnoC⟩
        · exact hnoB b hb
        · obtain ⟨z, hz⟩ := hKC_ne; exact False.elim (hnoC z hz ((Finset.mem_filter.mp ha).2 z hz))
      hAboveA_KB := fun a ha b hb => (Finset.mem_filter.mp ha).2 b hb
      hAboveA_KC := fun a ha z hz => by
        rcases hout_A_dich a (Finset.mem_filter.mp ha).1 with ⟨_, hnoB⟩ | ⟨_, hnoC⟩
        · obtain ⟨b, hb⟩ := hKB_ne; exact False.elim (hnoB b hb ((Finset.mem_filter.mp ha).2 b hb))
        · exact hnoC z hz
      hBelowB_KA := fun b hb a ha => (Finset.mem_filter.mp hb).2 a ha
      hBelowB_KC := fun b hb z hz => by
        rcases hout_B_dich b (Finset.mem_filter.mp hb).1 with ⟨_, hnoC⟩ | ⟨_, hnoA⟩
        · exact hnoC z hz
        · obtain ⟨a, ha⟩ := hKA_ne; exact False.elim (hnoA a ha ((Finset.mem_filter.mp hb).2 a ha))
      hAboveB_KC := fun b hb z hz => (Finset.mem_filter.mp hb).2 z hz
      hAboveB_KA := fun b hb a ha => by
        rcases hout_B_dich b (Finset.mem_filter.mp hb).1 with ⟨_, hnoC⟩ | ⟨_, hnoA⟩
        · obtain ⟨z, hz⟩ := hKC_ne; exact False.elim (hnoC z hz ((Finset.mem_filter.mp hb).2 z hz))
        · exact hnoA a ha
      hBelowC_KB := fun z hz b hb => (Finset.mem_filter.mp hz).2 b hb
      hBelowC_KA := fun z hz a ha => by
        rcases hout_C_dich z (Finset.mem_filter.mp hz).1 with ⟨_, hnoA⟩ | ⟨_, hnoB⟩
        · exact hnoA a ha
        · obtain ⟨b, hb⟩ := hKB_ne; exact False.elim (hnoB b hb ((Finset.mem_filter.mp hz).2 b hb))
      hAboveC_KA := fun z hz a ha => (Finset.mem_filter.mp hz).2 a ha
      hAboveC_KB := fun z hz b hb => by
        rcases hout_C_dich z (Finset.mem_filter.mp hz).1 with ⟨_, hnoA⟩ | ⟨_, hnoB⟩
        · obtain ⟨a, ha⟩ := hKA_ne; exact False.elim (hnoA a ha ((Finset.mem_filter.mp hz).2 a ha))
        · exact hnoB b hb
      hBelowA_AboveB := fun a ha b hb hab => by
        obtain ⟨z, hz⟩ := hKC_ne
        exact T.not_triangle hab ((Finset.mem_filter.mp ha).2 z hz).symm ((Finset.mem_filter.mp hb).2 z hz)
      hBelowB_AboveC := fun b hb z hz hbz => by
        obtain ⟨a, ha⟩ := hKA_ne
        exact T.not_triangle hbz ((Finset.mem_filter.mp hb).2 a ha).symm ((Finset.mem_filter.mp hz).2 a ha)
      hBelowC_AboveA := fun z hz a ha hza => by
        obtain ⟨b, hb⟩ := hKB_ne
        exact T.not_triangle hza ((Finset.mem_filter.mp hz).2 b hb).symm ((Finset.mem_filter.mp ha).2 b hb)
      hBelowA_deg := fun a ha => by
        obtain ⟨z, hz⟩ := hKC_ne
        have h1 := T.fwdDeg_mono (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hz).2,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2 z hz⟩))
        rwa [hconst z (Finset.mem_inter.mp hz).1] at h1
      hBelowB_deg := fun b hb => by
        obtain ⟨a, ha⟩ := hKA_ne
        have h1 := T.fwdDeg_mono (Or.inl ⟨(Finset.mem_inter.mp ha).2,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2 a ha⟩)
        rwa [hconst a (Finset.mem_inter.mp ha).1] at h1
      hBelowC_deg := fun z hz => by
        obtain ⟨b, hb⟩ := hKB_ne
        have h1 := T.fwdDeg_mono (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hb).2,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2 b hb⟩))
        rwa [hconst b (Finset.mem_inter.mp hb).1] at h1
      hAboveA_deg := fun a ha => by
        obtain ⟨b, hb⟩ := hKB_ne
        have h1 := T.fwdDeg_mono (Or.inl ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_inter.mp hb).2, (Finset.mem_filter.mp ha).2 b hb⟩)
        rwa [hconst b (Finset.mem_inter.mp hb).1] at h1
      hAboveB_deg := fun b hb => by
        obtain ⟨z, hz⟩ := hKC_ne
        have h1 := T.fwdDeg_mono (Or.inr (Or.inl ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1,
          (Finset.mem_inter.mp hz).2, (Finset.mem_filter.mp hb).2 z hz⟩))
        rwa [hconst z (Finset.mem_inter.mp hz).1] at h1
      hAboveC_deg := fun z hz => by
        obtain ⟨a, ha⟩ := hKA_ne
        have h1 := T.fwdDeg_mono (Or.inr (Or.inr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1,
          (Finset.mem_inter.mp ha).2, (Finset.mem_filter.mp hz).2 a ha⟩))
        rwa [hconst a (Finset.mem_inter.mp ha).1] at h1
      hA_eq := by omega
      hB_eq := by omega
      hC_eq := by omega
      hA_sum := hA_sums.2
      hB_sum := hB_sums.2
      hC_sum := hC_sums.2
      hA_pos := hfib_ne.1.card_pos
      hB_pos := hfib_ne.2.2.1.card_pos
      hC_pos := hfib_ne.2.2.2.2.1.card_pos }

/-- Exact cross-edge symmetry `e(X, Y) = e(Y, X)`. -/
private lemma BalTri.crossEdges_symm (T : BalTri G k) (X Y : Finset V) :
    T.crossEdges X Y = T.crossEdges Y X := by
  simp only [BalTri.crossEdges]
  have h : ∀ (U W : Finset V), (∑ u ∈ U, (W.filter (G.Adj u)).card) =
      ∑ u ∈ U, ∑ w ∈ W, if G.Adj u w then 1 else 0 := by
    intro U W; apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [h X Y, h Y X, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  simp [G.adj_comm]

/-- In a balanced `k`-regular tripartite graph, all three cross-edge totals equal `k² / 2`:
    `2 * e(A, B) = k²`, `2 * e(B, C) = k²`, `2 * e(C, A) = k²`. -/
private lemma BalTri.crossEdges_eq_half_sq (T : BalTri G k) :
    2 * T.crossEdges T.A T.B = k ^ 2 ∧
    2 * T.crossEdges T.B T.C = k ^ 2 ∧
    2 * T.crossEdges T.C T.A = k ^ 2 := by
  have h1 : T.crossEdges T.A T.B + T.crossEdges T.A T.C = k ^ 2 := by
    have hsum : ∑ a ∈ T.A, (T.fwdDeg a + T.bwdDeg a) = ∑ _a ∈ T.A, k :=
      Finset.sum_congr rfl fun a _ => T.fwdDeg_add_bwdDeg a
    rw [Finset.sum_add_distrib, Finset.sum_const, T.hcardA, smul_eq_mul, ← sq] at hsum
    have hf : ∑ a ∈ T.A, T.fwdDeg a = T.crossEdges T.A T.B :=
      Finset.sum_congr rfl fun a ha => T.fwdDeg_A ha
    have hb : ∑ a ∈ T.A, T.bwdDeg a = T.crossEdges T.A T.C :=
      Finset.sum_congr rfl fun a ha => T.bwdDeg_A ha
    omega
  have h2 : T.crossEdges T.B T.C + T.crossEdges T.B T.A = k ^ 2 := by
    have hsum : ∑ b ∈ T.B, (T.fwdDeg b + T.bwdDeg b) = ∑ _b ∈ T.B, k :=
      Finset.sum_congr rfl fun b _ => T.fwdDeg_add_bwdDeg b
    rw [Finset.sum_add_distrib, Finset.sum_const, T.hcardB, smul_eq_mul, ← sq] at hsum
    have hf : ∑ b ∈ T.B, T.fwdDeg b = T.crossEdges T.B T.C :=
      Finset.sum_congr rfl fun b hb => T.fwdDeg_B hb
    have hb : ∑ b ∈ T.B, T.bwdDeg b = T.crossEdges T.B T.A :=
      Finset.sum_congr rfl fun b hb => T.bwdDeg_B hb
    omega
  have h3 : T.crossEdges T.C T.A + T.crossEdges T.C T.B = k ^ 2 := by
    have hsum : ∑ z ∈ T.C, (T.fwdDeg z + T.bwdDeg z) = ∑ _z ∈ T.C, k :=
      Finset.sum_congr rfl fun z _ => T.fwdDeg_add_bwdDeg z
    rw [Finset.sum_add_distrib, Finset.sum_const, T.hcardC, smul_eq_mul, ← sq] at hsum
    have hf : ∑ z ∈ T.C, T.fwdDeg z = T.crossEdges T.C T.A :=
      Finset.sum_congr rfl fun z hz => T.fwdDeg_C hz
    have hb : ∑ z ∈ T.C, T.bwdDeg z = T.crossEdges T.C T.B :=
      Finset.sum_congr rfl fun z hz => T.bwdDeg_C hz
    omega
  rw [T.crossEdges_symm T.A T.C] at h1
  rw [T.crossEdges_symm T.B T.A] at h2
  rw [T.crossEdges_symm T.C T.B] at h3
  omega

/-- Induced edge count on a disjoint union of two independent sets `X` and `Y` equals `crossEdges X Y`. -/
private lemma BalTri.induce_edgeSet_ncard_of_bipartite (T : BalTri G k) {X Y : Finset V}
    (hdisj : Disjoint X Y)
    (hX : G.IsIndepSet (X : Set V)) (hY : G.IsIndepSet (Y : Set V)) :
    (G.induce ((X ∪ Y : Finset V) : Set V)).edgeSet.ncard = T.crossEdges X Y := by
  classical
  have h2 : 2 * (G.induce ((X ∪ Y : Finset V) : Set V)).edgeSet.ncard =
      ∑ u ∈ X ∪ Y, ((X ∪ Y).filter (G.Adj u)).card := by
    have h1 : (G.induce ((X ∪ Y : Finset V) : Set V)).edgeSet.ncard =
        (G.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_coe_sort (X ∪ Y) (fun u => ((X ∪ Y).filter (G.Adj u)).card)]
    apply Finset.sum_congr rfl; intro u _
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ X ∪ Y))]
    congr 1; ext v
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
    exact ⟨fun ⟨w, hw, hadj, heq⟩ => ⟨heq ▸ hw, heq ▸ hadj⟩, fun ⟨hv, hadj⟩ => ⟨v, hv, hadj, rfl⟩⟩
  rw [Finset.sum_union hdisj] at h2
  have hXeq : ∑ u ∈ X, ((X ∪ Y).filter (G.Adj u)).card = T.crossEdges X Y := by
    apply Finset.sum_congr rfl; intro u hu
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨huv, hadj⟩ => ⟨huv.resolve_left (fun hvX => hX hu hvX (G.ne_of_adj hadj) hadj), hadj⟩,
           fun ⟨hvY, hadj⟩ => ⟨Or.inr hvY, hadj⟩⟩
  have hYeq : ∑ u ∈ Y, ((X ∪ Y).filter (G.Adj u)).card = T.crossEdges Y X := by
    apply Finset.sum_congr rfl; intro u hu
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨huv, hadj⟩ => ⟨huv.resolve_right (fun hvY => hY hu hvY (G.ne_of_adj hadj) hadj), hadj⟩,
           fun ⟨hvX, hadj⟩ => ⟨Or.inl hvX, hadj⟩⟩
  rw [hXeq, hYeq, T.crossEdges_symm Y X] at h2
  omega

omit [Fintype V] in
/-- **Exact Convexity Envelope for `F(l)` (First Astra `#7577197516`):**
    If every half `S` (`2 * S.card = 3 * k`) has `50 * e(S) > (3 * k)^2`,
    and `X` is a class of size `k` with `f : V → ℕ` satisfying `2 * ∑_{u ∈ X} f u = k^2`
    and `∀ S ⊆ X, 2 * S.card = k → (9 / 50) * k^2 < ∑_{u ∈ S} f u`,
    then for ANY subset `L ⊆ X` (even without sorting — wait: any subset `L ⊆ X`
    whose elements have `f u ≤ f v` for all `v ∈ X \ L`!):
    - If `2 * L.card ≤ k`: `(16 / 25) * L.card * k - (7 / 50) * k^2 < ∑ u ∈ L, f u`
    - If `k ≤ 2 * L.card`: `(9 / 25) * L.card * k < ∑ u ∈ L, f u`. -/
private lemma lower_envelope_of_half_gt
    (X L : Finset V) (f : V → ℕ) (k : ℕ) (hk_pos : 0 < k) (hk_even : Even k)
    (hcardX : X.card = k) (hL_sub : L ⊆ X)
    (htot : 2 * ∑ u ∈ X, f u = k ^ 2)
    (hhalf : ∀ S ⊆ X, 2 * S.card = k → (9 / 50 : ℚ) * (k : ℚ) ^ 2 < ∑ u ∈ S, (f u : ℚ)) :
    (2 * L.card ≤ k →
      (16 / 25 : ℚ) * (L.card : ℚ) * (k : ℚ) - (7 / 50 : ℚ) * (k : ℚ) ^ 2 <
        ∑ u ∈ L, (f u : ℚ)) ∧
    (k ≤ 2 * L.card →
      (9 / 25 : ℚ) * (L.card : ℚ) * (k : ℚ) < ∑ u ∈ L, (f u : ℚ)) := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk_pos
  obtain ⟨h, hk_eq⟩ := hk_even
  have hk2 : k = 2 * h := by omega
  -- Helper: averaging over all h-subsets of a set Y gives (h / |Y|) * ∑_{Y} f:
  -- Even simpler: pick the h-subset of Y minimizing/maximizing ∑ f (by sorting / greedy)!
  -- Even simpler than sorting: by induction on |Y| - r, there exists S ⊆ Y with |S| = r
  -- and |Y| * ∑_{S} f ≤ r * ∑_{Y} f (and symmetrically ≥)!
  have hex_le : ∀ (Y : Finset V) (r : ℕ), r ≤ Y.card →
      ∃ S ⊆ Y, S.card = r ∧ Y.card * ∑ u ∈ S, f u ≤ r * ∑ u ∈ Y, f u := by
    intro Y r hr
    -- Induction on Y.card - r:
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing Y with
    | zero =>
      refine ⟨Y, Subset.rfl, by omega, by rw [hd, add_zero]⟩
    | succ d ih =>
      have hYpos : 0 < Y.card := by omega
      obtain ⟨v_max, hv_mem, hv_max⟩ := Finset.exists_max_image Y f (Finset.card_pos.mp hYpos)
      have hY'card : (Y.erase v_max).card = r + d := by
        rw [Finset.card_erase_of_mem hv_mem]; omega
      obtain ⟨S, hSsub, hScard, hSineq⟩ := ih (Y.erase v_max) (by omega) hY'card
      refine ⟨S, Subset.trans hSsub (Finset.erase_subset _ _), hScard, ?_⟩
      have hsum_Y : ∑ u ∈ Y, f u = ∑ u ∈ Y.erase v_max, f u + f v_max := by
        rw [add_comm, Finset.add_sum_erase _ _ hv_mem]
      have hmax_ge : ∑ u ∈ Y, f u ≤ Y.card * f v_max := by
        calc ∑ u ∈ Y, f u ≤ ∑ _u ∈ Y, f v_max := Finset.sum_le_sum fun u hu => hv_max u hu
          _ = Y.card * f v_max := by rw [Finset.sum_const, smul_eq_mul]
      by_cases hY1 : (Y.erase v_max).card = 0
      · have hr0 : r = 0 := by omega
        subst hr0; simp [Finset.card_eq_zero.mp hScard]
      · have h1 : Y.card * ((Y.erase v_max).card * ∑ u ∈ S, f u) ≤
            Y.card * (r * ∑ u ∈ Y.erase v_max, f u) := Nat.mul_le_mul_left _ hSineq
        have h2 : Y.card * ∑ u ∈ Y.erase v_max, f u ≤ (Y.erase v_max).card * ∑ u ∈ Y, f u := by
          have hcard_eq : Y.card = (Y.erase v_max).card + 1 := by
            rw [Finset.card_erase_of_mem hv_mem]; omega
          have hle_er : ∑ u ∈ Y.erase v_max, f u ≤ (Y.erase v_max).card * f v_max := by
            rw [hsum_Y, hcard_eq] at hmax_ge
            nlinarith
          rw [hsum_Y, hcard_eq]
          nlinarith
        have h3 : (Y.erase v_max).card * (Y.card * ∑ u ∈ S, f u) ≤
            (Y.erase v_max).card * (r * ∑ u ∈ Y, f u) := by
          calc (Y.erase v_max).card * (Y.card * ∑ u ∈ S, f u)
              = Y.card * ((Y.erase v_max).card * ∑ u ∈ S, f u) := by ring
            _ ≤ Y.card * (r * ∑ u ∈ Y.erase v_max, f u) := h1
            _ = r * (Y.card * ∑ u ∈ Y.erase v_max, f u) := by ring
            _ ≤ r * ((Y.erase v_max).card * ∑ u ∈ Y, f u) := Nat.mul_le_mul_left _ h2
            _ = (Y.erase v_max).card * (r * ∑ u ∈ Y, f u) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hY1)
  constructor
  · -- Case 2 * |L| ≤ k (i.e. |L| ≤ h): pick cheapest (h - |L|)-subset M of X \ L!
    intro hle
    have hXL_card : (X \ L).card = k - L.card := by
      rw [Finset.card_sdiff_of_subset hL_sub, hcardX]
    obtain ⟨M, hMsub, hMcard, hMineq⟩ := hex_le (X \ L) (h - L.card) (by omega)
    have hdisj : Disjoint L M := Finset.disjoint_sdiff.mono_right hMsub
    have hLM_sub : L ∪ M ⊆ X := Finset.union_subset hL_sub (Subset.trans hMsub Finset.sdiff_subset)
    have hLM_card : 2 * (L ∪ M).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hMcard]; omega
    have hgt := hhalf (L ∪ M) hLM_sub hLM_card
    rw [Finset.sum_union hdisj] at hgt
    have hsum_XL : ∑ u ∈ X \ L, f u + ∑ u ∈ L, f u = ∑ u ∈ X, f u :=
      Finset.sum_sdiff hL_sub
    have hsum_X_q : (∑ u ∈ X, (f u : ℚ)) = (k : ℚ) ^ 2 / 2 := by
      have : (2 : ℚ) * (∑ u ∈ X, (f u : ℚ)) = (k : ℚ) ^ 2 := by exact_mod_cast htot
      linarith
    have hsum_XL_q : (∑ u ∈ X \ L, (f u : ℚ)) = (k : ℚ) ^ 2 / 2 - ∑ u ∈ L, (f u : ℚ) := by
      have : (∑ u ∈ X \ L, (f u : ℚ)) + ∑ u ∈ L, (f u : ℚ) = ∑ u ∈ X, (f u : ℚ) := by
        exact_mod_cast hsum_XL
      linarith
    have hM_q : ((k - L.card : ℕ) : ℚ) * (∑ u ∈ M, (f u : ℚ)) ≤
        ((h - L.card : ℕ) : ℚ) * (∑ u ∈ X \ L, (f u : ℚ)) := by
      rw [← hXL_card]; exact_mod_cast hMineq
    have h1 : ((k - L.card : ℕ) : ℚ) = (k : ℚ) - (L.card : ℚ) := Nat.cast_sub (by omega)
    have h2 : ((h - L.card : ℕ) : ℚ) = (k : ℚ) / 2 - (L.card : ℚ) := by
      have : (h : ℚ) = (k : ℚ) / 2 := by
        have : (k : ℚ) = 2 * (h : ℚ) := by exact_mod_cast hk2
        linarith
      rw [Nat.cast_sub (by omega), this]
    rw [h1, h2, hsum_XL_q] at hM_q
    -- From hgt: 9/50*k^2 < S_L + S_M, and (k - l)*S_M ≤ (k/2 - l)*(k^2/2 - S_L):
    -- Multiply hgt by (k - l) > 0:
    -- (k - l)*(9/50*k^2) < (k - l)*S_L + (k/2 - l)*(k^2/2 - S_L) = (k/2)*S_L + (k/2 - l)*(k^2/2)
    -- => (k/2)*S_L > (k - l)*(9/50*k^2) - (k/2 - l)*(k^2/2) = (8/25*l - 7/100*k)*k^2
    -- => S_L > (16/25*l - 7/50*k)*k!!
    have hkl_pos : (0 : ℚ) < (k : ℚ) - (L.card : ℚ) := by
      have : (L.card : ℚ) ≤ (k : ℚ) / 2 := by
        have : 2 * (L.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
        linarith
      linarith
    nlinarith
  · -- Case k ≤ 2 * |L| (i.e. h ≤ |L|): pick cheapest h-subset S of L!
    intro hge
    obtain ⟨S, hSsub, hScard, hSineq⟩ := hex_le L h (by omega)
    have hgt := hhalf S (Subset.trans hSsub hL_sub) (by omega)
    have hS_q : (L.card : ℚ) * (∑ u ∈ S, (f u : ℚ)) ≤ (h : ℚ) * (∑ u ∈ L, (f u : ℚ)) := by
      exact_mod_cast hSineq
    have hh_q : (h : ℚ) = (k : ℚ) / 2 := by
      have : (k : ℚ) = 2 * (h : ℚ) := by exact_mod_cast hk2
      linarith
    rw [hh_q] at hS_q
    have hL_pos : (0 : ℚ) < (L.card : ℚ) := by
      have : (k : ℚ) ≤ 2 * (L.card : ℚ) := by exact_mod_cast hge
      linarith
    nlinarith

/-- Cyclic rotation `(A, B, C) ↦ (B, C, A)` of a balanced tripartite graph. -/
private def BalTri.rot (T : BalTri G k) : BalTri G k where
  hTF := T.hTF
  A := T.B
  B := T.C
  C := T.A
  hAB := T.hBC
  hBC := T.hCA
  hCA := T.hAB
  hABC := by rw [← T.hABC]; ext w; simp only [Finset.mem_union]; tauto
  hA_ind := T.hB_ind
  hB_ind := T.hC_ind
  hC_ind := T.hA_ind
  hk_pos := T.hk_pos
  hk_even := T.hk_even
  hcardA := T.hcardB
  hcardB := T.hcardC
  hcardC := T.hcardA
  hreg := T.hreg

/-- Orientation reversal `(A, B, C) ↦ (A, C, B)` of a balanced tripartite graph. -/
private def BalTri.rev (T : BalTri G k) : BalTri G k where
  hTF := T.hTF
  A := T.A
  B := T.C
  C := T.B
  hAB := T.hCA.symm
  hBC := T.hBC.symm
  hCA := T.hAB.symm
  hABC := by rw [← T.hABC]; ext w; simp only [Finset.mem_union]; tauto
  hA_ind := T.hA_ind
  hB_ind := T.hC_ind
  hC_ind := T.hB_ind
  hk_pos := T.hk_pos
  hk_even := T.hk_even
  hcardA := T.hcardA
  hcardB := T.hcardC
  hcardC := T.hcardB
  hreg := T.hreg

/-- **Magic Half Contradiction (Jumping SCC Case 1):**
    For any `D : SCCDecomp T K`, if `k ≤ 2 * (mA + mB)` and `25 * (mA + mB) ≤ 18 * k`,
    then one of the two Magic Halves `I_A ∪ A'` or `I_B ∪ B'` has `50 * e(S) ≤ (3 * k)^2`. -/
private lemma BalTri.magic_half_AB_contra (T : BalTri G k) {K : Finset V} (D : SCCDecomp T K)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (hsum_lo : k ≤ 2 * (D.A₀.card + D.B₀.card))
    (hsum_hi : 25 * (D.A₀.card + D.B₀.card) ≤ 18 * k) : False := by
  obtain ⟨h, hk_eq⟩ := T.hk_even
  have hk2 : k = 2 * h := by omega
  have hcard_KA : (K ∩ T.A).card = 2 * D.A₀.card := by
    rw [← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; ring
  have hcard_KB : (K ∩ T.B).card = 2 * D.B₀.card := by
    rw [← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; ring
  have hcard_A : D.BelowA.card + 2 * D.A₀.card + D.AboveA.card = k := by
    have := T.hcardA
    rw [← D.hA_part, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hA_disj2, D.hA_disj3⟩),
      Finset.card_union_of_disjoint D.hA_disj1, hcard_KA] at this
    exact this
  have hcard_B : D.BelowB.card + 2 * D.B₀.card + D.AboveB.card = k := by
    have := T.hcardB
    rw [← D.hB_part, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hB_disj2, D.hB_disj3⟩),
      Finset.card_union_of_disjoint D.hB_disj1, hcard_KB] at this
    exact this
  have hAB_diff : (D.BelowA.card : ℤ) - (D.BelowB.card : ℤ) = (D.B₀.card : ℤ) - (D.A₀.card : ℤ) := by
    have h1 := D.hA_sum; have h2 := D.hB_sum; omega
  -- Magic Half 1: I1 = BelowA ∪ (K ∩ B) ∪ AboveB (indep!) + A' ⊆ K ∩ A of size h + mA - mB:
  have hneed1_le : h + D.A₀.card - D.B₀.card ≤ (K ∩ T.A).card := by omega
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hneed1_le
  have hI1_disj1 : Disjoint D.BelowA (K ∩ T.B) :=
    T.hAB.mono (by rw [← D.hA_part]; exact Subset.trans Finset.subset_union_left Finset.subset_union_left)
      Finset.inter_subset_right
  have hI1_disj2 : Disjoint (D.BelowA ∪ (K ∩ T.B)) D.AboveB := by
    refine Finset.disjoint_union_left.mpr ⟨?_, D.hB_disj3⟩
    exact T.hAB.mono (by rw [← D.hA_part]; exact Subset.trans Finset.subset_union_left Finset.subset_union_left)
      (by rw [← D.hB_part]; exact Finset.subset_union_right)
  let I1 : Finset V := D.BelowA ∪ (K ∩ T.B) ∪ D.AboveB
  have hI1_ind : G.IsIndepSet (I1 : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, I1, Finset.mem_union] at hu hv
    have hKB_sub : K ∩ T.B ⊆ T.B := Finset.inter_subset_right
    have hAbB_sub : D.AboveB ⊆ T.B := by rw [← D.hB_part]; exact Finset.subset_union_right
    have hBelA_sub : D.BelowA ⊆ T.A := by
      rw [← D.hA_part]; exact Subset.trans Finset.subset_union_left Finset.subset_union_left
    rcases hu with (hu1 | hu2) | hu3 <;> rcases hv with (hv1 | hv2) | hv3
    · exact T.not_adj_A (hBelA_sub hu1) (hBelA_sub hv1) hadj
    · exact D.hBelowA_KB u hu1 v hv2 hadj
    · exact D.hBelowA_AboveB u hu1 v hv3 hadj
    · exact D.hBelowA_KB v hv1 u hu2 hadj.symm
    · exact T.not_adj_B (hKB_sub hu2) (hKB_sub hv2) hadj
    · exact T.not_adj_B (hKB_sub hu2) (hAbB_sub hv3) hadj
    · exact D.hBelowA_AboveB v hv1 u hu3 hadj.symm
    · exact T.not_adj_B (hAbB_sub hu3) (hKB_sub hv2) hadj
    · exact T.not_adj_B (hAbB_sub hu3) (hAbB_sub hv3) hadj
  have hA'_ind : G.IsIndepSet (A' : Set V) :=
    T.hA_ind.mono (Subset.trans hA'_sub Finset.inter_subset_right)
  have hI1_A'_disj : Disjoint A' I1 := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · exact D.hA_disj1.symm.mono_left hA'_sub
    · exact T.hAB.mono (Subset.trans hA'_sub Finset.inter_subset_right) Finset.inter_subset_right
    · exact T.hAB.mono (Subset.trans hA'_sub Finset.inter_subset_right)
        (by rw [← D.hB_part]; exact Finset.subset_union_right)
  have hI1_card : I1.card = D.BelowA.card + 2 * D.B₀.card + D.AboveB.card := by
    dsimp [I1]
    rw [Finset.card_union_of_disjoint hI1_disj2, Finset.card_union_of_disjoint hI1_disj1, hcard_KB]
  have hS1_card : 2 * (A' ∪ I1).card = 3 * k := by
    rw [Finset.card_union_of_disjoint hI1_A'_disj, hA'_card, hI1_card]; omega
  have hS1_edges : T.crossEdges A' I1 = A'.card * D.B₀.card := by
    simp only [BalTri.crossEdges]
    calc ∑ a ∈ A', (I1.filter (G.Adj a)).card
        = ∑ _a ∈ A', D.B₀.card := by
          apply Finset.sum_congr rfl; intro a ha
          have haKA := hA'_sub ha
          rw [← D.hA_K] at haKA
          rcases Finset.mem_union.mp haKA with ha0 | ha1
          · have heq : I1.filter (G.Adj a) = D.B₁ := by
              ext w; simp only [Finset.mem_filter, I1, Finset.mem_union]
              constructor
              · rintro ⟨(hw1 | hw2) | hw3, hadj⟩
                · exact False.elim (T.not_adj_A (Finset.inter_subset_right (hA'_sub ha))
                    (by rw [← D.hA_part]; exact Finset.subset_union_left (Finset.subset_union_left hw1)) hadj)
                · rw [← D.hB_K] at hw2
                  rcases Finset.mem_union.mp hw2 with hw0 | hw1'
                  · exact False.elim (D.hAB_00 a ha0 w hw0 hadj)
                  · exact hw1'
                · exact False.elim (D.hAboveB_KA w hw3 a (hA'_sub ha) hadj)
              · intro hw1
                exact ⟨Or.inl (Or.inr (D.hB_K ▸ Finset.mem_union_right _ hw1)), D.hAB_01 a ha0 w hw1⟩
            rw [heq, ← D.hB_eq]
          · have heq : I1.filter (G.Adj a) = D.B₀ := by
              ext w; simp only [Finset.mem_filter, I1, Finset.mem_union]
              constructor
              · rintro ⟨(hw1 | hw2) | hw3, hadj⟩
                · exact False.elim (T.not_adj_A (Finset.inter_subset_right (hA'_sub ha))
                    (by rw [← D.hA_part]; exact Finset.subset_union_left (Finset.subset_union_left hw1)) hadj)
                · rw [← D.hB_K] at hw2
                  rcases Finset.mem_union.mp hw2 with hw0 | hw1'
                  · exact hw0
                  · exact False.elim (D.hAB_11 a ha1 w hw1' hadj)
                · exact False.elim (D.hAboveB_KA w hw3 a (hA'_sub ha) hadj)
              · intro hw0
                exact ⟨Or.inl (Or.inr (D.hB_K ▸ Finset.mem_union_left _ hw0)), D.hAB_10 a ha1 w hw0⟩
            rw [heq]
      _ = A'.card * D.B₀.card := by rw [Finset.sum_const, smul_eq_mul]
  have hgt1 := hno (A' ∪ I1) hS1_card
  rw [T.induce_edgeSet_ncard_of_bipartite hI1_A'_disj hA'_ind hI1_ind, hS1_edges, hA'_card] at hgt1
  -- Magic Half 2 (reverse direction): I2 = AboveB ∪ (K ∩ A) ∪ BelowA (wait: I2 = BelowA ∪ (K ∩ A) ∪ AboveB? No, BelowB has NO edge to AboveA?
  -- Wait: I2 = AboveB ∪ (K ∩ A) ∪ BelowA: AboveB misses K ∩ A AND misses BelowA! YES!
  -- Check: AboveB misses K ∩ A (hAboveB_KA) AND BelowA misses AboveB (hBelowA_AboveB)!
  -- So I2 = BelowA ∪ (K ∩ A) ∪ AboveB is INDEPENDENT, and adding B' ⊆ K ∩ B of size h + mB - mA costs |B'| * mA!!
  have hneed2_le : h + D.B₀.card - D.A₀.card ≤ (K ∩ T.B).card := by omega
  obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hneed2_le
  let I2 : Finset V := D.BelowA ∪ (K ∩ T.A) ∪ D.AboveB
  have hI2_disj2 : Disjoint (D.BelowA ∪ (K ∩ T.A)) D.AboveB :=
    T.hAB.mono (fun u hu => by rw [← D.hA_part]; exact Finset.mem_union_left _ hu)
      (fun u hu => by rw [← D.hB_part]; exact Finset.mem_union_right _ hu)
  have hI2_ind : G.IsIndepSet (I2 : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, I2, Finset.mem_union] at hu hv
    have hKA_sub : K ∩ T.A ⊆ T.A := Finset.inter_subset_right
    have hAbB_sub : D.AboveB ⊆ T.B := by rw [← D.hB_part]; exact Finset.subset_union_right
    have hBelA_sub : D.BelowA ⊆ T.A := by
      rw [← D.hA_part]; exact Subset.trans Finset.subset_union_left Finset.subset_union_left
    rcases hu with (hu1 | hu2) | hu3 <;> rcases hv with (hv1 | hv2) | hv3
    · exact T.not_adj_A (hBelA_sub hu1) (hBelA_sub hv1) hadj
    · exact T.not_adj_A (hBelA_sub hu1) (hKA_sub hv2) hadj
    · exact D.hBelowA_AboveB u hu1 v hv3 hadj
    · exact T.not_adj_A (hKA_sub hu2) (hBelA_sub hv1) hadj
    · exact T.not_adj_A (hKA_sub hu2) (hKA_sub hv2) hadj
    · exact D.hAboveB_KA v hv3 u hu2 hadj
    · exact D.hBelowA_AboveB v hv1 u hu3 hadj.symm
    · exact D.hAboveB_KA u hu3 v hv2 hadj.symm
    · exact T.not_adj_B (hAbB_sub hu3) (hAbB_sub hv3) hadj
  have hB'_ind : G.IsIndepSet (B' : Set V) :=
    T.hB_ind.mono (Subset.trans hB'_sub Finset.inter_subset_right)
  have hI2_B'_disj : Disjoint B' I2 := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · exact T.hAB.symm.mono (Subset.trans hB'_sub Finset.inter_subset_right)
        (by rw [← D.hA_part]; exact Subset.trans Finset.subset_union_left Finset.subset_union_left)
    · exact T.hAB.symm.mono (Subset.trans hB'_sub Finset.inter_subset_right) Finset.inter_subset_right
    · exact D.hB_disj3.mono_left hB'_sub
  have hI2_card : I2.card = D.BelowA.card + 2 * D.A₀.card + D.AboveB.card := by
    dsimp [I2]
    rw [Finset.card_union_of_disjoint hI2_disj2, Finset.card_union_of_disjoint D.hA_disj1, hcard_KA]
  have hS2_card : 2 * (B' ∪ I2).card = 3 * k := by
    rw [Finset.card_union_of_disjoint hI2_B'_disj, hB'_card, hI2_card]; omega
  have hS2_edges : T.crossEdges B' I2 = B'.card * D.A₀.card := by
    simp only [BalTri.crossEdges]
    calc ∑ b ∈ B', (I2.filter (G.Adj b)).card
        = ∑ _b ∈ B', D.A₀.card := by
          apply Finset.sum_congr rfl; intro b hb
          have hbKB := hB'_sub hb
          rw [← D.hB_K] at hbKB
          rcases Finset.mem_union.mp hbKB with hb0 | hb1
          · have heq : I2.filter (G.Adj b) = D.A₁ := by
              ext w; simp only [Finset.mem_filter, I2, Finset.mem_union]
              constructor
              · rintro ⟨(hw1 | hw2) | hw3, hadj⟩
                · exact False.elim (D.hBelowA_KB w hw1 b (hB'_sub hb) hadj.symm)
                · rw [← D.hA_K] at hw2
                  rcases Finset.mem_union.mp hw2 with hw0 | hw1'
                  · exact False.elim (D.hAB_00 w hw0 b hb0 hadj.symm)
                  · exact hw1'
                · exact False.elim (T.not_adj_B (Finset.inter_subset_right (hB'_sub hb))
                    (by rw [← D.hB_part]; exact Finset.subset_union_right hw3) hadj)
              · intro hw1
                exact ⟨Or.inl (Or.inr (D.hA_K ▸ Finset.mem_union_right D.A₀ hw1)), (D.hAB_10 w hw1 b hb0).symm⟩
            rw [heq, ← D.hA_eq]
          · have heq : I2.filter (G.Adj b) = D.A₀ := by
              ext w; simp only [Finset.mem_filter, I2, Finset.mem_union]
              constructor
              · rintro ⟨(hw1 | hw2) | hw3, hadj⟩
                · exact False.elim (D.hBelowA_KB w hw1 b (hB'_sub hb) hadj.symm)
                · rw [← D.hA_K] at hw2
                  rcases Finset.mem_union.mp hw2 with hw0 | hw1'
                  · exact hw0
                  · exact False.elim (D.hAB_11 w hw1' b hb1 hadj.symm)
                · exact False.elim (T.not_adj_B (Finset.inter_subset_right (hB'_sub hb))
                    (by rw [← D.hB_part]; exact Finset.subset_union_right hw3) hadj)
              · intro hw0
                exact ⟨Or.inl (Or.inr (D.hA_K ▸ Finset.mem_union_left D.A₁ hw0)), (D.hAB_01 w hw0 b hb1).symm⟩
            rw [heq]
      _ = B'.card * D.A₀.card := by rw [Finset.sum_const, smul_eq_mul]
  have hgt2 := hno (B' ∪ I2) hS2_card
  rw [T.induce_edgeSet_ncard_of_bipartite hI2_B'_disj hB'_ind hI2_ind, hS2_edges, hB'_card] at hgt2
  -- Apply jumping_scc_case1 to m1 = A₀.card / k, m2 = B₀.card / k!
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr T.hk_pos
  have h1_q : (9 / 50 : ℚ) < (1 / 2 + (D.A₀.card : ℚ) / k - (D.B₀.card : ℚ) / k) * ((D.B₀.card : ℚ) / k) := by
    have hg : (9 : ℚ) * (k : ℚ) ^ 2 < 50 * ((h + D.A₀.card - D.B₀.card : ℕ) : ℚ) * (D.B₀.card : ℚ) := by
      have : (3 * k) ^ 2 < 50 * ((h + D.A₀.card - D.B₀.card) * D.B₀.card) := hgt1
      have hcast : ((3 * k : ℕ) : ℚ) ^ 2 < 50 * (((h + D.A₀.card - D.B₀.card) * D.B₀.card : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at hcast; linarith
    have hsub : ((h + D.A₀.card - D.B₀.card : ℕ) : ℚ) = (k : ℚ) / 2 + (D.A₀.card : ℚ) - (D.B₀.card : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      have : (h : ℚ) = (k : ℚ) / 2 := by
        have : (k : ℚ) = 2 * (h : ℚ) := by exact_mod_cast hk2
        linarith
      linarith
    rw [hsub] at hg
    have hmul : (9 / 50 : ℚ) * (k : ℚ) ^ 2 <
        (1 / 2 + (D.A₀.card : ℚ) / k - (D.B₀.card : ℚ) / k) * ((D.B₀.card : ℚ) / k) * (k : ℚ) ^ 2 := by
      have hid : (1 / 2 + (D.A₀.card : ℚ) / k - (D.B₀.card : ℚ) / k) * ((D.B₀.card : ℚ) / k) * (k : ℚ) ^ 2 =
          ((k : ℚ) / 2 + (D.A₀.card : ℚ) - (D.B₀.card : ℚ)) * (D.B₀.card : ℚ) := by
        field_simp [hk_q.ne']
      rw [hid]; linarith
    nlinarith
  have h2_q : (9 / 50 : ℚ) < (1 / 2 + (D.B₀.card : ℚ) / k - (D.A₀.card : ℚ) / k) * ((D.A₀.card : ℚ) / k) := by
    have hg : (9 : ℚ) * (k : ℚ) ^ 2 < 50 * ((h + D.B₀.card - D.A₀.card : ℕ) : ℚ) * (D.A₀.card : ℚ) := by
      have : (3 * k) ^ 2 < 50 * ((h + D.B₀.card - D.A₀.card) * D.A₀.card) := hgt2
      have hcast : ((3 * k : ℕ) : ℚ) ^ 2 < 50 * (((h + D.B₀.card - D.A₀.card) * D.A₀.card : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at hcast; linarith
    have hsub : ((h + D.B₀.card - D.A₀.card : ℕ) : ℚ) = (k : ℚ) / 2 + (D.B₀.card : ℚ) - (D.A₀.card : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      have : (h : ℚ) = (k : ℚ) / 2 := by
        have : (k : ℚ) = 2 * (h : ℚ) := by exact_mod_cast hk2
        linarith
      linarith
    rw [hsub] at hg
    have hmul : (9 / 50 : ℚ) * (k : ℚ) ^ 2 <
        (1 / 2 + (D.B₀.card : ℚ) / k - (D.A₀.card : ℚ) / k) * ((D.A₀.card : ℚ) / k) * (k : ℚ) ^ 2 := by
      have hid : (1 / 2 + (D.B₀.card : ℚ) / k - (D.A₀.card : ℚ) / k) * ((D.A₀.card : ℚ) / k) * (k : ℚ) ^ 2 =
          ((k : ℚ) / 2 + (D.B₀.card : ℚ) - (D.A₀.card : ℚ)) * (D.A₀.card : ℚ) := by
        field_simp [hk_q.ne']
      rw [hid]; linarith
    nlinarith
  have hsum_q : (D.A₀.card : ℚ) / k + (D.B₀.card : ℚ) / k ≤ 18 / 25 := by
    have hcast : (25 : ℚ) * ((D.A₀.card : ℚ) + (D.B₀.card : ℚ)) ≤ 18 * (k : ℚ) := by
      exact_mod_cast hsum_hi
    rw [← add_div, div_le_iff₀ hk_q]; linarith
  have hcert := jumping_scc_case1 ((D.A₀.card : ℚ) / k) ((D.B₀.card : ℚ) / k) hsum_q
  have hmin : (9 / 50 : ℚ) < min ((1 / 2 + (D.A₀.card : ℚ) / k - (D.B₀.card : ℚ) / k) * ((D.B₀.card : ℚ) / k))
      ((1 / 2 + (D.B₀.card : ℚ) / k - (D.A₀.card : ℚ) / k) * ((D.A₀.card : ℚ) / k)) :=
    lt_min h1_q h2_q
  linarith

/-- Helper: every `h`-subset `S ⊆ T.A` has `∑_{a ∈ S} fwdDeg a > (9 / 50) * k²`
    (and cyclically for `B`, `C`, and backward degrees!). -/
private lemma BalTri.half_fwdDeg_gt_A (T : BalTri G k)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard) :
    ∀ S ⊆ T.A, 2 * S.card = k → (9 / 50 : ℚ) * (k : ℚ) ^ 2 < ∑ a ∈ S, (T.fwdDeg a : ℚ) := by
  intro S hSA hScard
  have hdisj : Disjoint S T.B := T.hAB.mono_left hSA
  have hcard : 2 * (S ∪ T.B).card = 3 * k := by
    rw [Finset.card_union_of_disjoint hdisj, T.hcardB]; omega
  have hgt := hno (S ∪ T.B) hcard
  rw [T.induce_edgeSet_ncard_of_bipartite hdisj (T.hA_ind.mono hSA) T.hB_ind] at hgt
  have heq : T.crossEdges S T.B = ∑ a ∈ S, T.fwdDeg a :=
    Finset.sum_congr rfl fun a ha => (T.fwdDeg_A (hSA ha)).symm
  rw [heq] at hgt
  have hcast : ((3 * k : ℕ) : ℚ) ^ 2 < 50 * ((∑ a ∈ S, T.fwdDeg a : ℕ) : ℚ) := by exact_mod_cast hgt
  push_cast at hcast
  linarith

private lemma BalTri.half_fwdDeg_gt_B (T : BalTri G k)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard) :
    ∀ S ⊆ T.B, 2 * S.card = k → (9 / 50 : ℚ) * (k : ℚ) ^ 2 < ∑ b ∈ S, (T.fwdDeg b : ℚ) := by
  intro S hSB hScard
  have hdisj : Disjoint S T.C := T.hBC.mono_left hSB
  have hcard : 2 * (S ∪ T.C).card = 3 * k := by
    rw [Finset.card_union_of_disjoint hdisj, T.hcardC]; omega
  have hgt := hno (S ∪ T.C) hcard
  rw [T.induce_edgeSet_ncard_of_bipartite hdisj (T.hB_ind.mono hSB) T.hC_ind] at hgt
  have heq : T.crossEdges S T.C = ∑ b ∈ S, T.fwdDeg b :=
    Finset.sum_congr rfl fun b hb => (T.fwdDeg_B (hSB hb)).symm
  rw [heq] at hgt
  have hcast : ((3 * k : ℕ) : ℚ) ^ 2 < 50 * ((∑ b ∈ S, T.fwdDeg b : ℕ) : ℚ) := by exact_mod_cast hgt
  push_cast at hcast
  linarith

private lemma BalTri.half_fwdDeg_gt_C (T : BalTri G k)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard) :
    ∀ S ⊆ T.C, 2 * S.card = k → (9 / 50 : ℚ) * (k : ℚ) ^ 2 < ∑ z ∈ S, (T.fwdDeg z : ℚ) := by
  intro S hSC hScard
  have hdisj : Disjoint S T.A := T.hCA.mono_left hSC
  have hcard : 2 * (S ∪ T.A).card = 3 * k := by
    rw [Finset.card_union_of_disjoint hdisj, T.hcardA]; omega
  have hgt := hno (S ∪ T.A) hcard
  rw [T.induce_edgeSet_ncard_of_bipartite hdisj (T.hC_ind.mono hSC) T.hA_ind] at hgt
  have heq : T.crossEdges S T.A = ∑ z ∈ S, T.fwdDeg z :=
    Finset.sum_congr rfl fun z hz => (T.fwdDeg_C (hSC hz)).symm
  rw [heq] at hgt
  have hcast : ((3 * k : ℕ) : ℚ) ^ 2 < 50 * ((∑ z ∈ S, T.fwdDeg z : ℕ) : ℚ) := by exact_mod_cast hgt
  push_cast at hcast
  linarith

/-- For a downward-closed set `P`, all forward neighbors of `P ∩ A` lie in `P ∩ B`,
    so `crossEdges (P ∩ A) (P ∩ B) = ∑ a ∈ P ∩ A, fwdDeg a` (and cyclically). -/
private lemma BalTri.dc_crossEdges (T : BalTri G k) {P : Finset V} (hP : T.DownwardClosed P) :
    T.crossEdges (P ∩ T.A) (P ∩ T.B) = ∑ a ∈ P ∩ T.A, T.fwdDeg a ∧
    T.crossEdges (P ∩ T.B) (P ∩ T.C) = ∑ b ∈ P ∩ T.B, T.fwdDeg b ∧
    T.crossEdges (P ∩ T.C) (P ∩ T.A) = ∑ z ∈ P ∩ T.C, T.fwdDeg z := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl; intro a ha
    rw [T.fwdDeg_A (Finset.mem_inter.mp ha).2]
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨_, hbB⟩, hadj⟩ => ⟨hbB, hadj⟩,
           fun ⟨hbB, hadj⟩ => ⟨⟨hP a (Finset.mem_inter.mp ha).1 b (Or.inl ⟨(Finset.mem_inter.mp ha).2, hbB, hadj⟩), hbB⟩, hadj⟩⟩
  · apply Finset.sum_congr rfl; intro b hb
    rw [T.fwdDeg_B (Finset.mem_inter.mp hb).2]
    congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨_, hzC⟩, hadj⟩ => ⟨hzC, hadj⟩,
           fun ⟨hzC, hadj⟩ => ⟨⟨hP b (Finset.mem_inter.mp hb).1 z (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hb).2, hzC, hadj⟩)), hzC⟩, hadj⟩⟩
  · apply Finset.sum_congr rfl; intro z hz
    rw [T.fwdDeg_C (Finset.mem_inter.mp hz).2]
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨_, haA⟩, hadj⟩ => ⟨haA, hadj⟩,
           fun ⟨haA, hadj⟩ => ⟨⟨hP z (Finset.mem_inter.mp hz).1 a (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hz).2, haA, hadj⟩)), haA⟩, hadj⟩⟩

/-- For a downward-closed set `P`, `(P ∩ A) ∪ (B \ P)` is an independent set, so
    `5 * (|P ∩ A| - |P ∩ B|) < k` (and cyclically). -/
private lemma BalTri.dc_indep_diff (T : BalTri G k) {P : Finset V} (hP : T.DownwardClosed P)
    (halpha : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k) :
    5 * (P ∩ T.A).card < k + 5 * (P ∩ T.B).card ∧
    5 * (P ∩ T.B).card < k + 5 * (P ∩ T.C).card ∧
    5 * (P ∩ T.C).card < k + 5 * (P ∩ T.A).card := by
  have hstep : ∀ (X Y : Finset V), Disjoint X Y → G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
      Y.card = k → (∀ x ∈ P ∩ X, ∀ y ∈ Y \ P, ¬ G.Adj x y) →
      5 * (P ∩ X).card < k + 5 * (P ∩ Y).card := by
    intro X Y hXY hX hY hYcard hno
    have hdisj : Disjoint (P ∩ X) (Y \ P) := hXY.mono Finset.inter_subset_right Finset.sdiff_subset
    have hind : G.IsIndepSet ((P ∩ X ∪ (Y \ P) : Finset V) : Set V) := by
      intro u hu v hv _ hadj
      simp only [Finset.mem_coe, Finset.mem_union] at hu hv
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact hX (Finset.inter_subset_right hu1) (Finset.inter_subset_right hv1) (G.ne_of_adj hadj) hadj
      · exact hno u hu1 v hv2 hadj
      · exact hno v hv1 u hu2 hadj.symm
      · exact hY (Finset.sdiff_subset hu2) (Finset.sdiff_subset hv2) (G.ne_of_adj hadj) hadj
    have hcap := halpha (P ∩ X ∪ (Y \ P)) hind
    rw [Finset.card_union_of_disjoint hdisj] at hcap
    have hYsdiff : (Y \ P).card + (P ∩ Y).card = k := by
      have : (Y \ P) ∪ (P ∩ Y) = Y := by
        ext w; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hd : Disjoint (Y \ P) (P ∩ Y) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      rw [← Finset.card_union_of_disjoint hd, this, hYcard]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact hstep T.A T.B T.hAB T.hA_ind T.hB_ind T.hcardB fun x hx y hy hadj =>
      (Finset.mem_sdiff.mp hy).2 (hP x (Finset.mem_inter.mp hx).1 y (Or.inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_sdiff.mp hy).1, hadj⟩))
  · exact hstep T.B T.C T.hBC T.hB_ind T.hC_ind T.hcardC fun x hx y hy hadj =>
      (Finset.mem_sdiff.mp hy).2 (hP x (Finset.mem_inter.mp hx).1 y (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_sdiff.mp hy).1, hadj⟩)))
  · exact hstep T.C T.A T.hCA T.hC_ind T.hA_ind T.hcardA fun x hx y hy hadj =>
      (Finset.mem_sdiff.mp hy).2 (hP x (Finset.mem_inter.mp hx).1 y (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_sdiff.mp hy).1, hadj⟩)))

/-- Transversal cut inequality for any downward-closed set `Q` in a `BalTri`. -/
private lemma BalTri.dc_cut_ineq (T' : BalTri G k) (Q : Finset V) (hQ : T'.DownwardClosed Q)
    (hAp : 0 < (Q ∩ T'.A).card) (hBp : 0 < (Q ∩ T'.B).card) (hCp : 0 < (Q ∩ T'.C).card)
    (fA fB fC : ℚ)
    (hfA : fA * (k : ℚ) ^ 2 ≤ (∑ u ∈ Q ∩ T'.A, (T'.fwdDeg u : ℚ)))
    (hfB : fB * (k : ℚ) ^ 2 ≤ (∑ u ∈ Q ∩ T'.B, (T'.fwdDeg u : ℚ)))
    (hfC : fC * (k : ℚ) ^ 2 ≤ (∑ u ∈ Q ∩ T'.C, (T'.fwdDeg u : ℚ))) :
    fA / (((Q ∩ T'.A).card : ℚ) / k * (((Q ∩ T'.B).card : ℚ) / k)) +
    fB / (((Q ∩ T'.B).card : ℚ) / k * (((Q ∩ T'.C).card : ℚ) / k)) +
    fC / (((Q ∩ T'.C).card : ℚ) / k * (((Q ∩ T'.A).card : ℚ) / k)) ≤ 2 := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr T'.hk_pos
  have htf := T'.transversal_tf_bound (Q ∩ T'.A) (Q ∩ T'.B) (Q ∩ T'.C)
  obtain ⟨he1, he2, he3⟩ := T'.dc_crossEdges hQ
  rw [he1, he2, he3] at htf
  have htf_q : ((Q ∩ T'.C).card : ℚ) * (∑ u ∈ Q ∩ T'.A, (T'.fwdDeg u : ℚ)) +
      ((Q ∩ T'.A).card : ℚ) * (∑ u ∈ Q ∩ T'.B, (T'.fwdDeg u : ℚ)) +
      ((Q ∩ T'.B).card : ℚ) * (∑ u ∈ Q ∩ T'.C, (T'.fwdDeg u : ℚ)) ≤
      2 * ((Q ∩ T'.A).card : ℚ) * ((Q ∩ T'.B).card : ℚ) * ((Q ∩ T'.C).card : ℚ) := by
    exact_mod_cast htf
  have hA_q : (0 : ℚ) < ((Q ∩ T'.A).card : ℚ) := Nat.cast_pos.mpr hAp
  have hB_q : (0 : ℚ) < ((Q ∩ T'.B).card : ℚ) := Nat.cast_pos.mpr hBp
  have hC_q' : (0 : ℚ) < ((Q ∩ T'.C).card : ℚ) := Nat.cast_pos.mpr hCp
  have hnum : ((Q ∩ T'.C).card : ℚ) * (fA * (k : ℚ) ^ 2) +
      ((Q ∩ T'.A).card : ℚ) * (fB * (k : ℚ) ^ 2) +
      ((Q ∩ T'.B).card : ℚ) * (fC * (k : ℚ) ^ 2) ≤
      2 * ((Q ∩ T'.A).card : ℚ) * ((Q ∩ T'.B).card : ℚ) * ((Q ∩ T'.C).card : ℚ) := by
    nlinarith only [htf_q, hfA, hfB, hfC, hA_q, hB_q, hC_q']
  have hrew : fA / (((Q ∩ T'.A).card : ℚ) / k * (((Q ∩ T'.B).card : ℚ) / k)) +
      fB / (((Q ∩ T'.B).card : ℚ) / k * (((Q ∩ T'.C).card : ℚ) / k)) +
      fC / (((Q ∩ T'.C).card : ℚ) / k * (((Q ∩ T'.A).card : ℚ) / k)) =
      (((Q ∩ T'.C).card : ℚ) * (fA * (k : ℚ) ^ 2) +
       ((Q ∩ T'.A).card : ℚ) * (fB * (k : ℚ) ^ 2) +
       ((Q ∩ T'.B).card : ℚ) * (fC * (k : ℚ) ^ 2)) /
      (((Q ∩ T'.A).card : ℚ) * ((Q ∩ T'.B).card : ℚ) * ((Q ∩ T'.C).card : ℚ)) := by
    field_simp [hA_q.ne', hB_q.ne', hC_q'.ne', hk_q.ne']
  rw [hrew, div_le_iff₀ (by positivity)]
  linarith

/-- **Singleton Cut Contradiction (First Astra `#7577197516`):**
    No downward-closed set `P` can have `2 * |P ∩ C| = k` while `|P ∩ A|` and `|P ∩ B|` straddle `k/2`. -/
private lemma BalTri.singleton_cut_C_contra (T : BalTri G k) {P : Finset V} (hP : T.DownwardClosed P)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (halpha : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k)
    (hC_eq : 2 * (P ∩ T.C).card = k)
    (hstrad : (k ≤ 2 * (P ∩ T.A).card ∧ 2 * (P ∩ T.B).card ≤ k) ∨
              (2 * (P ∩ T.A).card ≤ k ∧ k ≤ 2 * (P ∩ T.B).card)) : False := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr T.hk_pos
  have hP_rev : T.rev.DownwardClosed Pᶜ := by
    intro u hu v hedge
    rw [Finset.mem_compl] at hu ⊢
    intro hvP
    -- In T.rev (A, C, B), FwdEdge u v means BwdEdge u v in T, i.e. FwdEdge v u in T!
    rcases hedge with ⟨huA, hvC, hadj⟩ | ⟨huC, hvB, hadj⟩ | ⟨huB, hvA, hadj⟩
    · exact hu (hP v hvP u (Or.inr (Or.inr ⟨hvC, huA, hadj.symm⟩)))
    · exact hu (hP v hvP u (Or.inr (Or.inl ⟨hvB, huC, hadj.symm⟩)))
    · exact hu (hP v hvP u (Or.inl ⟨hvA, huB, hadj.symm⟩))
  -- Normalized fractions a = |P ∩ A|/k, b = |P ∩ B|/k, 1/2 = |P ∩ C|/k:
  set a : ℚ := ((P ∩ T.A).card : ℚ) / (k : ℚ)
  set b : ℚ := ((P ∩ T.B).card : ℚ) / (k : ℚ)
  have hC_q : ((P ∩ T.C).card : ℚ) / (k : ℚ) = 1 / 2 := by
    have : 2 * ((P ∩ T.C).card : ℚ) = (k : ℚ) := by exact_mod_cast hC_eq
    rw [div_eq_iff hk_q.ne']; linarith
  have hdiff := T.dc_indep_diff hP halpha
  have hdiff_rev := T.rev.dc_indep_diff hP_rev halpha
  -- Complement cardinalities:
  have hcomp_A : (Pᶜ ∩ T.A).card + (P ∩ T.A).card = k := by
    have hu : (Pᶜ ∩ T.A) ∪ (P ∩ T.A) = T.A := by ext w; simp; tauto
    have hd : Disjoint (Pᶜ ∩ T.A) (P ∩ T.A) := by
      rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd, hu, T.hcardA]
  have hcomp_B : (Pᶜ ∩ T.B).card + (P ∩ T.B).card = k := by
    have hu : (Pᶜ ∩ T.B) ∪ (P ∩ T.B) = T.B := by ext w; simp; tauto
    have hd : Disjoint (Pᶜ ∩ T.B) (P ∩ T.B) := by
      rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd, hu, T.hcardB]
  have hcomp_C : (Pᶜ ∩ T.C).card + (P ∩ T.C).card = k := by
    have hu : (Pᶜ ∩ T.C) ∪ (P ∩ T.C) = T.C := by ext w; simp; tauto
    have hd : Disjoint (Pᶜ ∩ T.C) (P ∩ T.C) := by
      rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd, hu, T.hcardC]
  -- Envelopes on T and T.rev:
  have htot := T.crossEdges_eq_half_sq
  have htot_A : 2 * ∑ u ∈ T.A, T.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.A, T.fwdDeg u = T.crossEdges T.A T.B := Finset.sum_congr rfl fun u hu => T.fwdDeg_A hu
    rw [h1]; exact htot.1
  have htot_B : 2 * ∑ u ∈ T.B, T.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.B, T.fwdDeg u = T.crossEdges T.B T.C := Finset.sum_congr rfl fun u hu => T.fwdDeg_B hu
    rw [h1]; exact htot.2.1
  have htot_C : 2 * ∑ u ∈ T.C, T.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.C, T.fwdDeg u = T.crossEdges T.C T.A := Finset.sum_congr rfl fun u hu => T.fwdDeg_C hu
    rw [h1]; exact htot.2.2
  have htot_rev := T.rev.crossEdges_eq_half_sq
  have htot_rA : 2 * ∑ u ∈ T.rev.A, T.rev.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.rev.A, T.rev.fwdDeg u = T.rev.crossEdges T.rev.A T.rev.B :=
      Finset.sum_congr rfl fun u hu => T.rev.fwdDeg_A hu
    rw [h1]; exact htot_rev.1
  have htot_rB : 2 * ∑ u ∈ T.rev.B, T.rev.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.rev.B, T.rev.fwdDeg u = T.rev.crossEdges T.rev.B T.rev.C :=
      Finset.sum_congr rfl fun u hu => T.rev.fwdDeg_B hu
    rw [h1]; exact htot_rev.2.1
  have htot_rC : 2 * ∑ u ∈ T.rev.C, T.rev.fwdDeg u = k ^ 2 := by
    have h1 : ∑ u ∈ T.rev.C, T.rev.fwdDeg u = T.rev.crossEdges T.rev.C T.rev.A :=
      Finset.sum_congr rfl fun u hu => T.rev.fwdDeg_C hu
    rw [h1]; exact htot_rev.2.2
  have hno_rev : ∀ S : Finset V, 2 * S.card = 3 * k →
      (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard := hno
  -- Bounds on a and b from hdiff and hdiff_rev:
  have hab_lt : a - b < 1 / 5 := by
    have : (5 : ℚ) * ((P ∩ T.A).card : ℚ) < (k : ℚ) + 5 * ((P ∩ T.B).card : ℚ) := by exact_mod_cast hdiff.1
    dsimp [a, b]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith
  have hb_hi : b < 7 / 10 := by
    have h1 : 5 * (P ∩ T.B).card < k + 5 * (P ∩ T.C).card := hdiff.2.1
    have hnat : 10 * (P ∩ T.B).card < 7 * k := by omega
    have : (10 : ℚ) * ((P ∩ T.B).card : ℚ) < 7 * (k : ℚ) := by exact_mod_cast hnat
    dsimp [b]; rw [div_lt_iff₀ hk_q]; linarith
  have ha_lo : 3 / 10 < a := by
    have h1 : 5 * (P ∩ T.C).card < k + 5 * (P ∩ T.A).card := hdiff.2.2
    have hnat : 3 * k < 10 * (P ∩ T.A).card := by omega
    have : (3 : ℚ) * (k : ℚ) < 10 * ((P ∩ T.A).card : ℚ) := by exact_mod_cast hnat
    dsimp [a]; rw [lt_div_iff₀ hk_q]; linarith
  have h1a_q : ((Pᶜ ∩ T.A).card : ℚ) / k = 1 - a := by
    have : ((Pᶜ ∩ T.A).card : ℚ) + ((P ∩ T.A).card : ℚ) = (k : ℚ) := by exact_mod_cast hcomp_A
    dsimp [a]; field_simp [hk_q.ne']; linarith
  have h1b_q : ((Pᶜ ∩ T.B).card : ℚ) / k = 1 - b := by
    have : ((Pᶜ ∩ T.B).card : ℚ) + ((P ∩ T.B).card : ℚ) = (k : ℚ) := by exact_mod_cast hcomp_B
    dsimp [b]; field_simp [hk_q.ne']; linarith
  have h1c_q : ((Pᶜ ∩ T.C).card : ℚ) / k = 1 / 2 := by
    have : 2 * ((Pᶜ ∩ T.C).card : ℚ) = (k : ℚ) := by
      have : 2 * (Pᶜ ∩ T.C).card = k := by omega
      exact_mod_cast this
    rw [div_eq_iff hk_q.ne']; linarith
  -- Envelopes on P and Pᶜ:
  have hEnvA := lower_envelope_of_half_gt T.A (P ∩ T.A) T.fwdDeg k T.hk_pos T.hk_even T.hcardA
    Finset.inter_subset_right htot_A (T.half_fwdDeg_gt_A hno)
  have hEnvB := lower_envelope_of_half_gt T.B (P ∩ T.B) T.fwdDeg k T.hk_pos T.hk_even T.hcardB
    Finset.inter_subset_right htot_B (T.half_fwdDeg_gt_B hno)
  have hEnvC := lower_envelope_of_half_gt T.C (P ∩ T.C) T.fwdDeg k T.hk_pos T.hk_even T.hcardC
    Finset.inter_subset_right htot_C (T.half_fwdDeg_gt_C hno)
  have hEnv_rA := lower_envelope_of_half_gt T.rev.A (Pᶜ ∩ T.rev.A) T.rev.fwdDeg k T.hk_pos T.hk_even T.rev.hcardA
    Finset.inter_subset_right htot_rA (T.rev.half_fwdDeg_gt_A hno_rev)
  have hEnv_rB := lower_envelope_of_half_gt T.rev.B (Pᶜ ∩ T.rev.B) T.rev.fwdDeg k T.hk_pos T.hk_even T.rev.hcardB
    Finset.inter_subset_right htot_rB (T.rev.half_fwdDeg_gt_B hno_rev)
  have hEnv_rC := lower_envelope_of_half_gt T.rev.C (Pᶜ ∩ T.rev.C) T.rev.fwdDeg k T.hk_pos T.hk_even T.rev.hcardC
    Finset.inter_subset_right htot_rC (T.rev.half_fwdDeg_gt_C hno_rev)
  have ha_mul : a * (k : ℚ) = ((P ∩ T.A).card : ℚ) := div_mul_cancel₀ _ hk_q.ne'
  have hb_mul : b * (k : ℚ) = ((P ∩ T.B).card : ℚ) := div_mul_cancel₀ _ hk_q.ne'
  have h1a_mul : (1 - a) * (k : ℚ) = ((Pᶜ ∩ T.A).card : ℚ) := by
    rw [← h1a_q]; exact div_mul_cancel₀ _ hk_q.ne'
  have h1b_mul : (1 - b) * (k : ℚ) = ((Pᶜ ∩ T.B).card : ℚ) := by
    rw [← h1b_q]; exact div_mul_cancel₀ _ hk_q.ne'
  have hC_mul : (k : ℚ) / 2 = ((P ∩ T.C).card : ℚ) := by
    have : 2 * ((P ∩ T.C).card : ℚ) = (k : ℚ) := by exact_mod_cast hC_eq
    linarith
  have h1c_mul : (k : ℚ) / 2 = ((Pᶜ ∩ T.C).card : ℚ) := by
    have : 2 * ((Pᶜ ∩ T.C).card : ℚ) = (k : ℚ) := by
      have : 2 * (Pᶜ ∩ T.C).card = k := by omega
      exact_mod_cast this
    linarith
  rcases hstrad with ⟨hA_ge, hB_le⟩ | ⟨hA_le, hB_ge⟩
  · -- Order 1: a ≥ 1/2 ≥ b!
    have ha_ge : 1 / 2 ≤ a := by
      have : (k : ℚ) ≤ 2 * ((P ∩ T.A).card : ℚ) := by exact_mod_cast hA_ge
      dsimp [a]; rw [le_div_iff₀ hk_q]; linarith
    have hb_le : b ≤ 1 / 2 := by
      have : 2 * ((P ∩ T.B).card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hB_le
      dsimp [b]; rw [div_le_iff₀ hk_q]; linarith
    have ha_hi : a < 7 / 10 := by linarith only [hab_lt, hb_le]
    have hb_lo : 3 / 10 < b := by linarith only [hab_lt, ha_ge]
    have hPA_pos : 0 < (P ∩ T.A).card := by omega
    have hPB_pos : 0 < (P ∩ T.B).card := by
      by_contra h0; push Not at h0
      have hz : (P ∩ T.B).card = 0 := by omega
      have hb0 : b = 0 := by dsimp [b]; rw [hz, Nat.cast_zero, zero_div]
      linarith only [hb_lo, hb0]
    have hPC_pos : 0 < (P ∩ T.C).card := by omega
    have hPcA_pos : 0 < (Pᶜ ∩ T.A).card := by
      by_contra h0; push Not at h0
      have hz : (Pᶜ ∩ T.A).card = 0 := by omega
      have ha1 : 1 - a = 0 := by rw [← h1a_q, hz, Nat.cast_zero, zero_div]
      linarith only [ha_hi, ha1]
    have hPcB_pos : 0 < (Pᶜ ∩ T.B).card := by omega
    have hPcC_pos : 0 < (Pᶜ ∩ T.C).card := by omega
    have hcut1 := T.dc_cut_ineq P hP hPA_pos hPB_pos hPC_pos
      (9 / 25 * a) (16 / 25 * b - 7 / 50) (9 / 50)
      (by have h := le_of_lt (hEnvA.2 hA_ge)
          have heq : 9 / 25 * a * (k : ℚ) ^ 2 = 9 / 25 * (a * (k : ℚ)) * (k : ℚ) := by ring
          rw [heq, ha_mul]; exact h)
      (by have h := le_of_lt (hEnvB.1 hB_le)
          have heq : (16 / 25 * b - 7 / 50) * (k : ℚ) ^ 2 =
              16 / 25 * (b * (k : ℚ)) * (k : ℚ) - 7 / 50 * (k : ℚ) ^ 2 := by ring
          rw [heq, hb_mul]; exact h)
      (by have h := le_of_lt (hEnvC.2 (le_of_eq hC_eq.symm))
          rw [← hC_mul] at h; linarith only [h])
    rw [hC_q] at hcut1
    have hcut2 := T.rev.dc_cut_ineq Pᶜ hP_rev hPcA_pos hPcC_pos hPcB_pos
      (16 / 25 * (1 - a) - 7 / 50) (9 / 50) (9 / 25 * (1 - b))
      (by have h := le_of_lt (hEnv_rA.1 (by show 2 * (Pᶜ ∩ T.A).card ≤ k; omega))
          have heq : (16 / 25 * (1 - a) - 7 / 50) * (k : ℚ) ^ 2 =
              16 / 25 * ((1 - a) * (k : ℚ)) * (k : ℚ) - 7 / 50 * (k : ℚ) ^ 2 := by ring
          rw [heq, h1a_mul]; exact h)
      (by have h := le_of_lt (hEnv_rB.2 (by show k ≤ 2 * (Pᶜ ∩ T.C).card; omega))
          change 9 / 25 * ((Pᶜ ∩ T.C).card : ℚ) * (k : ℚ) ≤ _ at h
          rw [← h1c_mul] at h; linarith only [h])
      (by have h := le_of_lt (hEnv_rC.2 (by show k ≤ 2 * (Pᶜ ∩ T.B).card; omega))
          have heq : 9 / 25 * (1 - b) * (k : ℚ) ^ 2 = 9 / 25 * ((1 - b) * (k : ℚ)) * (k : ℚ) := by ring
          rw [heq, h1b_mul]; exact h)
    change _ / (((Pᶜ ∩ T.A).card : ℚ) / k * (((Pᶜ ∩ T.C).card : ℚ) / k)) +
           _ / (((Pᶜ ∩ T.C).card : ℚ) / k * (((Pᶜ ∩ T.B).card : ℚ) / k)) +
           _ / (((Pᶜ ∩ T.B).card : ℚ) / k * (((Pᶜ ∩ T.A).card : ℚ) / k)) ≤ 2 at hcut2
    rw [h1a_q, h1b_q, h1c_q] at hcut2
    have hcut2' : (9 / 25 * (1 - b)) / ((1 - b) * (1 - a)) +
        (16 / 25 * (1 - a) - 7 / 50) / ((1 - a) * (1 / 2)) +
        (9 / 50) / ((1 / 2) * (1 - b)) ≤ 2 := by linarith only [hcut2]
    exact downward_cut_order1_contra a b ha_ge hb_le ha_hi hb_lo hab_lt hcut1 hcut2'
  · -- Order 2: a ≤ 1/2 ≤ b!
    have ha_le : a ≤ 1 / 2 := by
      have : 2 * ((P ∩ T.A).card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hA_le
      dsimp [a]; rw [div_le_iff₀ hk_q]; linarith
    have hb_ge : 1 / 2 ≤ b := by
      have : (k : ℚ) ≤ 2 * ((P ∩ T.B).card : ℚ) := by exact_mod_cast hB_ge
      dsimp [b]; rw [le_div_iff₀ hk_q]; linarith
    by_cases hsum : a + b ≤ 1
    · have hPA_pos : 0 < (P ∩ T.A).card := by
        by_contra h0; push Not at h0
        have hz : (P ∩ T.A).card = 0 := by omega
        have ha0 : a = 0 := by dsimp [a]; rw [hz, Nat.cast_zero, zero_div]
        linarith only [ha_lo, ha0]
      have hPB_pos : 0 < (P ∩ T.B).card := by omega
      have hPC_pos : 0 < (P ∩ T.C).card := by omega
      have hcut1 := T.dc_cut_ineq P hP hPA_pos hPB_pos hPC_pos
        (16 / 25 * a - 7 / 50) (9 / 25 * b) (9 / 50)
        (by have h := le_of_lt (hEnvA.1 hA_le)
            have heq : (16 / 25 * a - 7 / 50) * (k : ℚ) ^ 2 =
                16 / 25 * (a * (k : ℚ)) * (k : ℚ) - 7 / 50 * (k : ℚ) ^ 2 := by ring
            rw [heq, ha_mul]; exact h)
        (by have h := le_of_lt (hEnvB.2 hB_ge)
            have heq : 9 / 25 * b * (k : ℚ) ^ 2 = 9 / 25 * (b * (k : ℚ)) * (k : ℚ) := by ring
            rw [heq, hb_mul]; exact h)
        (by have h := le_of_lt (hEnvC.2 (le_of_eq hC_eq.symm))
            rw [← hC_mul] at h; linarith only [h])
      rw [hC_q] at hcut1
      exact downward_cut_order2_contra b a hb_ge ha_le hb_hi ha_lo (by linarith only [hsum]) hcut1
    · push Not at hsum
      have hPcA_pos : 0 < (Pᶜ ∩ T.A).card := by omega
      have hPcB_pos : 0 < (Pᶜ ∩ T.B).card := by
        by_contra h0; push Not at h0
        have hz : (Pᶜ ∩ T.B).card = 0 := by omega
        have hb1 : 1 - b = 0 := by rw [← h1b_q, hz, Nat.cast_zero, zero_div]
        linarith only [hb_hi, hb1]
      have hPcC_pos : 0 < (Pᶜ ∩ T.C).card := by omega
      have hcut2 := T.rev.dc_cut_ineq Pᶜ hP_rev hPcA_pos hPcC_pos hPcB_pos
        (9 / 25 * (1 - a)) (9 / 50) (16 / 25 * (1 - b) - 7 / 50)
        (by have h := le_of_lt (hEnv_rA.2 (by show k ≤ 2 * (Pᶜ ∩ T.A).card; omega))
            have heq : 9 / 25 * (1 - a) * (k : ℚ) ^ 2 = 9 / 25 * ((1 - a) * (k : ℚ)) * (k : ℚ) := by ring
            rw [heq, h1a_mul]; exact h)
        (by have h := le_of_lt (hEnv_rB.2 (by show k ≤ 2 * (Pᶜ ∩ T.C).card; omega))
            change 9 / 25 * ((Pᶜ ∩ T.C).card : ℚ) * (k : ℚ) ≤ _ at h
            rw [← h1c_mul] at h; linarith only [h])
        (by have h := le_of_lt (hEnv_rC.1 (by show 2 * (Pᶜ ∩ T.B).card ≤ k; omega))
            have heq : (16 / 25 * (1 - b) - 7 / 50) * (k : ℚ) ^ 2 =
                16 / 25 * ((1 - b) * (k : ℚ)) * (k : ℚ) - 7 / 50 * (k : ℚ) ^ 2 := by ring
            rw [heq, h1b_mul]; exact h)
      change _ / (((Pᶜ ∩ T.A).card : ℚ) / k * (((Pᶜ ∩ T.C).card : ℚ) / k)) +
             _ / (((Pᶜ ∩ T.C).card : ℚ) / k * (((Pᶜ ∩ T.B).card : ℚ) / k)) +
             _ / (((Pᶜ ∩ T.B).card : ℚ) / k * (((Pᶜ ∩ T.A).card : ℚ) / k)) ≤ 2 at hcut2
      rw [h1a_q, h1b_q, h1c_q] at hcut2
      have hcut2' : (16 / 25 * (1 - b) - 7 / 50) / ((1 - b) * (1 - a)) +
          (9 / 25 * (1 - a)) / ((1 - a) * (1 / 2)) +
          (9 / 50) / ((1 / 2) * (1 - b)) ≤ 2 := by linarith only [hcut2]
      exact downward_cut_order2_contra (1 - a) (1 - b) (by linarith only [ha_le]) (by linarith only [hb_ge])
        (by linarith only [ha_lo]) (by linarith only [hb_hi]) (by linarith only [hsum]) hcut2'

private lemma SCCDecomp.below_dc {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K) :
    T.DownwardClosed (D.BelowA ∪ D.BelowB ∪ D.BelowC) := by
  intro u hu v hedge
  simp only [Finset.mem_union] at hu ⊢
  have hBelA_sub : D.BelowA ⊆ T.A := fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hBelB_sub : D.BelowB ⊆ T.B := fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hBelC_sub : D.BelowC ⊆ T.C := fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  rcases hu with (huA | huB) | huC
  · rcases hedge with ⟨_, hvB, hadj⟩ | ⟨huB, _, _⟩ | ⟨huC, _, _⟩
    · rw [← D.hB_part] at hvB
      rcases Finset.mem_union.mp hvB with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inl (Or.inr hvBel)
        · exact False.elim (D.hBelowA_KB u huA v hvK hadj)
      · exact False.elim (D.hBelowA_AboveB u huA v hvAb hadj)
    · exact False.elim ((Finset.disjoint_left.mp T.hAB (hBelA_sub huA)) huB)
    · exact False.elim ((Finset.disjoint_right.mp T.hCA (hBelA_sub huA)) huC)
  · rcases hedge with ⟨huA, _, _⟩ | ⟨_, hvC, hadj⟩ | ⟨huC, _, _⟩
    · exact False.elim ((Finset.disjoint_right.mp T.hAB (hBelB_sub huB)) huA)
    · rw [← D.hC_part] at hvC
      rcases Finset.mem_union.mp hvC with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inr hvBel
        · exact False.elim (D.hBelowB_KC u huB v hvK hadj)
      · exact False.elim (D.hBelowB_AboveC u huB v hvAb hadj)
    · exact False.elim ((Finset.disjoint_left.mp T.hBC (hBelB_sub huB)) huC)
  · rcases hedge with ⟨huA, _, _⟩ | ⟨huB, _, _⟩ | ⟨_, hvA, hadj⟩
    · exact False.elim ((Finset.disjoint_left.mp T.hCA (hBelC_sub huC)) huA)
    · exact False.elim ((Finset.disjoint_right.mp T.hBC (hBelC_sub huC)) huB)
    · rw [← D.hA_part] at hvA
      rcases Finset.mem_union.mp hvA with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inl (Or.inl hvBel)
        · exact False.elim (D.hBelowC_KA u huC v hvK hadj)
      · exact False.elim (D.hBelowC_AboveA u huC v hvAb hadj)

private lemma SCCDecomp.belowK_dc {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K) :
    T.DownwardClosed (D.BelowA ∪ D.BelowB ∪ D.BelowC ∪ K) := by
  intro u hu v hedge
  rcases Finset.mem_union.mp hu with huBel | huK
  · exact Finset.mem_union.mpr (Or.inl (D.below_dc u huBel v hedge))
  · simp only [Finset.mem_union]
    rcases hedge with ⟨huA, hvB, hadj⟩ | ⟨huB, hvC, hadj⟩ | ⟨huC, hvA, hadj⟩
    · rw [← D.hB_part] at hvB
      rcases Finset.mem_union.mp hvB with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inl (Or.inl (Or.inr hvBel))
        · exact Or.inr (Finset.mem_inter.mp hvK).1
      · exact False.elim (D.hAboveB_KA v hvAb u (Finset.mem_inter.mpr ⟨huK, huA⟩) hadj)
    · rw [← D.hC_part] at hvC
      rcases Finset.mem_union.mp hvC with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inl (Or.inr hvBel)
        · exact Or.inr (Finset.mem_inter.mp hvK).1
      · exact False.elim (D.hAboveC_KB v hvAb u (Finset.mem_inter.mpr ⟨huK, huB⟩) hadj)
    · rw [← D.hA_part] at hvA
      rcases Finset.mem_union.mp hvA with hv1 | hvAb
      · rcases Finset.mem_union.mp hv1 with hvBel | hvK
        · exact Or.inl (Or.inl (Or.inl hvBel))
        · exact Or.inr (Finset.mem_inter.mp hvK).1
      · exact False.elim (D.hAboveA_KC v hvAb u (Finset.mem_inter.mpr ⟨huK, huC⟩) hadj)

set_option maxHeartbeats 400000 in
/-- **Jumping SCC Case 3 Contradiction (`2 * D.c ≤ k`, all `2*(m_i+m_j) < k`, `A` and `B` jump across `k/2`):**
    Calls `jumping_scc_case3_all_jump` (when `C` also jumps) or `jumping_scc_case3_two_jump` (when `C` does not). -/
private lemma BalTri.case3_AB_contra (T : BalTri G k) {K : Finset V} (D : SCCDecomp T K)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (halpha : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k)
    (hc_le : 2 * D.c ≤ k)
    (hAB_lt : 2 * (D.A₀.card + D.B₀.card) < k)
    (hBC_lt : 2 * (D.B₀.card + D.C₀.card) < k)
    (hCA_lt : 2 * (D.C₀.card + D.A₀.card) < k)
    (hjumpA : k ≤ 2 * (D.BelowA.card + 2 * D.A₀.card))
    (hjumpB : k ≤ 2 * (D.BelowB.card + 2 * D.B₀.card)) : False := by
  obtain ⟨h, hk_eq⟩ := T.hk_even
  have hk2 : k = 2 * h := by omega
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr T.hk_pos
  have hBelow_dc := D.below_dc
  have hBelowK_dc := D.belowK_dc
  -- Intersections of Below and Below ∪ K with A, B, C:
  let Bel := D.BelowA ∪ D.BelowB ∪ D.BelowC
  have hBel_A : Bel ∩ T.A = D.BelowA := by
    ext x; simp only [Bel, Finset.mem_inter, Finset.mem_union]
    have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    constructor
    · rintro ⟨(hA | hB) | hC, hxA⟩
      · exact hA
      · exact False.elim ((Finset.disjoint_left.mp T.hAB hxA) (hBelB_sub hB))
      · exact False.elim ((Finset.disjoint_right.mp T.hCA hxA) (hBelC_sub hC))
    · intro hA; exact ⟨Or.inl (Or.inl hA), hBelA_sub hA⟩
  have hBel_B : Bel ∩ T.B = D.BelowB := by
    ext x; simp only [Bel, Finset.mem_inter, Finset.mem_union]
    have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    constructor
    · rintro ⟨(hA | hB) | hC, hxB⟩
      · exact False.elim ((Finset.disjoint_right.mp T.hAB hxB) (hBelA_sub hA))
      · exact hB
      · exact False.elim ((Finset.disjoint_left.mp T.hBC hxB) (hBelC_sub hC))
    · intro hB; exact ⟨Or.inl (Or.inr hB), hBelB_sub hB⟩
  have hBel_C : Bel ∩ T.C = D.BelowC := by
    ext x; simp only [Bel, Finset.mem_inter, Finset.mem_union]
    have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    constructor
    · rintro ⟨(hA | hB) | hC, hxC⟩
      · exact False.elim ((Finset.disjoint_left.mp T.hCA hxC) (hBelA_sub hA))
      · exact False.elim ((Finset.disjoint_right.mp T.hBC hxC) (hBelB_sub hB))
      · exact hC
    · intro hC; exact ⟨Or.inr hC, hBelC_sub hC⟩
  -- Indep-set difference bounds from Bel and Bel ∪ K:
  have hdiff1 := T.dc_indep_diff hBelow_dc halpha
  rw [hBel_A, hBel_B, hBel_C] at hdiff1
  have hdiff2 := T.dc_indep_diff hBelowK_dc halpha
  have hcard_BelKA : ((Bel ∪ K) ∩ T.A).card = D.BelowA.card + 2 * D.A₀.card := by
    have heq : (Bel ∪ K) ∩ T.A = D.BelowA ∪ (K ∩ T.A) := by
      rw [Finset.union_inter_distrib_right, hBel_A]
    rw [heq, Finset.card_union_of_disjoint D.hA_disj1, ← D.hA_K,
      Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; ring
  have hcard_BelKB : ((Bel ∪ K) ∩ T.B).card = D.BelowB.card + 2 * D.B₀.card := by
    have heq : (Bel ∪ K) ∩ T.B = D.BelowB ∪ (K ∩ T.B) := by
      rw [Finset.union_inter_distrib_right, hBel_B]
    rw [heq, Finset.card_union_of_disjoint D.hB_disj1, ← D.hB_K,
      Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; ring
  have hcard_BelKC : ((Bel ∪ K) ∩ T.C).card = D.BelowC.card + 2 * D.C₀.card := by
    have heq : (Bel ∪ K) ∩ T.C = D.BelowC ∪ (K ∩ T.C) := by
      rw [Finset.union_inter_distrib_right, hBel_C]
    rw [heq, Finset.card_union_of_disjoint D.hC_disj1, ← D.hC_K,
      Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; ring
  rw [hcard_BelKA, hcard_BelKB, hcard_BelKC] at hdiff2
  -- Exact constant-f = c lower bound for any jumping class:
  have hjump_lb : ∀ (X BelX KX : Finset V),
      BelX ⊆ X → KX ⊆ X → Disjoint BelX KX →
      BelX.card ≤ h → h ≤ BelX.card + KX.card →
      (∀ u ∈ KX, T.fwdDeg u = D.c) →
      (∀ S ⊆ X, 2 * S.card = k → (9 / 50 : ℚ) * (k : ℚ) ^ 2 < ∑ u ∈ S, (T.fwdDeg u : ℚ)) →
      (9 / 50 : ℚ) * (k : ℚ) ^ 2 - ((k : ℚ) / 2 - (BelX.card : ℚ)) * (D.c : ℚ) <
        ∑ u ∈ BelX, (T.fwdDeg u : ℚ) := by
    intro X BelX KX hBelX hKX hdisj hle hge hKc hhalf
    obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq (show h - BelX.card ≤ KX.card by omega)
    have hBM_disj : Disjoint BelX M := hdisj.mono_right hMsub
    have hgt := hhalf (BelX ∪ M) (Finset.union_subset hBelX (Subset.trans hMsub hKX))
      (by rw [Finset.card_union_of_disjoint hBM_disj, hMcard]; omega)
    rw [Finset.sum_union hBM_disj] at hgt
    have hMsum : ∑ u ∈ M, (T.fwdDeg u : ℚ) = ((h - BelX.card : ℕ) : ℚ) * (D.c : ℚ) := by
      calc ∑ u ∈ M, (T.fwdDeg u : ℚ)
          = ∑ _u ∈ M, (D.c : ℚ) := Finset.sum_congr rfl fun u hu => by exact_mod_cast hKc u (hMsub hu)
        _ = (M.card : ℚ) * (D.c : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((h - BelX.card : ℕ) : ℚ) * (D.c : ℚ) := by rw [hMcard]
    have hsub_q : ((h - BelX.card : ℕ) : ℚ) = (k : ℚ) / 2 - (BelX.card : ℚ) := by
      rw [Nat.cast_sub hle]
      have : (k : ℚ) = 2 * (h : ℚ) := by exact_mod_cast hk2
      linarith
    rw [hMsum, hsub_q] at hgt
    linarith
  have hKA_card : (K ∩ T.A).card = 2 * D.A₀.card := by
    rw [← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; ring
  have hKB_card : (K ∩ T.B).card = 2 * D.B₀.card := by
    rw [← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; ring
  have hKC_card : (K ∩ T.C).card = 2 * D.C₀.card := by
    rw [← D.hC_K, Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; ring
  have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hFA := hjump_lb T.A D.BelowA (K ∩ T.A) hBelA_sub Finset.inter_subset_right D.hA_disj1
    (by have := D.hA_sum; omega) (by omega) (fun u hu => D.hconst u (Finset.mem_inter.mp hu).1)
    (T.half_fwdDeg_gt_A hno)
  have hFB := hjump_lb T.B D.BelowB (K ∩ T.B) hBelB_sub Finset.inter_subset_right D.hB_disj1
    (by have := D.hB_sum; omega) (by omega) (fun u hu => D.hconst u (Finset.mem_inter.mp hu).1)
    (T.half_fwdDeg_gt_B hno)
  -- Normalized variables c_q, a_q, b_q, cl_q:
  set c_q : ℚ := (D.c : ℚ) / (k : ℚ)
  set a_q : ℚ := (D.BelowA.card : ℚ) / (k : ℚ)
  set b_q : ℚ := (D.BelowB.card : ℚ) / (k : ℚ)
  set cl_q : ℚ := (D.BelowC.card : ℚ) / (k : ℚ)
  have ha_lt : a_q < c_q := by
    dsimp [a_q, c_q]; rw [div_lt_div_iff_of_pos_right hk_q]
    have := D.hA_sum; have := D.hA_pos; exact_mod_cast (show D.BelowA.card < D.c by omega)
  have hb_lt : b_q < c_q := by
    dsimp [b_q, c_q]; rw [div_lt_div_iff_of_pos_right hk_q]
    have := D.hB_sum; have := D.hB_pos; exact_mod_cast (show D.BelowB.card < D.c by omega)
  have hcl_lt : cl_q < c_q := by
    dsimp [cl_q, c_q]; rw [div_lt_div_iff_of_pos_right hk_q]
    have := D.hC_sum; have := D.hC_pos; exact_mod_cast (show D.BelowC.card < D.c by omega)
  have hc_le_q : c_q ≤ 1 / 2 := by
    dsimp [c_q]; rw [div_le_iff₀ hk_q]
    have : 2 * (D.c : ℚ) ≤ (k : ℚ) := by exact_mod_cast hc_le
    linarith
  -- Note c_q > 9/25 immediately from hFA ≤ |BelowA| * |BelowB|!
  have hdc_e := T.dc_crossEdges hBelow_dc
  rw [hBel_A, hBel_B, hBel_C] at hdc_e
  have hFA_cap : (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) ≤ (D.BelowA.card : ℚ) * (D.BelowB.card : ℚ) := by
    have hnat : ∑ u ∈ D.BelowA, T.fwdDeg u ≤ D.BelowA.card * D.BelowB.card := by
      rw [← hdc_e.1, BalTri.crossEdges]
      calc ∑ x ∈ D.BelowA, (D.BelowB.filter (G.Adj x)).card
          ≤ ∑ _x ∈ D.BelowA, D.BelowB.card := Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
        _ = D.BelowA.card * D.BelowB.card := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hFA_q : 9 / 50 - (1 / 2 - a_q) * c_q < (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hid : (9 / 50 - (1 / 2 - a_q) * c_q) * (k : ℚ) ^ 2 =
        9 / 50 * (k : ℚ) ^ 2 - ((k : ℚ) / 2 - (D.BelowA.card : ℚ)) * (D.c : ℚ) := by
      dsimp [a_q, c_q]; field_simp [hk_q.ne']
    rw [hid]; exact hFA
  have hFB_q : 9 / 50 - (1 / 2 - b_q) * c_q < (∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hid : (9 / 50 - (1 / 2 - b_q) * c_q) * (k : ℚ) ^ 2 =
        9 / 50 * (k : ℚ) ^ 2 - ((k : ℚ) / 2 - (D.BelowB.card : ℚ)) * (D.c : ℚ) := by
      dsimp [b_q, c_q]; field_simp [hk_q.ne']
    rw [hid]; exact hFB
  have hc_gt_q : 9 / 25 < c_q := by
    have hcap_q : (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2 ≤ a_q * b_q := by
      rw [div_le_iff₀ (by positivity)]
      have hid : a_q * b_q * (k : ℚ) ^ 2 = (D.BelowA.card : ℚ) * (D.BelowB.card : ℚ) := by
        dsimp [a_q, b_q]; field_simp [hk_q.ne']
      rw [hid]; exact hFA_cap
    have ha_nn : 0 ≤ a_q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_q)
    by_contra hle; push Not at hle
    nlinarith
  -- Transversal triangle-free bound on (BelowA, BelowB, BelowC):
  have htf := T.transversal_tf_bound D.BelowA D.BelowB D.BelowC
  rw [hdc_e.1, hdc_e.2.1, hdc_e.2.2] at htf
  have htf_q : cl_q * ((∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) +
      a_q * ((∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) +
      b_q * ((∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) ≤ 2 * a_q * b_q * cl_q := by
    have hcast : (D.BelowC.card : ℚ) * (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) +
        (D.BelowA.card : ℚ) * (∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) +
        (D.BelowB.card : ℚ) * (∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ)) ≤
        2 * (D.BelowA.card : ℚ) * (D.BelowB.card : ℚ) * (D.BelowC.card : ℚ) := by exact_mod_cast htf
    have hdiv : ((D.BelowC.card : ℚ) * (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) +
        (D.BelowA.card : ℚ) * (∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) +
        (D.BelowB.card : ℚ) * (∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ))) / (k : ℚ) ^ 3 ≤
        (2 * (D.BelowA.card : ℚ) * (D.BelowB.card : ℚ) * (D.BelowC.card : ℚ)) / (k : ℚ) ^ 3 :=
      div_le_div_of_nonneg_right hcast (by positivity)
    have hl : cl_q * ((∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) +
        a_q * ((∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) +
        b_q * ((∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2) =
        ((D.BelowC.card : ℚ) * (∑ u ∈ D.BelowA, (T.fwdDeg u : ℚ)) +
         (D.BelowA.card : ℚ) * (∑ u ∈ D.BelowB, (T.fwdDeg u : ℚ)) +
         (D.BelowB.card : ℚ) * (∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ))) / (k : ℚ) ^ 3 := by
      dsimp [a_q, b_q, cl_q]; field_simp [hk_q.ne']
    have hr : 2 * a_q * b_q * cl_q =
        (2 * (D.BelowA.card : ℚ) * (D.BelowB.card : ℚ) * (D.BelowC.card : ℚ)) / (k : ℚ) ^ 3 := by
      dsimp [a_q, b_q, cl_q]; field_simp [hk_q.ne']
    rw [hl, hr]; exact hdiv
  -- Pair sums & differences in ℚ:
  have hAsum_q : (D.BelowA.card : ℚ) + (D.A₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hA_sum
  have hBsum_q : (D.BelowB.card : ℚ) + (D.B₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hB_sum
  have hCsum_q : (D.BelowC.card : ℚ) + (D.C₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hC_sum
  have hAB_q : 2 * c_q - a_q - b_q < 1 / 2 := by
    have hcast : (2 : ℚ) * ((D.A₀.card : ℚ) + (D.B₀.card : ℚ)) < (k : ℚ) := by exact_mod_cast hAB_lt
    have hnum : 2 * (D.c : ℚ) - (D.BelowA.card : ℚ) - (D.BelowB.card : ℚ) = (D.A₀.card : ℚ) + (D.B₀.card : ℚ) := by
      linarith only [hAsum_q, hBsum_q]
    have hrew : 2 * c_q - a_q - b_q = ((D.A₀.card : ℚ) + (D.B₀.card : ℚ)) / (k : ℚ) := by
      dsimp [c_q, a_q, b_q]
      rw [show 2 * ((D.c : ℚ) / (k : ℚ)) - (D.BelowA.card : ℚ) / (k : ℚ) - (D.BelowB.card : ℚ) / (k : ℚ) =
        (2 * (D.c : ℚ) - (D.BelowA.card : ℚ) - (D.BelowB.card : ℚ)) / (k : ℚ) by ring, hnum]
    rw [hrew, div_lt_iff₀ hk_q]; linarith only [hcast]
  have hBC_q : 2 * c_q - b_q - cl_q < 1 / 2 := by
    have hcast : (2 : ℚ) * ((D.B₀.card : ℚ) + (D.C₀.card : ℚ)) < (k : ℚ) := by exact_mod_cast hBC_lt
    have hnum : 2 * (D.c : ℚ) - (D.BelowB.card : ℚ) - (D.BelowC.card : ℚ) = (D.B₀.card : ℚ) + (D.C₀.card : ℚ) := by
      linarith only [hBsum_q, hCsum_q]
    have hrew : 2 * c_q - b_q - cl_q = ((D.B₀.card : ℚ) + (D.C₀.card : ℚ)) / (k : ℚ) := by
      dsimp [c_q, b_q, cl_q]
      rw [show 2 * ((D.c : ℚ) / (k : ℚ)) - (D.BelowB.card : ℚ) / (k : ℚ) - (D.BelowC.card : ℚ) / (k : ℚ) =
        (2 * (D.c : ℚ) - (D.BelowB.card : ℚ) - (D.BelowC.card : ℚ)) / (k : ℚ) by ring, hnum]
    rw [hrew, div_lt_iff₀ hk_q]; linarith only [hcast]
  have hCA_q : 2 * c_q - cl_q - a_q < 1 / 2 := by
    have hcast : (2 : ℚ) * ((D.C₀.card : ℚ) + (D.A₀.card : ℚ)) < (k : ℚ) := by exact_mod_cast hCA_lt
    have hnum : 2 * (D.c : ℚ) - (D.BelowC.card : ℚ) - (D.BelowA.card : ℚ) = (D.C₀.card : ℚ) + (D.A₀.card : ℚ) := by
      linarith only [hCsum_q, hAsum_q]
    have hrew : 2 * c_q - cl_q - a_q = ((D.C₀.card : ℚ) + (D.A₀.card : ℚ)) / (k : ℚ) := by
      dsimp [c_q, cl_q, a_q]
      rw [show 2 * ((D.c : ℚ) / (k : ℚ)) - (D.BelowC.card : ℚ) / (k : ℚ) - (D.BelowA.card : ℚ) / (k : ℚ) =
        (2 * (D.c : ℚ) - (D.BelowC.card : ℚ) - (D.BelowA.card : ℚ)) / (k : ℚ) by ring, hnum]
    rw [hrew, div_lt_iff₀ hk_q]; linarith only [hcast]
  have hdiffAB : a_q - b_q < 1 / 5 := by
    have : (5 : ℚ) * (D.BelowA.card : ℚ) < (k : ℚ) + 5 * (D.BelowB.card : ℚ) := by exact_mod_cast hdiff1.1
    dsimp [a_q, b_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [this]
  have hdiffBC : b_q - cl_q < 1 / 5 := by
    have : (5 : ℚ) * (D.BelowB.card : ℚ) < (k : ℚ) + 5 * (D.BelowC.card : ℚ) := by exact_mod_cast hdiff1.2.1
    dsimp [b_q, cl_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [this]
  have hdiffCA : cl_q - a_q < 1 / 5 := by
    have : (5 : ℚ) * (D.BelowC.card : ℚ) < (k : ℚ) + 5 * (D.BelowA.card : ℚ) := by exact_mod_cast hdiff1.2.2
    dsimp [cl_q, a_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [this]
  have hdiffBA : b_q - a_q < 1 / 5 := by
    have hnat : 5 * (D.BelowA.card + 2 * D.A₀.card) < k + 5 * (D.BelowB.card + 2 * D.B₀.card) := hdiff2.1
    have hq : (5 : ℚ) * ((D.BelowA.card : ℚ) + 2 * (D.A₀.card : ℚ)) < (k : ℚ) + 5 * ((D.BelowB.card : ℚ) + 2 * (D.B₀.card : ℚ)) := by
      exact_mod_cast hnat
    dsimp [b_q, a_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [hq, hAsum_q, hBsum_q]
  have hdiffCB : cl_q - b_q < 1 / 5 := by
    have hnat : 5 * (D.BelowB.card + 2 * D.B₀.card) < k + 5 * (D.BelowC.card + 2 * D.C₀.card) := hdiff2.2.1
    have hq : (5 : ℚ) * ((D.BelowB.card : ℚ) + 2 * (D.B₀.card : ℚ)) < (k : ℚ) + 5 * ((D.BelowC.card : ℚ) + 2 * (D.C₀.card : ℚ)) := by
      exact_mod_cast hnat
    dsimp [cl_q, b_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [hq, hBsum_q, hCsum_q]
  have hdiffAC : a_q - cl_q < 1 / 5 := by
    have hnat : 5 * (D.BelowC.card + 2 * D.C₀.card) < k + 5 * (D.BelowA.card + 2 * D.A₀.card) := hdiff2.2.2
    have hq : (5 : ℚ) * ((D.BelowC.card : ℚ) + 2 * (D.C₀.card : ℚ)) < (k : ℚ) + 5 * ((D.BelowA.card : ℚ) + 2 * (D.A₀.card : ℚ)) := by
      exact_mod_cast hnat
    dsimp [a_q, cl_q]; rw [← sub_div, div_lt_iff₀ hk_q]; linarith only [hq, hCsum_q, hAsum_q]
  have ha_nn : 0 ≤ a_q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_q)
  have hb_nn : 0 ≤ b_q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_q)
  have hcl_nn : 0 ≤ cl_q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_q)
  -- Split by whether C also jumps across k/2 or not:
  by_cases hjumpC : k ≤ 2 * (D.BelowC.card + 2 * D.C₀.card)
  · have hFC := hjump_lb T.C D.BelowC (K ∩ T.C) hBelC_sub Finset.inter_subset_right D.hC_disj1
      (by have := D.hC_sum; omega) (by omega) (fun u hu => D.hconst u (Finset.mem_inter.mp hu).1)
      (T.half_fwdDeg_gt_C hno)
    have hFC_q : 9 / 50 - (1 / 2 - cl_q) * c_q < (∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have hid : (9 / 50 - (1 / 2 - cl_q) * c_q) * (k : ℚ) ^ 2 =
          9 / 50 * (k : ℚ) ^ 2 - ((k : ℚ) / 2 - (D.BelowC.card : ℚ)) * (D.c : ℚ) := by
        dsimp [cl_q, c_q]; field_simp [hk_q.ne']
      rw [hid]; exact hFC
    have hcert := jumping_scc_case3_all_jump c_q a_q b_q cl_q ha_lt hb_lt hcl_lt hc_gt_q hc_le_q
      hAB_q hBC_q hCA_q hdiffAB hdiffBA hdiffBC hdiffCB hdiffCA hdiffAC
    nlinarith only [htf_q, hFA_q, hFB_q, hFC_q, hcert, ha_nn, hb_nn, hcl_nn]
  · push Not at hjumpC
    have hnojumpC_q : 2 * c_q - cl_q < 1 / 2 := by
      have := D.hC_sum
      have h1 : 2 * (2 * (D.c : ℚ) - (D.BelowC.card : ℚ)) < (k : ℚ) := by
        have : 2 * (D.BelowC.card + 2 * D.C₀.card) < k := hjumpC
        have hcast : (2 : ℚ) * ((D.BelowC.card + 2 * D.C₀.card : ℕ) : ℚ) < (k : ℚ) := by exact_mod_cast this
        have hsum_q : (D.BelowC.card : ℚ) + (D.C₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hC_sum
        push_cast at hcast; linarith
      dsimp [c_q, cl_q]; rw [show 2 * ((D.c : ℚ) / k) - (D.BelowC.card : ℚ) / k =
        (2 * (D.c : ℚ) - (D.BelowC.card : ℚ)) / k by ring, div_lt_iff₀ hk_q]; linarith
    have htot := T.crossEdges_eq_half_sq
    have htot_C : 2 * ∑ u ∈ T.C, T.fwdDeg u = k ^ 2 := by
      have h1 : ∑ u ∈ T.C, T.fwdDeg u = T.crossEdges T.C T.A := Finset.sum_congr rfl fun u hu => T.fwdDeg_C hu
      rw [h1]; exact htot.2.2
    have hFC := (lower_envelope_of_half_gt T.C D.BelowC T.fwdDeg k T.hk_pos T.hk_even T.hcardC
      hBelC_sub htot_C (T.half_fwdDeg_gt_C hno)).1 (by have := D.hC_sum; omega)
    have hFC_q : 16 / 25 * cl_q - 7 / 50 < (∑ u ∈ D.BelowC, (T.fwdDeg u : ℚ)) / (k : ℚ) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have hid : (16 / 25 * cl_q - 7 / 50) * (k : ℚ) ^ 2 =
          16 / 25 * (D.BelowC.card : ℚ) * (k : ℚ) - 7 / 50 * (k : ℚ) ^ 2 := by
        dsimp [cl_q]; field_simp [hk_q.ne']
      rw [hid]; exact hFC
    have hcert := jumping_scc_case3_two_jump c_q a_q b_q cl_q ha_lt hb_lt hcl_lt hc_gt_q hc_le_q
      hnojumpC_q hAB_q hdiffCA hdiffCB
    nlinarith only [htf_q, hFA_q, hFB_q, hFC_q, hcert, ha_nn, hb_nn, hcl_nn]

/-
## Part 4D: Self-Contained Exact Fractional Rounding (`L1`) & Jumping SCC Case 2
-/

omit [Fintype V] [DecidableEq V] in
private lemma two_mul_induce_edgeSet_ncard (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma shift_quad_rat_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℚ) {u w : V} (huw : u ≠ w) {δ : ℚ} (hδ : 0 ≤ δ)
    (hs : (∑ x : V, if G.Adj u x then p x else 0) ≤ ∑ x : V, if G.Adj w x then p x else 0) :
    let p' : V → ℚ := fun x => if x = u then p u + δ else if x = w then p w - δ else p x
    (∑ x : V, ∑ y : V, if G.Adj x y then p' x * p' y else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then p x * p y else 0 := by
  intro p'
  let d : V → ℚ := fun x => if x = u then δ else if x = w then -δ else 0
  have hp' : ∀ x : V, p' x = p x + d x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [p', d]
    · by_cases hxw : x = w
      · subst hxw; simp [p', d, hxu]; ring
      · simp [p', d, hxu, hxw]
  have hQ : (∑ x : V, ∑ y : V, if G.Adj x y then p' x * p' y else 0) -
      (∑ x : V, ∑ y : V, if G.Adj x y then p x * p y else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then p x * d y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then d x * d y else 0) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases hxy : G.Adj x y
    · simp only [hxy, if_true, hp' x, hp' y]; ring
    · simp [hxy]
  have hsym : (∑ x : V, ∑ y : V, if G.Adj x y then p x * d y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases h : G.Adj y x
    · have h' : G.Adj x y := h.symm
      simp only [h, h', if_true]; ring
    · have h' : ¬ G.Adj x y := fun hxy => h hxy.symm
      simp [h, h']
  have hsum_d : ∀ f : V → ℚ, ∑ x : V, d x * f x = δ * (f u - f w) := by
    intro f
    have hsub : ∀ x : V, d x * f x = (if x = u then δ * f u else 0) +
        (if x = w then -δ * f w else 0) := by
      intro x
      by_cases hxu : x = u
      · subst hxu; simp [d, huw]
      · by_cases hxw : x = w
        · subst hxw; simp [d, hxu]
        · simp [d, hxu, hxw]
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hlin : (∑ x : V, ∑ y : V, if G.Adj x y then d x * p y else 0) =
      δ * ((∑ x : V, if G.Adj u x then p x else 0) - (∑ x : V, if G.Adj w x then p x else 0)) := by
    have hterm : ∀ x : V, (∑ y : V, if G.Adj x y then d x * p y else 0) =
        d x * (∑ y : V, if G.Adj x y then p y else 0) := by
      intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [hterm]
    exact hsum_d _
  have hquad : (∑ x : V, ∑ y : V, if G.Adj x y then d x * d y else 0) =
      -(if G.Adj u w then 2 * δ ^ 2 else 0) := by
    have hterm : ∀ x : V, (∑ y : V, if G.Adj x y then d x * d y else 0) =
        d x * (∑ y : V, if G.Adj x y then d y else 0) := by
      intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [hterm]
    rw [hsum_d]
    have hinner : ∀ z : V, (∑ y : V, if G.Adj z y then d y else 0) =
        (if G.Adj z u then δ else 0) + (if G.Adj z w then -δ else 0) := by
      intro z
      have hsub : ∀ y : V, (if G.Adj z y then d y else 0) =
          (if y = u then (if G.Adj z u then δ else 0) else 0) +
          (if y = w then (if G.Adj z w then -δ else 0) else 0) := by
        intro y
        by_cases hyu : y = u
        · subst hyu; simp [d, huw]
        · by_cases hyw : y = w
          · subst hyw; simp [d, hyu]
          · simp [d, hyu, hyw]
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hinner u, hinner w]
    by_cases huw_adj : G.Adj u w
    · have hwu_adj : G.Adj w u := huw_adj.symm
      simp [huw_adj, hwu_adj]; ring
    · have hwu_adj : ¬ G.Adj w u := fun h => huw_adj h.symm
      simp [huw_adj, hwu_adj]
  have h1 : 2 * δ * ((∑ x : V, if G.Adj u x then p x else 0) -
      (∑ x : V, if G.Adj w x then p x else 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : (0 : ℚ) ≤ if G.Adj u w then 2 * δ ^ 2 else 0 := by split_ifs <;> positivity
  linarith

/-- **Exact Fractional Rounding (`L1`) for `BalTri`:**
    Any fractional weighting `p : V → [0, 1]` with `∑ p = 3k/2` has
    `9/25 * k^2 < ∑_{u ~ v} p u * p v` (i.e. `Q(p) = (1/2) ∑_{u ~ v} p u * p v > 9/50 * k^2`). -/
private lemma BalTri.fractional_quad_gt (T : BalTri G k)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (p : V → ℚ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hsum : ∑ v : V, p v = 3 * (k : ℚ) / 2) :
    (9 : ℚ) / 25 * (k : ℚ) ^ 2 <
      ∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0 := by
  obtain ⟨h, hk_eq⟩ := T.hk_even
  have hsumk : ∑ v : V, p v = ((3 * h : ℕ) : ℚ) := by
    rw [hsum, hk_eq]; push_cast; ring
  suffices ∀ m : ℕ, ∀ q : V → ℚ,
      (∀ v, 0 ≤ q v) → (∀ v, q v ≤ 1) → (∑ v : V, q v = ((3 * h : ℕ) : ℚ)) →
      (Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)).card ≤ m →
      (9 : ℚ) / 25 * (k : ℚ) ^ 2 <
        ∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0 by
    exact this (Fintype.card V) p hp0 hp1 hsumk (Finset.card_le_univ _)
  intro m
  induction m with
  | zero =>
    intro q hq0 hq1 hqsum hfrac0
    have hbin : ∀ v : V, q v = 0 ∨ q v = 1 := by
      intro v
      by_contra h'
      push Not at h'
      have hmem : v ∈ Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hq0 v) (Ne.symm h'.1),
          lt_of_le_of_ne (hq1 v) h'.2⟩
      have hpos : 0 < (Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    let S : Finset V := Finset.univ.filter (fun v => q v = 1)
    have hScard : (S.card : ℚ) = ((3 * h : ℕ) : ℚ) := by
      rw [← hqsum]
      have hite : ∀ v : V, q v = if v ∈ S then 1 else 0 := by
        intro v
        rcases hbin v with h0 | h1
        · have hnot : v ∉ S := by simp [S, h0]
          simp [hnot, h0]
        · have hmem : v ∈ S := by simp [S, h1]
          simp [hmem, h1]
      calc (S.card : ℚ) = ∑ v : V, if v ∈ S then (1 : ℚ) else 0 := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ v : V, q v := Finset.sum_congr rfl fun v _ => (hite v).symm
    have hScard_nat : S.card = 3 * h := by exact_mod_cast hScard
    have hb := hno S (by omega)
    have h2e := two_mul_induce_edgeSet_ncard G S
    have hQeq : (∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0) =
        ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
      rw [h2e]
      have h1 : ∀ u : V, (∑ v : V, if G.Adj u v then q u * q v else 0) =
          if u ∈ S then (((S.filter (G.Adj u)).card : ℕ) : ℚ) else 0 := by
        intro u
        by_cases hu : u ∈ S
        · have hqu : q u = 1 := (Finset.mem_filter.mp hu).2
          simp only [hu, if_true, hqu, one_mul]
          have h2 : ∀ v : V, (if G.Adj u v then q v else 0) =
              if v ∈ S.filter (G.Adj u) then (1 : ℚ) else 0 := by
            intro v
            by_cases huv : G.Adj u v
            · rcases hbin v with h0 | h1
              · have : v ∉ S.filter (G.Adj u) := by simp [S, h0]
                simp [huv, h0, this]
              · have : v ∈ S.filter (G.Adj u) := by simp [S, h1, huv]
                simp [huv, h1, this]
            · have : v ∉ S.filter (G.Adj u) := by simp [huv]
              simp [huv, this]
          simp_rw [h2, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · have hqu : q u = 0 := by
            rcases hbin u with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩) hu
          simp [hu, hqu]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_sum]
    rw [hQeq]
    have hbz : (3 * (k : ℚ)) ^ 2 < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hb
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  | succ m ih =>
    intro q hq0 hq1 hqsum hfrac
    set F := Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)
    by_cases hF1 : F.card ≤ 1
    · have hF0 : F.card = 0 := by
        by_contra hne
        have hcard1 : F.card = 1 := by omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1
        have hv₀_mem : v₀ ∈ F := by rw [hv₀]; simp
        have hv₀_frac := (Finset.mem_filter.mp hv₀_mem).2
        let S1 : Finset V := Finset.univ.filter (fun v => q v = 1)
        have hsum_split : ∑ v : V, q v = (S1.card : ℚ) + q v₀ := by
          have h1 : ∀ v : V, q v = (if v ∈ S1 then (1 : ℚ) else 0) + (if v = v₀ then q v₀ else 0) := by
            intro v
            by_cases hvv : v = v₀
            · subst hvv
              have hnot : v ∉ S1 := by simp [S1]; linarith
              simp [hnot]
            · have hnotF : v ∉ F := by rw [hv₀]; simp [hvv]
              have h01 : q v = 0 ∨ q v = 1 := by
                by_contra h'
                push Not at h'
                exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (hq0 v) (Ne.symm h'.1), lt_of_le_of_ne (hq1 v) h'.2⟩)
              rcases h01 with h0 | h1
              · have hnot : v ∉ S1 := by simp [S1, h0]
                simp [hnot, hvv, h0]
              · have hmem : v ∈ S1 := by simp [S1, h1]
                simp [hmem, hvv, h1]
          rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_ite_eq', if_pos (Finset.mem_univ v₀)]
        have hqv₀_eq : q v₀ = ((3 * h : ℕ) : ℚ) - (S1.card : ℚ) := by linarith
        have hlt1 : (S1.card : ℚ) < ((3 * h : ℕ) : ℚ) := by linarith
        have hlt2 : ((3 * h : ℕ) : ℚ) < (S1.card : ℚ) + 1 := by linarith
        have hnat1 : S1.card < 3 * h := by exact_mod_cast hlt1
        have hnat2 : 3 * h < S1.card + 1 := by exact_mod_cast hlt2
        omega
      exact ih q hq0 hq1 hqsum (by rw [show (Finset.univ.filter (fun v : V => 0 < q v ∧ q v < 1)).card = 0 from hF0]; exact Nat.zero_le m)
    · obtain ⟨u0, hu0, w0, hw0, hne0⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
      have hu0' := (Finset.mem_filter.mp hu0).2
      have hw0' := (Finset.mem_filter.mp hw0).2
      have hpair : ∃ u w : V, u ≠ w ∧ 0 < q u ∧ q u < 1 ∧ 0 < q w ∧ q w < 1 ∧
          (∑ x : V, if G.Adj u x then q x else 0) ≤ ∑ x : V, if G.Adj w x then q x else 0 := by
        by_cases hle_s : (∑ x : V, if G.Adj u0 x then q x else 0) ≤
            ∑ x : V, if G.Adj w0 x then q x else 0
        · exact ⟨u0, w0, hne0, hu0'.1, hu0'.2, hw0'.1, hw0'.2, hle_s⟩
        · exact ⟨w0, u0, hne0.symm, hw0'.1, hw0'.2, hu0'.1, hu0'.2, le_of_not_ge hle_s⟩
      obtain ⟨u, w, huw, hu_lo, hu_hi, hw_lo, hw_hi, hs_le⟩ := hpair
      set δ : ℚ := min (1 - q u) (q w)
      have hδ_pos : 0 < δ := lt_min (by linarith) hw_lo
      have hδ_u : q u + δ ≤ 1 := by have := min_le_left (1 - q u) (q w); linarith
      have hδ_w : 0 ≤ q w - δ := by have := min_le_right (1 - q u) (q w); linarith
      let q' : V → ℚ := fun x => if x = u then q u + δ else if x = w then q w - δ else q x
      have hq'0 : ∀ x, 0 ≤ q' x := by
        intro x; by_cases hxu : x = u
        · subst hxu; simp [q']; linarith
        · by_cases hxw : x = w
          · subst hxw; simp [q', hxu]; linarith
          · simp [q', hxu, hxw]; exact hq0 x
      have hq'1 : ∀ x, q' x ≤ 1 := by
        intro x; by_cases hxu : x = u
        · subst hxu; simp [q']; exact hδ_u
        · by_cases hxw : x = w
          · subst hxw; simp [q', hxu]; linarith
          · simp [q', hxu, hxw]; exact hq1 x
      have hq'sum : ∑ x : V, q' x = ((3 * h : ℕ) : ℚ) := by
        rw [← hqsum]
        have hsub : ∀ x : V, q' x - q x = (if x = u then δ else 0) + (if x = w then -δ else 0) := by
          intro x; by_cases hxu : x = u
          · subst hxu; simp [q', huw]
          · by_cases hxw : x = w
            · subst hxw; simp [q', hxu]
            · simp [q', hxu, hxw]
        have hdiff : (∑ x : V, q' x) - (∑ x : V, q x) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        linarith
      have hF'_lt : (Finset.univ.filter (fun v : V => 0 < q' v ∧ q' v < 1)).card < F.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hxu : x = u
          · subst hxu; exact ⟨hu_lo, hu_hi⟩
          · by_cases hxw : x = w
            · subst hxw; exact ⟨hw_lo, hw_hi⟩
            · simp [q', hxu, hxw] at hx'; exact hx'
        · intro heq
          rcases min_cases (1 - q u) (q w) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hu_in : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lo, hu_hi⟩
            rw [← heq] at hu_in
            have := (Finset.mem_filter.mp hu_in).2
            simp [q', δ, hmin] at this
          · have hw_in : w ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩
            rw [← heq] at hw_in
            have := (Finset.mem_filter.mp hw_in).2
            simp [q', huw.symm, δ, hmin] at this
      have hQle := shift_quad_rat_le G q huw hδ_pos.le hs_le
      have hih := ih q' hq'0 hq'1 hq'sum (by omega)
      linarith

/-- Helper: exact cross-edge counts between `R_i = Below_i ∪ Above_i` and `U₀ = A₀ ∪ B₀ ∪ C₀`,
    and between `R_A, R_B, R_C` in any `SCCDecomp`. -/
private lemma SCCDecomp.outside_edge_counts {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K) :
    let RA := D.BelowA ∪ D.AboveA
    let RB := D.BelowB ∪ D.AboveB
    let RC := D.BelowC ∪ D.AboveC
    let U₀ := D.A₀ ∪ D.B₀ ∪ D.C₀
    T.crossEdges RA U₀ = D.BelowA.card * D.C₀.card + D.AboveA.card * D.B₀.card ∧
    T.crossEdges RB U₀ = D.BelowB.card * D.A₀.card + D.AboveB.card * D.C₀.card ∧
    T.crossEdges RC U₀ = D.BelowC.card * D.B₀.card + D.AboveC.card * D.A₀.card ∧
    2 * T.crossEdges RA RB + 4 * D.A₀.card * D.B₀.card +
      4 * D.A₀.card * D.BelowB.card + 4 * D.B₀.card * D.AboveA.card = k ^ 2 ∧
    2 * T.crossEdges RB RC + 4 * D.B₀.card * D.C₀.card +
      4 * D.B₀.card * D.BelowC.card + 4 * D.C₀.card * D.AboveB.card = k ^ 2 ∧
    2 * T.crossEdges RC RA + 4 * D.C₀.card * D.A₀.card +
      4 * D.C₀.card * D.BelowA.card + 4 * D.A₀.card * D.AboveC.card = k ^ 2 := by
  intro RA RB RC U₀
  have hBelA_sub : D.BelowA ⊆ T.A := fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hAbvA_sub : D.AboveA ⊆ T.A := fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_right _ hx
  have hBelB_sub : D.BelowB ⊆ T.B := fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hAbvB_sub : D.AboveB ⊆ T.B := fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_right _ hx
  have hBelC_sub : D.BelowC ⊆ T.C := fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hAbvC_sub : D.AboveC ⊆ T.C := fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_right _ hx
  have hA0_sub : D.A₀ ⊆ K ∩ T.A := fun x hx => by rw [← D.hA_K]; exact Finset.mem_union_left _ hx
  have hA1_sub : D.A₁ ⊆ K ∩ T.A := fun x hx => by rw [← D.hA_K]; exact Finset.mem_union_right _ hx
  have hB0_sub : D.B₀ ⊆ K ∩ T.B := fun x hx => by rw [← D.hB_K]; exact Finset.mem_union_left _ hx
  have hB1_sub : D.B₁ ⊆ K ∩ T.B := fun x hx => by rw [← D.hB_K]; exact Finset.mem_union_right _ hx
  have hC0_sub : D.C₀ ⊆ K ∩ T.C := fun x hx => by rw [← D.hC_K]; exact Finset.mem_union_left _ hx
  have hC1_sub : D.C₁ ⊆ K ∩ T.C := fun x hx => by rw [← D.hC_K]; exact Finset.mem_union_right _ hx
  -- Helper: crossEdges (X ∪ Y) Z = crossEdges X Z + crossEdges Y Z for disjoint X, Y:
  have hce_union_l : ∀ X Y Z : Finset V, Disjoint X Y →
      T.crossEdges (X ∪ Y) Z = T.crossEdges X Z + T.crossEdges Y Z := fun X Y Z h =>
    Finset.sum_union h
  have hce_union_r : ∀ X Y Z : Finset V, Disjoint Y Z →
      T.crossEdges X (Y ∪ Z) = T.crossEdges X Y + T.crossEdges X Z := by
    intro X Y Z h
    rw [T.crossEdges_symm, hce_union_l Y Z X h, T.crossEdges_symm Y X, T.crossEdges_symm Z X]
  have hce_zero : ∀ X Y : Finset V, (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → T.crossEdges X Y = 0 := by
    intro X Y hno
    apply Finset.sum_eq_zero; intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy => hno x hx y hy
  have hce_full : ∀ X Y : Finset V, (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) → T.crossEdges X Y = X.card * Y.card := by
    intro X Y hall
    calc T.crossEdges X Y = ∑ x ∈ X, Y.card := Finset.sum_congr rfl fun x hx => by
            rw [Finset.filter_true_of_mem (fun y hy => hall x hx y hy)]
      _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]
  have hd_AB0 : Disjoint D.A₀ D.B₀ := T.hAB.mono (fun x hx => (Finset.mem_inter.mp (hA0_sub hx)).2)
    (fun x hx => (Finset.mem_inter.mp (hB0_sub hx)).2)
  have hd_ABC0 : Disjoint (D.A₀ ∪ D.B₀) D.C₀ := Finset.disjoint_union_left.mpr
    ⟨T.hCA.symm.mono (fun x hx => (Finset.mem_inter.mp (hA0_sub hx)).2)
      (fun x hx => (Finset.mem_inter.mp (hC0_sub hx)).2),
     T.hBC.mono (fun x hx => (Finset.mem_inter.mp (hB0_sub hx)).2)
      (fun x hx => (Finset.mem_inter.mp (hC0_sub hx)).2)⟩
  have hRA_U0 : T.crossEdges RA U₀ = D.BelowA.card * D.C₀.card + D.AboveA.card * D.B₀.card := by
    dsimp [RA, U₀]
    rw [hce_union_l _ _ _ D.hA_disj2, hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0,
        hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0]
    rw [hce_zero D.BelowA D.A₀ (fun a ha a' ha' => T.not_adj_A (hBelA_sub ha) (Finset.mem_inter.mp (hA0_sub ha')).2),
        hce_zero D.BelowA D.B₀ (fun a ha b hb => D.hBelowA_KB a ha b (hB0_sub hb)),
        hce_full D.BelowA D.C₀ (fun a ha z hz => (D.hBelowA_KC a ha z (hC0_sub hz)).symm),
        hce_zero D.AboveA D.A₀ (fun a ha a' ha' => T.not_adj_A (hAbvA_sub ha) (Finset.mem_inter.mp (hA0_sub ha')).2),
        hce_full D.AboveA D.B₀ (fun a ha b hb => D.hAboveA_KB a ha b (hB0_sub hb)),
        hce_zero D.AboveA D.C₀ (fun a ha z hz hadj => D.hAboveA_KC a ha z (hC0_sub hz) hadj.symm)]
    omega
  have hRB_U0 : T.crossEdges RB U₀ = D.BelowB.card * D.A₀.card + D.AboveB.card * D.C₀.card := by
    dsimp [RB, U₀]
    rw [hce_union_l _ _ _ D.hB_disj2, hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0,
        hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0]
    rw [hce_full D.BelowB D.A₀ (fun b hb a ha => (D.hBelowB_KA b hb a (hA0_sub ha)).symm),
        hce_zero D.BelowB D.B₀ (fun b hb b' hb' => T.not_adj_B (hBelB_sub hb) (Finset.mem_inter.mp (hB0_sub hb')).2),
        hce_zero D.BelowB D.C₀ (fun b hb z hz => D.hBelowB_KC b hb z (hC0_sub hz)),
        hce_zero D.AboveB D.A₀ (fun b hb a ha hadj => D.hAboveB_KA b hb a (hA0_sub ha) hadj.symm),
        hce_zero D.AboveB D.B₀ (fun b hb b' hb' => T.not_adj_B (hAbvB_sub hb) (Finset.mem_inter.mp (hB0_sub hb')).2),
        hce_full D.AboveB D.C₀ (fun b hb z hz => D.hAboveB_KC b hb z (hC0_sub hz))]
    omega
  have hRC_U0 : T.crossEdges RC U₀ = D.BelowC.card * D.B₀.card + D.AboveC.card * D.A₀.card := by
    dsimp [RC, U₀]
    rw [hce_union_l _ _ _ D.hC_disj2, hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0,
        hce_union_r _ _ _ hd_ABC0, hce_union_r _ _ _ hd_AB0]
    rw [hce_zero D.BelowC D.A₀ (fun z hz a ha => D.hBelowC_KA z hz a (hA0_sub ha)),
        hce_full D.BelowC D.B₀ (fun z hz b hb => (D.hBelowC_KB z hz b (hB0_sub hb)).symm),
        hce_zero D.BelowC D.C₀ (fun z hz z' hz' => T.not_adj_C (hBelC_sub hz) (Finset.mem_inter.mp (hC0_sub hz')).2),
        hce_full D.AboveC D.A₀ (fun z hz a ha => D.hAboveC_KA z hz a (hA0_sub ha)),
        hce_zero D.AboveC D.B₀ (fun z hz b hb hadj => D.hAboveC_KB z hz b (hB0_sub hb) hadj.symm),
        hce_zero D.AboveC D.C₀ (fun z hz z' hz' => T.not_adj_C (hAbvC_sub hz) (Finset.mem_inter.mp (hC0_sub hz')).2)]
    omega
  -- Now decompose crossEdges T.A T.B = crossEdges (RA ∪ (K ∩ T.A)) (RB ∪ (K ∩ T.B)):
  have htot := T.crossEdges_eq_half_sq
  have hRA_KA_eq : RA ∪ (K ∩ T.A) = T.A := by
    calc RA ∪ (K ∩ T.A) = D.BelowA ∪ (K ∩ T.A) ∪ D.AboveA := by dsimp [RA]; ext x; simp only [Finset.mem_union]; tauto
      _ = T.A := D.hA_part
  have hRA_KA_disj : Disjoint RA (K ∩ T.A) := Finset.disjoint_union_left.mpr ⟨D.hA_disj1, D.hA_disj3.symm⟩
  have hRB_KB_eq : RB ∪ (K ∩ T.B) = T.B := by
    calc RB ∪ (K ∩ T.B) = D.BelowB ∪ (K ∩ T.B) ∪ D.AboveB := by dsimp [RB]; ext x; simp only [Finset.mem_union]; tauto
      _ = T.B := D.hB_part
  have hRB_KB_disj : Disjoint RB (K ∩ T.B) := Finset.disjoint_union_left.mpr ⟨D.hB_disj1, D.hB_disj3.symm⟩
  have hRC_KC_eq : RC ∪ (K ∩ T.C) = T.C := by
    calc RC ∪ (K ∩ T.C) = D.BelowC ∪ (K ∩ T.C) ∪ D.AboveC := by dsimp [RC]; ext x; simp only [Finset.mem_union]; tauto
      _ = T.C := D.hC_part
  have hRC_KC_disj : Disjoint RC (K ∩ T.C) := Finset.disjoint_union_left.mpr ⟨D.hC_disj1, D.hC_disj3.symm⟩
  have hKA_card : (K ∩ T.A).card = 2 * D.A₀.card := by
    rw [← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; omega
  have hKB_card : (K ∩ T.B).card = 2 * D.B₀.card := by
    rw [← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; omega
  have hKC_card : (K ∩ T.C).card = 2 * D.C₀.card := by
    rw [← D.hC_K, Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; omega
  have heAB : 2 * T.crossEdges RA RB + 4 * D.A₀.card * D.B₀.card +
      4 * D.A₀.card * D.BelowB.card + 4 * D.B₀.card * D.AboveA.card = k ^ 2 := by
    have h1 := htot.1
    rw [← hRA_KA_eq, ← hRB_KB_eq, hce_union_l _ _ _ hRA_KA_disj,
        hce_union_r _ _ _ hRB_KB_disj, hce_union_r _ _ _ hRB_KB_disj] at h1
    have h_RA_KB : T.crossEdges RA (K ∩ T.B) = D.AboveA.card * (2 * D.B₀.card) := by
      dsimp [RA]; rw [hce_union_l _ _ _ D.hA_disj2, hce_zero _ _ D.hBelowA_KB,
        hce_full _ _ D.hAboveA_KB, hKB_card, zero_add]
    have h_KA_RB : T.crossEdges (K ∩ T.A) RB = (2 * D.A₀.card) * D.BelowB.card := by
      dsimp [RB]; rw [hce_union_r _ _ _ D.hB_disj2,
        hce_full _ _ (fun a ha b hb => D.hBelowB_KA b hb a ha),
        hce_zero _ _ (fun a ha b hb => D.hAboveB_KA b hb a ha), hKA_card, add_zero]
    have h_KA_KB : T.crossEdges (K ∩ T.A) (K ∩ T.B) = 2 * D.A₀.card * D.B₀.card := by
      rw [← D.hA_K, ← D.hB_K, hce_union_l _ _ _ D.hA_K_disj,
          hce_union_r _ _ _ D.hB_K_disj, hce_union_r _ _ _ D.hB_K_disj,
          hce_zero _ _ D.hAB_00, hce_full _ _ D.hAB_01,
          hce_full _ _ D.hAB_10, hce_zero _ _ D.hAB_11, ← D.hA_eq, ← D.hB_eq]
      ring
    rw [h_RA_KB, h_KA_RB, h_KA_KB] at h1; linarith
  have heBC : 2 * T.crossEdges RB RC + 4 * D.B₀.card * D.C₀.card +
      4 * D.B₀.card * D.BelowC.card + 4 * D.C₀.card * D.AboveB.card = k ^ 2 := by
    have h1 := htot.2.1
    rw [← hRB_KB_eq, ← hRC_KC_eq, hce_union_l _ _ _ hRB_KB_disj,
        hce_union_r _ _ _ hRC_KC_disj, hce_union_r _ _ _ hRC_KC_disj] at h1
    have h_RB_KC : T.crossEdges RB (K ∩ T.C) = D.AboveB.card * (2 * D.C₀.card) := by
      dsimp [RB]; rw [hce_union_l _ _ _ D.hB_disj2, hce_zero _ _ D.hBelowB_KC,
        hce_full _ _ D.hAboveB_KC, hKC_card, zero_add]
    have h_KB_RC : T.crossEdges (K ∩ T.B) RC = (2 * D.B₀.card) * D.BelowC.card := by
      dsimp [RC]; rw [hce_union_r _ _ _ D.hC_disj2,
        hce_full _ _ (fun b hb z hz => D.hBelowC_KB z hz b hb),
        hce_zero _ _ (fun b hb z hz => D.hAboveC_KB z hz b hb), hKB_card, add_zero]
    have h_KB_KC : T.crossEdges (K ∩ T.B) (K ∩ T.C) = 2 * D.B₀.card * D.C₀.card := by
      rw [← D.hB_K, ← D.hC_K, hce_union_l _ _ _ D.hB_K_disj,
          hce_union_r _ _ _ D.hC_K_disj, hce_union_r _ _ _ D.hC_K_disj,
          hce_zero _ _ D.hBC_00, hce_full _ _ D.hBC_01,
          hce_full _ _ D.hBC_10, hce_zero _ _ D.hBC_11, ← D.hB_eq, ← D.hC_eq]
      ring
    rw [h_RB_KC, h_KB_RC, h_KB_KC] at h1; linarith
  have heCA : 2 * T.crossEdges RC RA + 4 * D.C₀.card * D.A₀.card +
      4 * D.C₀.card * D.BelowA.card + 4 * D.A₀.card * D.AboveC.card = k ^ 2 := by
    have h1 := htot.2.2
    rw [← hRC_KC_eq, ← hRA_KA_eq, hce_union_l _ _ _ hRC_KC_disj,
        hce_union_r _ _ _ hRA_KA_disj, hce_union_r _ _ _ hRA_KA_disj] at h1
    have h_RC_KA : T.crossEdges RC (K ∩ T.A) = D.AboveC.card * (2 * D.A₀.card) := by
      dsimp [RC]; rw [hce_union_l _ _ _ D.hC_disj2, hce_zero _ _ D.hBelowC_KA,
        hce_full _ _ D.hAboveC_KA, hKA_card, zero_add]
    have h_KC_RA : T.crossEdges (K ∩ T.C) RA = (2 * D.C₀.card) * D.BelowA.card := by
      dsimp [RA]; rw [hce_union_r _ _ _ D.hA_disj2,
        hce_full _ _ (fun z hz a ha => D.hBelowA_KC a ha z hz),
        hce_zero _ _ (fun z hz a ha => D.hAboveA_KC a ha z hz), hKC_card, add_zero]
    have h_KC_KA : T.crossEdges (K ∩ T.C) (K ∩ T.A) = 2 * D.C₀.card * D.A₀.card := by
      rw [← D.hC_K, ← D.hA_K, hce_union_l _ _ _ D.hC_K_disj,
          hce_union_r _ _ _ D.hA_K_disj, hce_union_r _ _ _ D.hA_K_disj,
          hce_zero _ _ D.hCA_00, hce_full _ _ D.hCA_01,
          hce_full _ _ D.hCA_10, hce_zero _ _ D.hCA_11, ← D.hC_eq, ← D.hA_eq]
      ring
    rw [h_RC_KA, h_KC_RA, h_KC_KA] at h1; linarith
  exact ⟨hRA_U0, hRB_U0, hRC_U0, heAB, heBC, heCA⟩

/-- Evaluate `∑_{u ~ v} p u * p v` for a 4-block weighting on `(U₀, RA, RB, RC)`:
    weight `1` on `U₀`, `qA` on `RA`, `qB` on `RB`, `qC` on `RC`, `0` on `U₁`. -/
private lemma SCCDecomp.quad_eval_outside {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K)
    (qA qB qC : ℚ) :
    let RA := D.BelowA ∪ D.AboveA
    let RB := D.BelowB ∪ D.AboveB
    let RC := D.BelowC ∪ D.AboveC
    let U₀ := D.A₀ ∪ D.B₀ ∪ D.C₀
    let p : V → ℚ := fun v =>
      if v ∈ U₀ then 1 else if v ∈ RA then qA else if v ∈ RB then qB else if v ∈ RC then qC else 0
    (∑ u : V, ∑ v : V, if G.Adj u v then p u * p v else 0) =
      2 * (qA * (T.crossEdges RA U₀ : ℚ) + qB * (T.crossEdges RB U₀ : ℚ) +
           qC * (T.crossEdges RC U₀ : ℚ) +
           qA * qB * (T.crossEdges RA RB : ℚ) + qB * qC * (T.crossEdges RB RC : ℚ) +
           qC * qA * (T.crossEdges RC RA : ℚ)) := by
  intro RA RB RC U₀ p
  have hRA_sub : RA ⊆ T.A := Finset.union_subset
    (fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_right _ hx)
  have hRB_sub : RB ⊆ T.B := Finset.union_subset
    (fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_right _ hx)
  have hRC_sub : RC ⊆ T.C := Finset.union_subset
    (fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_right _ hx)
  have hA0_sub : D.A₀ ⊆ K ∩ T.A := fun x hx => by rw [← D.hA_K]; exact Finset.mem_union_left _ hx
  have hB0_sub : D.B₀ ⊆ K ∩ T.B := fun x hx => by rw [← D.hB_K]; exact Finset.mem_union_left _ hx
  have hC0_sub : D.C₀ ⊆ K ∩ T.C := fun x hx => by rw [← D.hC_K]; exact Finset.mem_union_left _ hx
  have hU0_ind : ∀ u ∈ U₀, ∀ v ∈ U₀, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [U₀, Finset.mem_union] at hu hv
    rcases hu with (huA | huB) | huC <;> rcases hv with (hvA | hvB) | hvC
    · exact T.not_adj_A (Finset.mem_inter.mp (hA0_sub huA)).2 (Finset.mem_inter.mp (hA0_sub hvA)).2 hadj
    · exact D.hAB_00 u huA v hvB hadj
    · exact D.hCA_00 v hvC u huA hadj.symm
    · exact D.hAB_00 v hvA u huB hadj.symm
    · exact T.not_adj_B (Finset.mem_inter.mp (hB0_sub huB)).2 (Finset.mem_inter.mp (hB0_sub hvB)).2 hadj
    · exact D.hBC_00 u huB v hvC hadj
    · exact D.hCA_00 u huC v hvA hadj
    · exact D.hBC_00 v hvB u huC hadj.symm
    · exact T.not_adj_C (Finset.mem_inter.mp (hC0_sub huC)).2 (Finset.mem_inter.mp (hC0_sub hvC)).2 hadj
  -- Pairwise disjointness of U₀, RA, RB, RC:
  have hd_U0_RA : Disjoint U₀ RA := by
    rw [Finset.disjoint_left]; intro x hxU hxR
    have hxA := hRA_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hA_disj1, D.hA_disj3.symm⟩) hxR (hA0_sub hA)
    · exact Finset.disjoint_left.mp T.hAB hxA (Finset.mem_inter.mp (hB0_sub hB)).2
    · exact Finset.disjoint_right.mp T.hCA hxA (Finset.mem_inter.mp (hC0_sub hC)).2
  have hd_U0_RB : Disjoint U₀ RB := by
    rw [Finset.disjoint_left]; intro x hxU hxR
    have hxB := hRB_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_right.mp T.hAB hxB (Finset.mem_inter.mp (hA0_sub hA)).2
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hB_disj1, D.hB_disj3.symm⟩) hxR (hB0_sub hB)
    · exact Finset.disjoint_left.mp T.hBC hxB (Finset.mem_inter.mp (hC0_sub hC)).2
  have hd_U0_RC : Disjoint U₀ RC := by
    rw [Finset.disjoint_left]; intro x hxU hxR
    have hxC := hRC_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_left.mp T.hCA hxC (Finset.mem_inter.mp (hA0_sub hA)).2
    · exact Finset.disjoint_right.mp T.hBC hxC (Finset.mem_inter.mp (hB0_sub hB)).2
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hC_disj1, D.hC_disj3.symm⟩) hxR (hC0_sub hC)
  have hd_RA_RB : Disjoint RA RB := T.hAB.mono hRA_sub hRB_sub
  have hd_RB_RC : Disjoint RB RC := T.hBC.mono hRB_sub hRC_sub
  have hd_RC_RA : Disjoint RC RA := T.hCA.mono hRC_sub hRA_sub
  -- Write p v as a sum of 4 indicators:
  have hp_eq : ∀ v : V, p v =
      (if v ∈ U₀ then (1 : ℚ) else 0) + (if v ∈ RA then qA else 0) +
      (if v ∈ RB then qB else 0) + (if v ∈ RC then qC else 0) := by
    intro v
    by_cases hU : v ∈ U₀
    · have h1 := Finset.disjoint_left.mp hd_U0_RA hU
      have h2 := Finset.disjoint_left.mp hd_U0_RB hU
      have h3 := Finset.disjoint_left.mp hd_U0_RC hU
      simp [p, hU, h1, h2, h3]
    · by_cases hA : v ∈ RA
      · have h2 := Finset.disjoint_left.mp hd_RA_RB hA
        have h3 := Finset.disjoint_right.mp hd_RC_RA hA
        simp [p, hU, hA, h2, h3]
      · by_cases hB : v ∈ RB
        · have h3 := Finset.disjoint_left.mp hd_RB_RC hB
          simp [p, hU, hA, hB, h3]
        · by_cases hC : v ∈ RC
          · simp [p, hU, hA, hB, hC]
          · simp [p, hU, hA, hB, hC]
  -- Helper: ∑_{u, v} (if Adj u v then (if u ∈ X then a else 0) * (if v ∈ Y then b else 0) else 0) = a * b * crossEdges X Y
  have hpair_sum : ∀ (X Y : Finset V) (a b : ℚ),
      (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ X then a else 0) * (if v ∈ Y then b else 0) else 0) =
      a * b * (T.crossEdges X Y : ℚ) := by
    intro X Y a b
    have h1 : ∀ u : V, (∑ v : V, if G.Adj u v then (if u ∈ X then a else 0) * (if v ∈ Y then b else 0) else 0) =
        if u ∈ X then a * b * ((Y.filter (G.Adj u)).card : ℚ) else 0 := by
      intro u
      by_cases hu : u ∈ X
      · simp only [hu, if_true]
        have h2 : ∀ v : V, (if G.Adj u v then a * (if v ∈ Y then b else 0) else 0) =
            if v ∈ Y.filter (G.Adj u) then a * b else 0 := by
          intro v; by_cases hv : v ∈ Y <;> by_cases hadj : G.Adj u v <;> simp [hv, hadj]
        simp_rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring
      · simp [hu]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    rw [← Nat.cast_sum]; rfl
  -- Expand p u * p v into 16 terms and evaluate each via hpair_sum:
  have hexp : ∀ u v : V, (if G.Adj u v then p u * p v else 0) =
      (if G.Adj u v then (if u ∈ U₀ then (1 : ℚ) else 0) * (if v ∈ U₀ then 1 else 0) else 0) +
      (if G.Adj u v then (if u ∈ U₀ then (1 : ℚ) else 0) * (if v ∈ RA then qA else 0) else 0) +
      (if G.Adj u v then (if u ∈ U₀ then (1 : ℚ) else 0) * (if v ∈ RB then qB else 0) else 0) +
      (if G.Adj u v then (if u ∈ U₀ then (1 : ℚ) else 0) * (if v ∈ RC then qC else 0) else 0) +
      (if G.Adj u v then (if u ∈ RA then qA else 0) * (if v ∈ U₀ then 1 else 0) else 0) +
      (if G.Adj u v then (if u ∈ RA then qA else 0) * (if v ∈ RA then qA else 0) else 0) +
      (if G.Adj u v then (if u ∈ RA then qA else 0) * (if v ∈ RB then qB else 0) else 0) +
      (if G.Adj u v then (if u ∈ RA then qA else 0) * (if v ∈ RC then qC else 0) else 0) +
      (if G.Adj u v then (if u ∈ RB then qB else 0) * (if v ∈ U₀ then 1 else 0) else 0) +
      (if G.Adj u v then (if u ∈ RB then qB else 0) * (if v ∈ RA then qA else 0) else 0) +
      (if G.Adj u v then (if u ∈ RB then qB else 0) * (if v ∈ RB then qB else 0) else 0) +
      (if G.Adj u v then (if u ∈ RB then qB else 0) * (if v ∈ RC then qC else 0) else 0) +
      (if G.Adj u v then (if u ∈ RC then qC else 0) * (if v ∈ U₀ then 1 else 0) else 0) +
      (if G.Adj u v then (if u ∈ RC then qC else 0) * (if v ∈ RA then qA else 0) else 0) +
      (if G.Adj u v then (if u ∈ RC then qC else 0) * (if v ∈ RB then qB else 0) else 0) +
      (if G.Adj u v then (if u ∈ RC then qC else 0) * (if v ∈ RC then qC else 0) else 0) := by
    intro u v; by_cases h : G.Adj u v
    · simp only [h, if_true, hp_eq u, hp_eq v]; ring
    · simp [h]
  simp_rw [hexp, Finset.sum_add_distrib, hpair_sum]
  have hce_U0 : T.crossEdges U₀ U₀ = 0 := by
    apply Finset.sum_eq_zero; intro u hu; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => hU0_ind u hu v hv
  have hce_RA : T.crossEdges RA RA = 0 := by
    apply Finset.sum_eq_zero; intro u hu; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => T.not_adj_A (hRA_sub hu) (hRA_sub hv)
  have hce_RB : T.crossEdges RB RB = 0 := by
    apply Finset.sum_eq_zero; intro u hu; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => T.not_adj_B (hRB_sub hu) (hRB_sub hv)
  have hce_RC : T.crossEdges RC RC = 0 := by
    apply Finset.sum_eq_zero; intro u hu; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => T.not_adj_C (hRC_sub hu) (hRC_sub hv)
  rw [hce_U0, hce_RA, hce_RB, hce_RC, T.crossEdges_symm U₀ RA, T.crossEdges_symm U₀ RB,
      T.crossEdges_symm U₀ RC, T.crossEdges_symm RB RA, T.crossEdges_symm RC RB,
      T.crossEdges_symm RA RC]
  push_cast; ring

/-- Helper: apply `fractional_quad_gt` to the 4-block weighting `(1 on U₀, qA on RA, qB on RB, qC on RC)`. -/
private lemma SCCDecomp.frac_outside_gt {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (qA qB qC : ℚ)
    (hA0 : 0 ≤ qA) (hA1 : qA ≤ 1) (hB0 : 0 ≤ qB) (hB1 : qB ≤ 1) (hC0 : 0 ≤ qC) (hC1 : qC ≤ 1)
    (hsum_w : ((D.A₀ ∪ D.B₀ ∪ D.C₀).card : ℚ) + qA * ((D.BelowA ∪ D.AboveA).card : ℚ) +
      qB * ((D.BelowB ∪ D.AboveB).card : ℚ) + qC * ((D.BelowC ∪ D.AboveC).card : ℚ) = 3 * (k : ℚ) / 2) :
    (9 : ℚ) / 50 * (k : ℚ) ^ 2 <
      qA * (T.crossEdges (D.BelowA ∪ D.AboveA) (D.A₀ ∪ D.B₀ ∪ D.C₀) : ℚ) +
      qB * (T.crossEdges (D.BelowB ∪ D.AboveB) (D.A₀ ∪ D.B₀ ∪ D.C₀) : ℚ) +
      qC * (T.crossEdges (D.BelowC ∪ D.AboveC) (D.A₀ ∪ D.B₀ ∪ D.C₀) : ℚ) +
      qA * qB * (T.crossEdges (D.BelowA ∪ D.AboveA) (D.BelowB ∪ D.AboveB) : ℚ) +
      qB * qC * (T.crossEdges (D.BelowB ∪ D.AboveB) (D.BelowC ∪ D.AboveC) : ℚ) +
      qC * qA * (T.crossEdges (D.BelowC ∪ D.AboveC) (D.BelowA ∪ D.AboveA) : ℚ) := by
  let RA := D.BelowA ∪ D.AboveA
  let RB := D.BelowB ∪ D.AboveB
  let RC := D.BelowC ∪ D.AboveC
  let U₀ := D.A₀ ∪ D.B₀ ∪ D.C₀
  let p : V → ℚ := fun v =>
    if v ∈ U₀ then 1 else if v ∈ RA then qA else if v ∈ RB then qB else if v ∈ RC then qC else 0
  have hp0 : ∀ v, 0 ≤ p v := fun v => by dsimp [p]; split_ifs <;> linarith
  have hp1 : ∀ v, p v ≤ 1 := fun v => by dsimp [p]; split_ifs <;> linarith
  have hA0_sub : D.A₀ ⊆ K ∩ T.A := fun x hx => by rw [← D.hA_K]; exact Finset.mem_union_left _ hx
  have hB0_sub : D.B₀ ⊆ K ∩ T.B := fun x hx => by rw [← D.hB_K]; exact Finset.mem_union_left _ hx
  have hC0_sub : D.C₀ ⊆ K ∩ T.C := fun x hx => by rw [← D.hC_K]; exact Finset.mem_union_left _ hx
  have hRA_sub : RA ⊆ T.A := Finset.union_subset
    (fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_right _ hx)
  have hRB_sub : RB ⊆ T.B := Finset.union_subset
    (fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_right _ hx)
  have hRC_sub : RC ⊆ T.C := Finset.union_subset
    (fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_right _ hx)
  have hd_U0_RA : Disjoint U₀ RA := by
    rw [Finset.disjoint_left]; intro x hxU hxR; have hxA := hRA_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hA_disj1, D.hA_disj3.symm⟩) hxR (hA0_sub hA)
    · exact Finset.disjoint_left.mp T.hAB hxA (Finset.mem_inter.mp (hB0_sub hB)).2
    · exact Finset.disjoint_right.mp T.hCA hxA (Finset.mem_inter.mp (hC0_sub hC)).2
  have hd_U0_RB : Disjoint U₀ RB := by
    rw [Finset.disjoint_left]; intro x hxU hxR; have hxB := hRB_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_right.mp T.hAB hxB (Finset.mem_inter.mp (hA0_sub hA)).2
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hB_disj1, D.hB_disj3.symm⟩) hxR (hB0_sub hB)
    · exact Finset.disjoint_left.mp T.hBC hxB (Finset.mem_inter.mp (hC0_sub hC)).2
  have hd_U0_RC : Disjoint U₀ RC := by
    rw [Finset.disjoint_left]; intro x hxU hxR; have hxC := hRC_sub hxR
    simp only [U₀, Finset.mem_union] at hxU
    rcases hxU with (hA | hB) | hC
    · exact Finset.disjoint_left.mp T.hCA hxC (Finset.mem_inter.mp (hA0_sub hA)).2
    · exact Finset.disjoint_right.mp T.hBC hxC (Finset.mem_inter.mp (hB0_sub hB)).2
    · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨D.hC_disj1, D.hC_disj3.symm⟩) hxR (hC0_sub hC)
  have hd_RA_RB : Disjoint RA RB := T.hAB.mono hRA_sub hRB_sub
  have hd_RB_RC : Disjoint RB RC := T.hBC.mono hRB_sub hRC_sub
  have hd_RC_RA : Disjoint RC RA := T.hCA.mono hRC_sub hRA_sub
  have hpsum : ∑ v : V, p v = 3 * (k : ℚ) / 2 := by
    have hp_eq : ∀ v : V, p v =
        (if v ∈ U₀ then (1 : ℚ) else 0) + (if v ∈ RA then qA else 0) +
        (if v ∈ RB then qB else 0) + (if v ∈ RC then qC else 0) := by
      intro v; by_cases hU : v ∈ U₀
      · simp [p, hU, Finset.disjoint_left.mp hd_U0_RA hU, Finset.disjoint_left.mp hd_U0_RB hU,
              Finset.disjoint_left.mp hd_U0_RC hU]
      · by_cases hA : v ∈ RA
        · simp [p, hU, hA, Finset.disjoint_left.mp hd_RA_RB hA, Finset.disjoint_right.mp hd_RC_RA hA]
        · by_cases hB : v ∈ RB
          · simp [p, hU, hA, hB, Finset.disjoint_left.mp hd_RB_RC hB]
          · by_cases hC : v ∈ RC <;> simp [p, hU, hA, hB, hC]
    simp_rw [hp_eq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    linarith
  have hfq := T.fractional_quad_gt hno p hp0 hp1 hpsum
  rw [D.quad_eval_outside qA qB qC] at hfq
  linarith

set_option maxHeartbeats 800000 in
/-- **Jumping SCC Case 2 Contradiction (`∀ pair, 18*k ≤ 25*(m_i + m_j)`):**
    - If any pair satisfies `2*(m_i + m_j) ≥ k + 2*m_k`, the uniform `1/2` weighting on `R = RA ∪ RB ∪ RC`
      gives `Q = 3/8 - (mA*mB + mB*mC + mC*mA)/2 < 9/50`.
    - Otherwise all three 2-block weights `p_i = (3/2 - M)/(r_j + r_k)` lie in `(0, 1)`,
      and `jumping_scc_case2` forces a contradiction. -/
private lemma BalTri.case2_contra (T : BalTri G k) {K : Finset V} (D : SCCDecomp T K)
    (hno : ∀ S : Finset V, 2 * S.card = 3 * k → (3 * k) ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard)
    (halpha : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k)
    (hAB : 18 * k ≤ 25 * (D.A₀.card + D.B₀.card))
    (hBC : 18 * k ≤ 25 * (D.B₀.card + D.C₀.card))
    (hCA : 18 * k ≤ 25 * (D.C₀.card + D.A₀.card)) : False := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr T.hk_pos
  let RA := D.BelowA ∪ D.AboveA
  let RB := D.BelowB ∪ D.AboveB
  let RC := D.BelowC ∪ D.AboveC
  let U₀ := D.A₀ ∪ D.B₀ ∪ D.C₀
  have hA0_sub : D.A₀ ⊆ K ∩ T.A := fun x hx => by rw [← D.hA_K]; exact Finset.mem_union_left _ hx
  have hB0_sub : D.B₀ ⊆ K ∩ T.B := fun x hx => by rw [← D.hB_K]; exact Finset.mem_union_left _ hx
  have hC0_sub : D.C₀ ⊆ K ∩ T.C := fun x hx => by rw [← D.hC_K]; exact Finset.mem_union_left _ hx
  have hd_AB0 : Disjoint D.A₀ D.B₀ := T.hAB.mono (fun x hx => (Finset.mem_inter.mp (hA0_sub hx)).2)
    (fun x hx => (Finset.mem_inter.mp (hB0_sub hx)).2)
  have hd_ABC0 : Disjoint (D.A₀ ∪ D.B₀) D.C₀ := Finset.disjoint_union_left.mpr
    ⟨T.hCA.symm.mono (fun x hx => (Finset.mem_inter.mp (hA0_sub hx)).2)
      (fun x hx => (Finset.mem_inter.mp (hC0_sub hx)).2),
     T.hBC.mono (fun x hx => (Finset.mem_inter.mp (hB0_sub hx)).2)
      (fun x hx => (Finset.mem_inter.mp (hC0_sub hx)).2)⟩
  have hU0_ind : G.IsIndepSet (U₀ : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, U₀, Finset.mem_union] at hu hv
    rcases hu with (huA | huB) | huC <;> rcases hv with (hvA | hvB) | hvC
    · exact T.not_adj_A (Finset.mem_inter.mp (hA0_sub huA)).2 (Finset.mem_inter.mp (hA0_sub hvA)).2 hadj
    · exact D.hAB_00 u huA v hvB hadj
    · exact D.hCA_00 v hvC u huA hadj.symm
    · exact D.hAB_00 v hvA u huB hadj.symm
    · exact T.not_adj_B (Finset.mem_inter.mp (hB0_sub huB)).2 (Finset.mem_inter.mp (hB0_sub hvB)).2 hadj
    · exact D.hBC_00 u huB v hvC hadj
    · exact D.hCA_00 u huC v hvA hadj
    · exact D.hBC_00 v hvB u huC hadj.symm
    · exact T.not_adj_C (Finset.mem_inter.mp (hC0_sub huC)).2 (Finset.mem_inter.mp (hC0_sub hvC)).2 hadj
  have hU0_card : U₀.card = D.A₀.card + D.B₀.card + D.C₀.card := by
    dsimp [U₀]; rw [Finset.card_union_of_disjoint hd_ABC0, Finset.card_union_of_disjoint hd_AB0]
  have hM_nat : 5 * (D.A₀.card + D.B₀.card + D.C₀.card) < 6 * k := by
    rw [← hU0_card]; exact halpha U₀ hU0_ind
  -- Cardinalities of Below, Above, R_i:
  have hA_tot : D.BelowA.card + 2 * D.A₀.card + D.AboveA.card = k := by
    have h1 := D.hA_part; have hKA : (K ∩ T.A).card = 2 * D.A₀.card := by
      rw [← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; omega
    have h2 : (D.BelowA ∪ (K ∩ T.A) ∪ D.AboveA).card = D.BelowA.card + (K ∩ T.A).card + D.AboveA.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hA_disj2, D.hA_disj3⟩),
          Finset.card_union_of_disjoint D.hA_disj1]
    rw [h1, T.hcardA] at h2; omega
  have hB_tot : D.BelowB.card + 2 * D.B₀.card + D.AboveB.card = k := by
    have h1 := D.hB_part; have hKB : (K ∩ T.B).card = 2 * D.B₀.card := by
      rw [← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; omega
    have h2 : (D.BelowB ∪ (K ∩ T.B) ∪ D.AboveB).card = D.BelowB.card + (K ∩ T.B).card + D.AboveB.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hB_disj2, D.hB_disj3⟩),
          Finset.card_union_of_disjoint D.hB_disj1]
    rw [h1, T.hcardB] at h2; omega
  have hC_tot : D.BelowC.card + 2 * D.C₀.card + D.AboveC.card = k := by
    have h1 := D.hC_part; have hKC : (K ∩ T.C).card = 2 * D.C₀.card := by
      rw [← D.hC_K, Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; omega
    have h2 : (D.BelowC ∪ (K ∩ T.C) ∪ D.AboveC).card = D.BelowC.card + (K ∩ T.C).card + D.AboveC.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hC_disj2, D.hC_disj3⟩),
          Finset.card_union_of_disjoint D.hC_disj1]
    rw [h1, T.hcardC] at h2; omega
  have hRA_card : RA.card = D.BelowA.card + D.AboveA.card := Finset.card_union_of_disjoint D.hA_disj2
  have hRB_card : RB.card = D.BelowB.card + D.AboveB.card := Finset.card_union_of_disjoint D.hB_disj2
  have hRC_card : RC.card = D.BelowC.card + D.AboveC.card := Finset.card_union_of_disjoint D.hC_disj2
  have hfrac_apply := D.frac_outside_gt hno
  -- Express normalized quantities in ℚ:
  obtain ⟨hRA_U0, hRB_U0, hRC_U0, heAB_n, heBC_n, heCA_n⟩ := D.outside_edge_counts
  set c_q : ℚ := (D.c : ℚ) / (k : ℚ)
  set mA : ℚ := (D.A₀.card : ℚ) / (k : ℚ)
  set mB : ℚ := (D.B₀.card : ℚ) / (k : ℚ)
  set mC : ℚ := (D.C₀.card : ℚ) / (k : ℚ)
  have hmA_le : mA ≤ 1 / 2 := by
    have : 2 * (D.A₀.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 * D.A₀.card ≤ k)
    dsimp [mA]; rw [div_le_iff₀ hk_q]; linarith
  have hmB_le : mB ≤ 1 / 2 := by
    have : 2 * (D.B₀.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 * D.B₀.card ≤ k)
    dsimp [mB]; rw [div_le_iff₀ hk_q]; linarith
  have hmC_le : mC ≤ 1 / 2 := by
    have : 2 * (D.C₀.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 * D.C₀.card ≤ k)
    dsimp [mC]; rw [div_le_iff₀ hk_q]; linarith
  have hAB_q : 18 / 25 ≤ mA + mB := by
    have : 18 * (k : ℚ) ≤ 25 * ((D.A₀.card : ℚ) + (D.B₀.card : ℚ)) := by exact_mod_cast hAB
    dsimp [mA, mB]; rw [← add_div, le_div_iff₀ hk_q]; linarith
  have hBC_q : 18 / 25 ≤ mB + mC := by
    have : 18 * (k : ℚ) ≤ 25 * ((D.B₀.card : ℚ) + (D.C₀.card : ℚ)) := by exact_mod_cast hBC
    dsimp [mB, mC]; rw [← add_div, le_div_iff₀ hk_q]; linarith
  have hCA_q : 18 / 25 ≤ mC + mA := by
    have : 18 * (k : ℚ) ≤ 25 * ((D.C₀.card : ℚ) + (D.A₀.card : ℚ)) := by exact_mod_cast hCA
    dsimp [mC, mA]; rw [← add_div, le_div_iff₀ hk_q]; linarith
  have hM_q : mA + mB + mC < 6 / 5 := by
    have : 5 * ((D.A₀.card : ℚ) + (D.B₀.card : ℚ) + (D.C₀.card : ℚ)) < 6 * (k : ℚ) := by exact_mod_cast hM_nat
    dsimp [mA, mB, mC]; rw [← add_div, ← add_div, div_lt_iff₀ hk_q]; linarith
  -- Exact rational expressions for uA, uB, uC, eAB, eBC, eCA, rA, rB, rC:
  have hAsum_q : (D.BelowA.card : ℚ) + (D.A₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hA_sum
  have hBsum_q : (D.BelowB.card : ℚ) + (D.B₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hB_sum
  have hCsum_q : (D.BelowC.card : ℚ) + (D.C₀.card : ℚ) = (D.c : ℚ) := by exact_mod_cast D.hC_sum
  have hAtot_q : (D.BelowA.card : ℚ) + 2 * (D.A₀.card : ℚ) + (D.AboveA.card : ℚ) = (k : ℚ) := by exact_mod_cast hA_tot
  have hBtot_q : (D.BelowB.card : ℚ) + 2 * (D.B₀.card : ℚ) + (D.AboveB.card : ℚ) = (k : ℚ) := by exact_mod_cast hB_tot
  have hCtot_q : (D.BelowC.card : ℚ) + 2 * (D.C₀.card : ℚ) + (D.AboveC.card : ℚ) = (k : ℚ) := by exact_mod_cast hC_tot
  have huA_eq : (T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2 = (c_q - mA) * mC + (1 - c_q - mA) * mB := by
    rw [hRA_U0]; push_cast
    have h1 : (D.BelowA.card : ℚ) = (D.c : ℚ) - (D.A₀.card : ℚ) := by linarith only [hAsum_q]
    have h2 : (D.AboveA.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.A₀.card : ℚ) := by linarith only [hAsum_q, hAtot_q]
    rw [h1, h2]; dsimp [c_q, mA, mB, mC]; field_simp [hk_q.ne']
  have huB_eq : (T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2 = (c_q - mB) * mA + (1 - c_q - mB) * mC := by
    rw [hRB_U0]; push_cast
    have h1 : (D.BelowB.card : ℚ) = (D.c : ℚ) - (D.B₀.card : ℚ) := by linarith only [hBsum_q]
    have h2 : (D.AboveB.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.B₀.card : ℚ) := by linarith only [hBsum_q, hBtot_q]
    rw [h1, h2]; dsimp [c_q, mA, mB, mC]; field_simp [hk_q.ne']
  have huC_eq : (T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2 = (c_q - mC) * mB + (1 - c_q - mC) * mA := by
    rw [hRC_U0]; push_cast
    have h1 : (D.BelowC.card : ℚ) = (D.c : ℚ) - (D.C₀.card : ℚ) := by linarith only [hCsum_q]
    have h2 : (D.AboveC.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.C₀.card : ℚ) := by linarith only [hCsum_q, hCtot_q]
    rw [h1, h2]; dsimp [c_q, mA, mB, mC]; field_simp [hk_q.ne']
  have heAB_eq : (T.crossEdges RA RB : ℚ) / (k : ℚ) ^ 2 =
      1 / 2 - 2 * mA * mB - 2 * mA * (c_q - mB) - 2 * mB * (1 - c_q - mA) := by
    have hq : 2 * (T.crossEdges RA RB : ℚ) + 4 * (D.A₀.card : ℚ) * (D.B₀.card : ℚ) +
        4 * (D.A₀.card : ℚ) * (D.BelowB.card : ℚ) + 4 * (D.B₀.card : ℚ) * (D.AboveA.card : ℚ) = (k : ℚ) ^ 2 := by
      exact_mod_cast heAB_n
    have h1 : (D.BelowB.card : ℚ) = (D.c : ℚ) - (D.B₀.card : ℚ) := by linarith only [hBsum_q]
    have h2 : (D.AboveA.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.A₀.card : ℚ) := by linarith only [hAsum_q, hAtot_q]
    rw [h1, h2] at hq
    have hsolve : (T.crossEdges RA RB : ℚ) = ((k : ℚ) ^ 2 - 4 * (D.A₀.card : ℚ) * (D.B₀.card : ℚ) -
        4 * (D.A₀.card : ℚ) * ((D.c : ℚ) - (D.B₀.card : ℚ)) -
        4 * (D.B₀.card : ℚ) * ((k : ℚ) - (D.c : ℚ) - (D.A₀.card : ℚ))) / 2 := by linarith only [hq]
    rw [hsolve]; dsimp [c_q, mA, mB]; field_simp [hk_q.ne']; ring
  have heBC_eq : (T.crossEdges RB RC : ℚ) / (k : ℚ) ^ 2 =
      1 / 2 - 2 * mB * mC - 2 * mB * (c_q - mC) - 2 * mC * (1 - c_q - mB) := by
    have hq : 2 * (T.crossEdges RB RC : ℚ) + 4 * (D.B₀.card : ℚ) * (D.C₀.card : ℚ) +
        4 * (D.B₀.card : ℚ) * (D.BelowC.card : ℚ) + 4 * (D.C₀.card : ℚ) * (D.AboveB.card : ℚ) = (k : ℚ) ^ 2 := by
      exact_mod_cast heBC_n
    have h1 : (D.BelowC.card : ℚ) = (D.c : ℚ) - (D.C₀.card : ℚ) := by linarith only [hCsum_q]
    have h2 : (D.AboveB.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.B₀.card : ℚ) := by linarith only [hBsum_q, hBtot_q]
    rw [h1, h2] at hq
    have hsolve : (T.crossEdges RB RC : ℚ) = ((k : ℚ) ^ 2 - 4 * (D.B₀.card : ℚ) * (D.C₀.card : ℚ) -
        4 * (D.B₀.card : ℚ) * ((D.c : ℚ) - (D.C₀.card : ℚ)) -
        4 * (D.C₀.card : ℚ) * ((k : ℚ) - (D.c : ℚ) - (D.B₀.card : ℚ))) / 2 := by linarith only [hq]
    rw [hsolve]; dsimp [c_q, mB, mC]; field_simp [hk_q.ne']; ring
  have heCA_eq : (T.crossEdges RC RA : ℚ) / (k : ℚ) ^ 2 =
      1 / 2 - 2 * mC * mA - 2 * mC * (c_q - mA) - 2 * mA * (1 - c_q - mC) := by
    have hq : 2 * (T.crossEdges RC RA : ℚ) + 4 * (D.C₀.card : ℚ) * (D.A₀.card : ℚ) +
        4 * (D.C₀.card : ℚ) * (D.BelowA.card : ℚ) + 4 * (D.A₀.card : ℚ) * (D.AboveC.card : ℚ) = (k : ℚ) ^ 2 := by
      exact_mod_cast heCA_n
    have h1 : (D.BelowA.card : ℚ) = (D.c : ℚ) - (D.A₀.card : ℚ) := by linarith only [hAsum_q]
    have h2 : (D.AboveC.card : ℚ) = (k : ℚ) - (D.c : ℚ) - (D.C₀.card : ℚ) := by linarith only [hCsum_q, hCtot_q]
    rw [h1, h2] at hq
    have hsolve : (T.crossEdges RC RA : ℚ) = ((k : ℚ) ^ 2 - 4 * (D.C₀.card : ℚ) * (D.A₀.card : ℚ) -
        4 * (D.C₀.card : ℚ) * ((D.c : ℚ) - (D.A₀.card : ℚ)) -
        4 * (D.A₀.card : ℚ) * ((k : ℚ) - (D.c : ℚ) - (D.C₀.card : ℚ))) / 2 := by linarith only [hq]
    rw [hsolve]; dsimp [c_q, mC, mA]; field_simp [hk_q.ne']; ring
  -- Subcase 2a: Uniform weight 1/2 on RA ∪ RB ∪ RC kills any point with m_i + m_j - m_k ≥ 1/2!
  have hQhalf : (9 : ℚ) / 50 < 3 / 8 - (mA * mB + mB * mC + mC * mA) / 2 := by
    have hsum_half : (U₀.card : ℚ) + (1 / 2) * (RA.card : ℚ) + (1 / 2) * (RB.card : ℚ) +
        (1 / 2) * (RC.card : ℚ) = 3 * (k : ℚ) / 2 := by
      rw [hU0_card, hRA_card, hRB_card, hRC_card]; push_cast
      linarith only [hAtot_q, hBtot_q, hCtot_q]
    have h1 := hfrac_apply (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsum_half
    have h2 : (9 : ℚ) / 50 <
        (1 / 2) * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
        (1 / 2) * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) +
        (1 / 2) * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) +
        (1 / 4) * ((T.crossEdges RA RB : ℚ) / (k : ℚ) ^ 2) +
        (1 / 4) * ((T.crossEdges RB RC : ℚ) / (k : ℚ) ^ 2) +
        (1 / 4) * ((T.crossEdges RC RA : ℚ) / (k : ℚ) ^ 2) := by
      have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
      have hdiv := div_lt_div_of_pos_right h1 hk2_pos
      have hl : (9 : ℚ) / 50 * (k : ℚ) ^ 2 / (k : ℚ) ^ 2 = 9 / 50 := by field_simp [hk_q.ne']
      have hr : (1 / 2 * (T.crossEdges RA U₀ : ℚ) + 1 / 2 * (T.crossEdges RB U₀ : ℚ) +
          1 / 2 * (T.crossEdges RC U₀ : ℚ) + 1 / 2 * (1 / 2) * (T.crossEdges RA RB : ℚ) +
          1 / 2 * (1 / 2) * (T.crossEdges RB RC : ℚ) + 1 / 2 * (1 / 2) * (T.crossEdges RC RA : ℚ)) / (k : ℚ) ^ 2 =
          1 / 2 * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
          1 / 2 * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) +
          1 / 2 * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) +
          1 / 4 * ((T.crossEdges RA RB : ℚ) / (k : ℚ) ^ 2) +
          1 / 4 * ((T.crossEdges RB RC : ℚ) / (k : ℚ) ^ 2) +
          1 / 4 * ((T.crossEdges RC RA : ℚ) / (k : ℚ) ^ 2) := by ring
      linarith only [hdiv, hl, hr]
    rw [huA_eq, huB_eq, huC_eq, heAB_eq, heBC_eq, heCA_eq] at h2
    linarith only [h2]
  have hS_lt : mA * mB + mB * mC + mC * mA < 39 / 100 := by linarith only [hQhalf]
  -- Helper: if x + y - z ≥ 1/2 with x, y ≤ 1/2 and x+z, y+z ≥ 18/25, then xy + yz + zx ≥ 39/100!
  have hno_dom : ∀ x y z : ℚ, x ≤ 1 / 2 → y ≤ 1 / 2 → 18 / 25 ≤ x + z → 18 / 25 ≤ y + z →
      x * y + y * z + z * x < 39 / 100 → x + y - z < 1 / 2 := by
    intro x y z hx hy hxz hyz hS
    by_contra hge; push Not at hge
    have hxy : (1 / 2 - x) * (1 / 2 - y) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    set u := x + y
    have hu_lo : 61 / 75 ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ 1 := by dsimp [u]; linarith
    have hz_lo : 18 / 25 - u / 2 ≤ z := by dsimp [u]; linarith
    have hu_pos : 0 ≤ u := by linarith
    have hquad : (1 - u) * (u - 61 / 75) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have hS_lb : u / 2 - 1 / 4 + u * (18 / 25 - u / 2) ≤ x * y + y * z + z * x := by
      have : x * y + y * z + z * x = x * y + u * z := by dsimp [u]; ring
      nlinarith only [this, hxy, hz_lo, hu_pos]
    nlinarith only [hS, hS_lb, hquad, hu_lo]
  have hdom_C : mA + mB - mC < 1 / 2 := hno_dom mA mB mC hmA_le hmB_le (by linarith only [hCA_q]) hBC_q hS_lt
  have hdom_A : mB + mC - mA < 1 / 2 := hno_dom mB mC mA hmB_le hmC_le (by linarith only [hAB_q]) hCA_q (by linarith only [hS_lt])
  have hdom_B : mC + mA - mB < 1 / 2 := hno_dom mC mA mB hmC_le hmA_le (by linarith only [hBC_q]) hAB_q (by linarith only [hS_lt])
  -- Subcase 2b: All three 2-block weights p_i = need / (r_j + r_k) lie in (0, 1)!
  set rA : ℚ := 1 - 2 * mA
  set rB : ℚ := 1 - 2 * mB
  set rC : ℚ := 1 - 2 * mC
  set need : ℚ := 3 / 2 - (mA + mB + mC)
  have hneed_pos : 0 < need := by dsimp [need]; linarith only [hM_q]
  have hrAB_gt : need < rA + rB := by dsimp [need, rA, rB]; linarith only [hdom_C]
  have hrBC_gt : need < rB + rC := by dsimp [need, rB, rC]; linarith only [hdom_A]
  have hrCA_gt : need < rC + rA := by dsimp [need, rC, rA]; linarith only [hdom_B]
  have hRA_q : (RA.card : ℚ) = rA * (k : ℚ) := by
    rw [hRA_card]; push_cast; dsimp [rA, mA]; field_simp [hk_q.ne']; linarith only [hAtot_q]
  have hRB_q : (RB.card : ℚ) = rB * (k : ℚ) := by
    rw [hRB_card]; push_cast; dsimp [rB, mB]; field_simp [hk_q.ne']; linarith only [hBtot_q]
  have hRC_q : (RC.card : ℚ) = rC * (k : ℚ) := by
    rw [hRC_card]; push_cast; dsimp [rC, mC]; field_simp [hk_q.ne']; linarith only [hCtot_q]
  have hU0_q : (U₀.card : ℚ) = (mA + mB + mC) * (k : ℚ) := by
    rw [hU0_card]; push_cast; dsimp [mA, mB, mC]; field_simp [hk_q.ne']
  -- Apply hfrac_apply to (p3, p3, 0), (0, p1, p1), (p2, 0, p2):
  have hQ_AB : 9 / 50 * (rA + rB) ^ 2 <
      need * (rA + rB) * (((c_q - mA) * mC + (1 - c_q - mA) * mB) + ((c_q - mB) * mA + (1 - c_q - mB) * mC)) +
      need ^ 2 * (1 / 2 - 2 * mA * mB - 2 * mA * (c_q - mB) - 2 * mB * (1 - c_q - mA)) := by
    set p3 := need / (rA + rB)
    have hr_pos : 0 < rA + rB := by linarith only [hneed_pos, hrAB_gt]
    have hp_nn : 0 ≤ p3 := div_nonneg (le_of_lt hneed_pos) (le_of_lt hr_pos)
    have hp_le : p3 ≤ 1 := (div_le_one hr_pos).mpr (le_of_lt hrAB_gt)
    have hsum3 : (U₀.card : ℚ) + p3 * (RA.card : ℚ) + p3 * (RB.card : ℚ) + 0 * (RC.card : ℚ) = 3 * (k : ℚ) / 2 := by
      rw [hU0_q, hRA_q, hRB_q]; dsimp [p3, need]; field_simp [hr_pos.ne']; ring
    have h1 := hfrac_apply p3 p3 0 hp_nn hp_le hp_nn hp_le (le_refl 0) (by norm_num) hsum3
    have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
    have hdiv := div_lt_div_of_pos_right h1 hk2_pos
    have h2 : 9 / 50 < p3 * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
        p3 * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) + p3 * p3 * ((T.crossEdges RA RB : ℚ) / (k : ℚ) ^ 2) := by
      have hl : 9 / 50 * (k : ℚ) ^ 2 / (k : ℚ) ^ 2 = 9 / 50 := by field_simp [hk_q.ne']
      have hr : (p3 * (T.crossEdges RA U₀ : ℚ) + p3 * (T.crossEdges RB U₀ : ℚ) +
          0 * (T.crossEdges RC U₀ : ℚ) + p3 * p3 * (T.crossEdges RA RB : ℚ) +
          p3 * 0 * (T.crossEdges RB RC : ℚ) + 0 * p3 * (T.crossEdges RC RA : ℚ)) / (k : ℚ) ^ 2 =
          p3 * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
          p3 * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) +
          p3 * p3 * ((T.crossEdges RA RB : ℚ) / (k : ℚ) ^ 2) := by ring
      linarith only [hdiv, hl, hr]
    rw [huA_eq, huB_eq, heAB_eq] at h2
    have hmul := mul_lt_mul_of_pos_right h2 (show (0 : ℚ) < (rA + rB) ^ 2 by positivity)
    have hsimp : (p3 * ((c_q - mA) * mC + (1 - c_q - mA) * mB) +
        p3 * ((c_q - mB) * mA + (1 - c_q - mB) * mC) +
        p3 * p3 * (1 / 2 - 2 * mA * mB - 2 * mA * (c_q - mB) - 2 * mB * (1 - c_q - mA))) * (rA + rB) ^ 2 =
        need * (rA + rB) * (((c_q - mA) * mC + (1 - c_q - mA) * mB) + ((c_q - mB) * mA + (1 - c_q - mB) * mC)) +
        need ^ 2 * (1 / 2 - 2 * mA * mB - 2 * mA * (c_q - mB) - 2 * mB * (1 - c_q - mA)) := by
      dsimp [p3]; field_simp [hr_pos.ne']
    linarith only [hmul, hsimp]
  have hQ_BC : 9 / 50 * (rB + rC) ^ 2 <
      need * (rB + rC) * (((c_q - mB) * mA + (1 - c_q - mB) * mC) + ((c_q - mC) * mB + (1 - c_q - mC) * mA)) +
      need ^ 2 * (1 / 2 - 2 * mB * mC - 2 * mB * (c_q - mC) - 2 * mC * (1 - c_q - mB)) := by
    set p1 := need / (rB + rC)
    have hr_pos : 0 < rB + rC := by linarith only [hneed_pos, hrBC_gt]
    have hp_nn : 0 ≤ p1 := div_nonneg (le_of_lt hneed_pos) (le_of_lt hr_pos)
    have hp_le : p1 ≤ 1 := (div_le_one hr_pos).mpr (le_of_lt hrBC_gt)
    have hsum1 : (U₀.card : ℚ) + 0 * (RA.card : ℚ) + p1 * (RB.card : ℚ) + p1 * (RC.card : ℚ) = 3 * (k : ℚ) / 2 := by
      rw [hU0_q, hRB_q, hRC_q]; dsimp [p1, need]; field_simp [hr_pos.ne']; ring
    have h1 := hfrac_apply 0 p1 p1 (le_refl 0) (by norm_num) hp_nn hp_le hp_nn hp_le hsum1
    have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
    have hdiv := div_lt_div_of_pos_right h1 hk2_pos
    have h2 : 9 / 50 < p1 * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) +
        p1 * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) + p1 * p1 * ((T.crossEdges RB RC : ℚ) / (k : ℚ) ^ 2) := by
      have hl : 9 / 50 * (k : ℚ) ^ 2 / (k : ℚ) ^ 2 = 9 / 50 := by field_simp [hk_q.ne']
      have hr : (0 * (T.crossEdges RA U₀ : ℚ) + p1 * (T.crossEdges RB U₀ : ℚ) +
          p1 * (T.crossEdges RC U₀ : ℚ) + 0 * p1 * (T.crossEdges RA RB : ℚ) +
          p1 * p1 * (T.crossEdges RB RC : ℚ) + p1 * 0 * (T.crossEdges RC RA : ℚ)) / (k : ℚ) ^ 2 =
          p1 * ((T.crossEdges RB U₀ : ℚ) / (k : ℚ) ^ 2) +
          p1 * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) +
          p1 * p1 * ((T.crossEdges RB RC : ℚ) / (k : ℚ) ^ 2) := by ring
      linarith only [hdiv, hl, hr]
    rw [huB_eq, huC_eq, heBC_eq] at h2
    have hmul := mul_lt_mul_of_pos_right h2 (show (0 : ℚ) < (rB + rC) ^ 2 by positivity)
    have hsimp : (p1 * ((c_q - mB) * mA + (1 - c_q - mB) * mC) +
        p1 * ((c_q - mC) * mB + (1 - c_q - mC) * mA) +
        p1 * p1 * (1 / 2 - 2 * mB * mC - 2 * mB * (c_q - mC) - 2 * mC * (1 - c_q - mB))) * (rB + rC) ^ 2 =
        need * (rB + rC) * (((c_q - mB) * mA + (1 - c_q - mB) * mC) + ((c_q - mC) * mB + (1 - c_q - mC) * mA)) +
        need ^ 2 * (1 / 2 - 2 * mB * mC - 2 * mB * (c_q - mC) - 2 * mC * (1 - c_q - mB)) := by
      dsimp [p1]; field_simp [hr_pos.ne']
    linarith only [hmul, hsimp]
  have hQ_CA : 9 / 50 * (rC + rA) ^ 2 <
      need * (rC + rA) * (((c_q - mC) * mB + (1 - c_q - mC) * mA) + ((c_q - mA) * mC + (1 - c_q - mA) * mB)) +
      need ^ 2 * (1 / 2 - 2 * mC * mA - 2 * mC * (c_q - mA) - 2 * mA * (1 - c_q - mC)) := by
    set p2 := need / (rC + rA)
    have hr_pos : 0 < rC + rA := by linarith only [hneed_pos, hrCA_gt]
    have hp_nn : 0 ≤ p2 := div_nonneg (le_of_lt hneed_pos) (le_of_lt hr_pos)
    have hp_le : p2 ≤ 1 := (div_le_one hr_pos).mpr (le_of_lt hrCA_gt)
    have hsum2 : (U₀.card : ℚ) + p2 * (RA.card : ℚ) + 0 * (RB.card : ℚ) + p2 * (RC.card : ℚ) = 3 * (k : ℚ) / 2 := by
      rw [hU0_q, hRA_q, hRC_q]; dsimp [p2, need]; field_simp [hr_pos.ne']; ring
    have h1 := hfrac_apply p2 0 p2 hp_nn hp_le (le_refl 0) (by norm_num) hp_nn hp_le hsum2
    have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
    have hdiv := div_lt_div_of_pos_right h1 hk2_pos
    have h2 : 9 / 50 < p2 * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
        p2 * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) + p2 * p2 * ((T.crossEdges RC RA : ℚ) / (k : ℚ) ^ 2) := by
      have hl : 9 / 50 * (k : ℚ) ^ 2 / (k : ℚ) ^ 2 = 9 / 50 := by field_simp [hk_q.ne']
      have hr : (p2 * (T.crossEdges RA U₀ : ℚ) + 0 * (T.crossEdges RB U₀ : ℚ) +
          p2 * (T.crossEdges RC U₀ : ℚ) + p2 * 0 * (T.crossEdges RA RB : ℚ) +
          0 * p2 * (T.crossEdges RB RC : ℚ) + p2 * p2 * (T.crossEdges RC RA : ℚ)) / (k : ℚ) ^ 2 =
          p2 * ((T.crossEdges RA U₀ : ℚ) / (k : ℚ) ^ 2) +
          p2 * ((T.crossEdges RC U₀ : ℚ) / (k : ℚ) ^ 2) +
          p2 * p2 * ((T.crossEdges RC RA : ℚ) / (k : ℚ) ^ 2) := by ring
      linarith only [hdiv, hl, hr]
    rw [huA_eq, huC_eq, heCA_eq] at h2
    have hmul := mul_lt_mul_of_pos_right h2 (show (0 : ℚ) < (rC + rA) ^ 2 by positivity)
    have hsimp : (p2 * ((c_q - mA) * mC + (1 - c_q - mA) * mB) +
        p2 * ((c_q - mC) * mB + (1 - c_q - mC) * mA) +
        p2 * p2 * (1 / 2 - 2 * mC * mA - 2 * mC * (c_q - mA) - 2 * mA * (1 - c_q - mC))) * (rC + rA) ^ 2 =
        need * (rC + rA) * (((c_q - mC) * mB + (1 - c_q - mC) * mA) + ((c_q - mA) * mC + (1 - c_q - mA) * mB)) +
        need ^ 2 * (1 / 2 - 2 * mC * mA - 2 * mC * (c_q - mA) - 2 * mA * (1 - c_q - mC)) := by
      dsimp [p2]; field_simp [hr_pos.ne']; ring
    linarith only [hmul, hsimp]
  have hcert := jumping_scc_case2 c_q mA mB mC hAB_q hBC_q hCA_q hM_q
  dsimp only [rA, rB, rC, need] at hQ_AB hQ_BC hQ_CA
  dsimp only at hcert
  linarith only [hQ_AB, hQ_BC, hQ_CA, hcert]

/-
## Part 5: `SCCDecomp` Symmetries (`rot`, `rev`) & Main Theorem `balanced_tripartite_sparse_half`
-/

private lemma BalTri.fwdDeg_rot (T : BalTri G k) (u : V) : T.rot.fwdDeg u = T.fwdDeg u := by
  rcases T.mem_tri u with huA | huB | huC
  · rw [T.rot.fwdDeg_C huA, T.fwdDeg_A huA]; rfl
  · rw [T.rot.fwdDeg_A huB, T.fwdDeg_B huB]; rfl
  · rw [T.rot.fwdDeg_B huC, T.fwdDeg_C huC]; rfl

private lemma BalTri.fwdDeg_rev (T : BalTri G k) (u : V) : T.rev.fwdDeg u = k - T.fwdDeg u := by
  have hsum := T.fwdDeg_add_bwdDeg u
  have hbwd : T.rev.fwdDeg u = T.bwdDeg u := by
    rcases T.mem_tri u with huA | huB | huC
    · rw [T.rev.fwdDeg_A huA, T.bwdDeg_A huA]; rfl
    · rw [T.rev.fwdDeg_C huB, T.bwdDeg_B huB]; rfl
    · rw [T.rev.fwdDeg_B huC, T.bwdDeg_C huC]; rfl
  omega

/-- Cyclic rotation of an `SCCDecomp` from `T` to `T.rot`. -/
private def SCCDecomp.rot {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K) : SCCDecomp T.rot K where
  c := D.c
  hc_pos := D.hc_pos
  hc_lt := D.hc_lt
  hconst := fun u hu => by rw [T.fwdDeg_rot]; exact D.hconst u hu
  A₀ := D.B₀
  A₁ := D.B₁
  B₀ := D.C₀
  B₁ := D.C₁
  C₀ := D.A₀
  C₁ := D.A₁
  BelowA := D.BelowB
  AboveA := D.AboveB
  BelowB := D.BelowC
  AboveB := D.AboveC
  BelowC := D.BelowA
  AboveC := D.AboveA
  hA_K := D.hB_K
  hA_K_disj := D.hB_K_disj
  hB_K := D.hC_K
  hB_K_disj := D.hC_K_disj
  hC_K := D.hA_K
  hC_K_disj := D.hA_K_disj
  hA_part := D.hB_part
  hA_disj1 := D.hB_disj1
  hA_disj2 := D.hB_disj2
  hA_disj3 := D.hB_disj3
  hB_part := D.hC_part
  hB_disj1 := D.hC_disj1
  hB_disj2 := D.hC_disj2
  hB_disj3 := D.hC_disj3
  hC_part := D.hA_part
  hC_disj1 := D.hA_disj1
  hC_disj2 := D.hA_disj2
  hC_disj3 := D.hA_disj3
  hAB_00 := D.hBC_00
  hAB_11 := D.hBC_11
  hAB_01 := D.hBC_01
  hAB_10 := D.hBC_10
  hBC_00 := D.hCA_00
  hBC_11 := D.hCA_11
  hBC_01 := D.hCA_01
  hBC_10 := D.hCA_10
  hCA_00 := D.hAB_00
  hCA_11 := D.hAB_11
  hCA_01 := D.hAB_01
  hCA_10 := D.hAB_10
  hBelowA_KC := D.hBelowB_KA
  hBelowA_KB := D.hBelowB_KC
  hAboveA_KB := D.hAboveB_KC
  hAboveA_KC := D.hAboveB_KA
  hBelowB_KA := D.hBelowC_KB
  hBelowB_KC := D.hBelowC_KA
  hAboveB_KC := D.hAboveC_KA
  hAboveB_KA := D.hAboveC_KB
  hBelowC_KB := D.hBelowA_KC
  hBelowC_KA := D.hBelowA_KB
  hAboveC_KA := D.hAboveA_KB
  hAboveC_KB := D.hAboveA_KC
  hBelowA_AboveB := D.hBelowB_AboveC
  hBelowB_AboveC := D.hBelowC_AboveA
  hBelowC_AboveA := D.hBelowA_AboveB
  hBelowA_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hBelowB_deg u hu
  hBelowB_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hBelowC_deg u hu
  hBelowC_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hBelowA_deg u hu
  hAboveA_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hAboveB_deg u hu
  hAboveB_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hAboveC_deg u hu
  hAboveC_deg := fun u hu => by rw [T.fwdDeg_rot]; exact D.hAboveA_deg u hu
  hA_eq := D.hB_eq
  hB_eq := D.hC_eq
  hC_eq := D.hA_eq
  hA_sum := D.hB_sum
  hB_sum := D.hC_sum
  hC_sum := D.hA_sum
  hA_pos := D.hB_pos
  hB_pos := D.hC_pos
  hC_pos := D.hA_pos

/-- Orientation reversal of an `SCCDecomp` from `T` to `T.rev`. -/
private def SCCDecomp.rev {T : BalTri G k} {K : Finset V} (D : SCCDecomp T K) : SCCDecomp T.rev K where
  c := k - D.c
  hc_pos := by have := D.hc_lt; omega
  hc_lt := by have := D.hc_pos; have := D.hc_lt; omega
  hconst := fun u hu => by rw [T.fwdDeg_rev, D.hconst u hu]
  A₀ := D.A₀
  A₁ := D.A₁
  B₀ := D.C₀
  B₁ := D.C₁
  C₀ := D.B₀
  C₁ := D.B₁
  BelowA := D.AboveA
  AboveA := D.BelowA
  BelowB := D.AboveC
  AboveB := D.BelowC
  BelowC := D.AboveB
  AboveC := D.BelowB
  hA_K := D.hA_K
  hA_K_disj := D.hA_K_disj
  hB_K := D.hC_K
  hB_K_disj := D.hC_K_disj
  hC_K := D.hB_K
  hC_K_disj := D.hB_K_disj
  hA_part := by
    calc D.AboveA ∪ (K ∩ T.A) ∪ D.BelowA = D.BelowA ∪ (K ∩ T.A) ∪ D.AboveA := by ext x; simp only [Finset.mem_union]; tauto
      _ = T.A := D.hA_part
  hA_disj1 := D.hA_disj3.symm
  hA_disj2 := D.hA_disj2.symm
  hA_disj3 := D.hA_disj1.symm
  hB_part := by
    calc D.AboveC ∪ (K ∩ T.C) ∪ D.BelowC = D.BelowC ∪ (K ∩ T.C) ∪ D.AboveC := by ext x; simp only [Finset.mem_union]; tauto
      _ = T.C := D.hC_part
  hB_disj1 := D.hC_disj3.symm
  hB_disj2 := D.hC_disj2.symm
  hB_disj3 := D.hC_disj1.symm
  hC_part := by
    calc D.AboveB ∪ (K ∩ T.B) ∪ D.BelowB = D.BelowB ∪ (K ∩ T.B) ∪ D.AboveB := by ext x; simp only [Finset.mem_union]; tauto
      _ = T.B := D.hB_part
  hC_disj1 := D.hB_disj3.symm
  hC_disj2 := D.hB_disj2.symm
  hC_disj3 := D.hB_disj1.symm
  hAB_00 := fun a ha z hz hadj => D.hCA_00 z hz a ha hadj.symm
  hAB_11 := fun a ha z hz hadj => D.hCA_11 z hz a ha hadj.symm
  hAB_01 := fun a ha z hz => (D.hCA_10 z hz a ha).symm
  hAB_10 := fun a ha z hz => (D.hCA_01 z hz a ha).symm
  hBC_00 := fun z hz b hb hadj => D.hBC_00 b hb z hz hadj.symm
  hBC_11 := fun z hz b hb hadj => D.hBC_11 b hb z hz hadj.symm
  hBC_01 := fun z hz b hb => (D.hBC_10 b hb z hz).symm
  hBC_10 := fun z hz b hb => (D.hBC_01 b hb z hz).symm
  hCA_00 := fun b hb a ha hadj => D.hAB_00 a ha b hb hadj.symm
  hCA_11 := fun b hb a ha hadj => D.hAB_11 a ha b hb hadj.symm
  hCA_01 := fun b hb a ha => (D.hAB_10 a ha b hb).symm
  hCA_10 := fun b hb a ha => (D.hAB_01 a ha b hb).symm
  hBelowA_KC := fun a ha b hb => (D.hAboveA_KB a ha b hb).symm
  hBelowA_KB := fun a ha z hz hadj => D.hAboveA_KC a ha z hz hadj.symm
  hAboveA_KB := fun a ha z hz => (D.hBelowA_KC a ha z hz).symm
  hAboveA_KC := fun a ha b hb hadj => D.hBelowA_KB a ha b hb hadj.symm
  hBelowB_KA := fun z hz a ha => (D.hAboveC_KA z hz a ha).symm
  hBelowB_KC := fun z hz b hb hadj => D.hAboveC_KB z hz b hb hadj.symm
  hAboveB_KC := fun z hz b hb => (D.hBelowC_KB z hz b hb).symm
  hAboveB_KA := fun z hz a ha hadj => D.hBelowC_KA z hz a ha hadj.symm
  hBelowC_KB := fun b hb z hz => (D.hAboveB_KC b hb z hz).symm
  hBelowC_KA := fun b hb a ha hadj => D.hAboveB_KA b hb a ha hadj.symm
  hAboveC_KA := fun b hb a ha => (D.hBelowB_KA b hb a ha).symm
  hAboveC_KB := fun b hb z hz hadj => D.hBelowB_KC b hb z hz hadj.symm
  hBelowA_AboveB := fun a ha z hz hadj => D.hBelowC_AboveA z hz a ha hadj.symm
  hBelowB_AboveC := fun z hz b hb hadj => D.hBelowB_AboveC b hb z hz hadj.symm
  hBelowC_AboveA := fun b hb a ha hadj => D.hBelowA_AboveB a ha b hb hadj.symm
  hBelowA_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hAboveA_deg u hu; omega
  hBelowB_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hAboveC_deg u hu; omega
  hBelowC_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hAboveB_deg u hu; omega
  hAboveA_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hBelowA_deg u hu; omega
  hAboveB_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hBelowC_deg u hu; omega
  hAboveC_deg := fun u hu => by rw [T.fwdDeg_rev]; have := D.hBelowB_deg u hu; omega
  hA_eq := D.hA_eq
  hB_eq := D.hC_eq
  hC_eq := D.hB_eq
  hA_sum := by
    have hKA : (K ∩ T.A).card = 2 * D.A₀.card := by
      rw [← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; omega
    have htot : D.BelowA.card + (K ∩ T.A).card + D.AboveA.card = k := by
      rw [← Finset.card_union_of_disjoint D.hA_disj1,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hA_disj2, D.hA_disj3⟩),
          D.hA_part, T.hcardA]
    have := D.hA_sum; omega
  hB_sum := by
    have hKC : (K ∩ T.C).card = 2 * D.C₀.card := by
      rw [← D.hC_K, Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; omega
    have htot : D.BelowC.card + (K ∩ T.C).card + D.AboveC.card = k := by
      rw [← Finset.card_union_of_disjoint D.hC_disj1,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hC_disj2, D.hC_disj3⟩),
          D.hC_part, T.hcardC]
    have := D.hC_sum; omega
  hC_sum := by
    have hKB : (K ∩ T.B).card = 2 * D.B₀.card := by
      rw [← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; omega
    have htot : D.BelowB.card + (K ∩ T.B).card + D.AboveB.card = k := by
      rw [← Finset.card_union_of_disjoint D.hB_disj1,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨D.hB_disj2, D.hB_disj3⟩),
          D.hB_part, T.hcardB]
    have := D.hB_sum; omega
  hA_pos := D.hA_pos
  hB_pos := D.hC_pos
  hC_pos := D.hB_pos

/-- **Main Theorem (Balanced `k = n/3` Regular Tripartite Boundary — Zero Interval Boxes!):**
    Every triangle-free `k`-regular balanced tripartite graph on `n = 3k` vertices (`k` even, `k > 0`)
    with `5 * α(G) < 6 * k` (i.e. `5 * α(G) < 2 * n`) contains an induced half `S` of size `3k / 2`
    with at most `(3k)^2 / 50` edges. -/
private theorem balanced_tripartite_sparse_half (T : BalTri G k)
    (halpha : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k) :
    ∃ S : Finset V, 2 * S.card = 3 * k ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ (3 * k) ^ 2 := by
  by_contra hno
  push Not at hno
  obtain ⟨P, K, hdisj, hP_dc, hPK_dc, hP_cnt, hPK_cnt, hK_ne, hK_scc, hK_closed⟩ :=
    T.exists_crossing_scc
  have hrot_dc : ∀ (T' : BalTri G k) (Q : Finset V), T'.DownwardClosed Q → T'.rot.DownwardClosed Q := by
    intro T' Q hQ u hu v hedge
    apply hQ u hu v
    rcases hedge with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
  -- Split on whether K is a singleton or a non-trivial SCC:
  by_cases hK1 : K.card = 1
  · -- Singleton crossing vertex K = {v}:
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hK1
    subst hv_eq
    have hv_notP : v ∉ P := Finset.disjoint_right.mp hdisj (Finset.mem_singleton_self v)
    obtain ⟨h, hk_eq⟩ := T.hk_even
    -- Helper: if v ∈ T'.C, then (P ∪ {v}) hits exact k/2 in T'.C and straddles k/2 in T'.A, T'.B!
    have hsing : ∀ (T' : BalTri G k), T'.DownwardClosed (P ∪ {v}) →
        T'.geHalfCount P ≤ 1 → 2 ≤ T'.geHalfCount (P ∪ {v}) → v ∈ T'.C → False := by
      intro T' hQ_dc hP1 hQ2 hvC
      have hQA : (P ∪ {v}) ∩ T'.A = P ∩ T'.A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP | rfl, hxA⟩
          · exact ⟨hxP, hxA⟩
          · exact False.elim ((Finset.disjoint_left.mp T'.hCA hvC) hxA)
        · rintro ⟨hxP, hxA⟩; exact ⟨Or.inl hxP, hxA⟩
      have hQB : (P ∪ {v}) ∩ T'.B = P ∩ T'.B := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP | rfl, hxB⟩
          · exact ⟨hxP, hxB⟩
          · exact False.elim ((Finset.disjoint_right.mp T'.hBC hvC) hxB)
        · rintro ⟨hxP, hxB⟩; exact ⟨Or.inl hxP, hxB⟩
      have hQC_card : ((P ∪ {v}) ∩ T'.C).card = (P ∩ T'.C).card + 1 := by
        have heq : (P ∪ {v}) ∩ T'.C = insert v (P ∩ T'.C) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro ⟨hxP | rfl, hxC⟩
            · exact Or.inr ⟨hxP, hxC⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hxP, hxC⟩)
            · exact ⟨Or.inr rfl, hvC⟩
            · exact ⟨Or.inl hxP, hxC⟩
        rw [heq, Finset.card_insert_of_notMem (fun hm => hv_notP (Finset.mem_inter.mp hm).1)]
      dsimp only [BalTri.geHalfCount] at hP1 hQ2
      rw [hQA, hQB, hQC_card] at hQ2
      have hC_flip : ¬ (k ≤ 2 * (P ∩ T'.C).card) ∧ k ≤ 2 * ((P ∩ T'.C).card + 1) := by
        by_cases hA : k ≤ 2 * (P ∩ T'.A).card <;> by_cases hB : k ≤ 2 * (P ∩ T'.B).card <;>
        by_cases hC1 : k ≤ 2 * (P ∩ T'.C).card <;> by_cases hC2 : k ≤ 2 * ((P ∩ T'.C).card + 1) <;>
        simp only [hA, hB, hC1, hC2, ↓reduceIte] at hP1 hQ2 <;> omega
      have hC_exact : 2 * ((P ∪ {v}) ∩ T'.C).card = k := by rw [hQC_card]; omega
      have hAB_strad : (k ≤ 2 * ((P ∪ {v}) ∩ T'.A).card ∧ 2 * ((P ∪ {v}) ∩ T'.B).card ≤ k) ∨
          (2 * ((P ∪ {v}) ∩ T'.A).card ≤ k ∧ k ≤ 2 * ((P ∪ {v}) ∩ T'.B).card) := by
        rw [hQA, hQB]
        by_cases hA : k ≤ 2 * (P ∩ T'.A).card
        · left; refine ⟨hA, ?_⟩
          by_cases hB : k ≤ 2 * (P ∩ T'.B).card
          · simp only [hA, hB, ↓reduceIte] at hP1; omega
          · omega
        · right; refine ⟨by omega, ?_⟩
          by_cases hB : k ≤ 2 * (P ∩ T'.B).card
          · exact hB
          · simp only [hA, hB, hC_flip.2, ↓reduceIte] at hQ2; omega
      exact T'.singleton_cut_C_contra hQ_dc hno halpha hC_exact hAB_strad
    have hge_rot : ∀ (T' : BalTri G k) (Q : Finset V), T'.rot.geHalfCount Q = T'.geHalfCount Q := by
      intro T' Q; dsimp only [BalTri.geHalfCount, BalTri.rot]; omega
    rcases T.mem_tri v with hvA | hvB | hvC
    · exact hsing T.rot (hrot_dc T _ hPK_dc) (by rw [hge_rot]; exact hP_cnt) (by rw [hge_rot]; exact hPK_cnt) hvA
    · exact hsing T.rot.rot (hrot_dc T.rot _ (hrot_dc T _ hPK_dc))
        (by rw [hge_rot, hge_rot]; exact hP_cnt) (by rw [hge_rot, hge_rot]; exact hPK_cnt) hvB
    · exact hsing T hPK_dc hP_cnt hPK_cnt hvC
  · -- Non-trivial SCC: 2 ≤ K.card!
    have hK_nontriv : 2 ≤ K.card := by have := Finset.card_pos.mpr hK_ne; omega
    let D := T.buildSCCDecomp K hK_scc hK_closed hK_nontriv
    -- Case 1: Any pair in [1/2, 18/25] → Magic Half!
    by_cases hM_AB : k ≤ 2 * (D.A₀.card + D.B₀.card) ∧ 25 * (D.A₀.card + D.B₀.card) ≤ 18 * k
    · exact T.magic_half_AB_contra D hno hM_AB.1 hM_AB.2
    by_cases hM_BC : k ≤ 2 * (D.B₀.card + D.C₀.card) ∧ 25 * (D.B₀.card + D.C₀.card) ≤ 18 * k
    · exact T.rot.magic_half_AB_contra D.rot hno hM_BC.1 hM_BC.2
    by_cases hM_CA : k ≤ 2 * (D.C₀.card + D.A₀.card) ∧ 25 * (D.C₀.card + D.A₀.card) ≤ 18 * k
    · exact T.rot.rot.magic_half_AB_contra D.rot.rot hno hM_CA.1 hM_CA.2
    -- Case 2: All 3 pairs ≥ 18/25 → Case 2!
    by_cases hAll_hi : 18 * k ≤ 25 * (D.A₀.card + D.B₀.card) ∧
        18 * k ≤ 25 * (D.B₀.card + D.C₀.card) ∧ 18 * k ≤ 25 * (D.C₀.card + D.A₀.card)
    · exact T.case2_contra D hno halpha hAll_hi.1 hAll_hi.2.1 hAll_hi.2.2
    -- Case 3: First show P = D.BelowA ∪ D.BelowB ∪ D.BelowC!
    have hP_eq_Bel : P = D.BelowA ∪ D.BelowB ∪ D.BelowC := by
      have hBelA_sub : D.BelowA ⊆ T.A := fun x hx => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have hBelB_sub : D.BelowB ⊆ T.B := fun x hx => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have hBelC_sub : D.BelowC ⊆ T.C := fun x hx => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have hKA_ne : (K ∩ T.A).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp D.hA_pos; exact ⟨x, D.hA_K ▸ Finset.mem_union_left _ hx⟩
      have hKB_ne : (K ∩ T.B).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp D.hB_pos; exact ⟨x, D.hB_K ▸ Finset.mem_union_left _ hx⟩
      have hKC_ne : (K ∩ T.C).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp D.hC_pos; exact ⟨x, D.hC_K ▸ Finset.mem_union_left _ hx⟩
      ext x; simp only [Finset.mem_union]
      constructor
      · intro hxP
        have hx_notK : x ∉ K := Finset.disjoint_left.mp hdisj hxP
        rcases T.mem_tri x with hxA | hxB | hxC
        · rw [← D.hA_part] at hxA
          rcases Finset.mem_union.mp hxA with hx1 | hxAb
          · rcases Finset.mem_union.mp hx1 with hxBel | hxK
            · exact Or.inl (Or.inl hxBel)
            · exact False.elim (hx_notK (Finset.mem_inter.mp hxK).1)
          · obtain ⟨b, hb⟩ := hKB_ne
            have hbP := hP_dc x hxP b (Or.inl ⟨by rw [← D.hA_part]; exact Finset.mem_union_right _ hxAb,
              (Finset.mem_inter.mp hb).2, D.hAboveA_KB x hxAb b hb⟩)
            exact False.elim (Finset.disjoint_left.mp hdisj hbP (Finset.mem_inter.mp hb).1)
        · rw [← D.hB_part] at hxB
          rcases Finset.mem_union.mp hxB with hx1 | hxAb
          · rcases Finset.mem_union.mp hx1 with hxBel | hxK
            · exact Or.inl (Or.inr hxBel)
            · exact False.elim (hx_notK (Finset.mem_inter.mp hxK).1)
          · obtain ⟨z, hz⟩ := hKC_ne
            have hzP := hP_dc x hxP z (Or.inr (Or.inl ⟨by rw [← D.hB_part]; exact Finset.mem_union_right _ hxAb,
              (Finset.mem_inter.mp hz).2, D.hAboveB_KC x hxAb z hz⟩))
            exact False.elim (Finset.disjoint_left.mp hdisj hzP (Finset.mem_inter.mp hz).1)
        · rw [← D.hC_part] at hxC
          rcases Finset.mem_union.mp hxC with hx1 | hxAb
          · rcases Finset.mem_union.mp hx1 with hxBel | hxK
            · exact Or.inr hxBel
            · exact False.elim (hx_notK (Finset.mem_inter.mp hxK).1)
          · obtain ⟨a, ha⟩ := hKA_ne
            have haP := hP_dc x hxP a (Or.inr (Or.inr ⟨by rw [← D.hC_part]; exact Finset.mem_union_right _ hxAb,
              (Finset.mem_inter.mp ha).2, D.hAboveC_KA x hxAb a ha⟩))
            exact False.elim (Finset.disjoint_left.mp hdisj haP (Finset.mem_inter.mp ha).1)
      · rintro ((hxA | hxB) | hxC)
        · obtain ⟨z, hz⟩ := hKC_ne
          have hxPK := hPK_dc z (Finset.mem_union_right _ (Finset.mem_inter.mp hz).1) x
            (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hz).2, hBelA_sub hxA, D.hBelowA_KC x hxA z hz⟩))
          rcases Finset.mem_union.mp hxPK with hxP | hxK
          · exact hxP
          · exact False.elim (Finset.disjoint_left.mp D.hA_disj1 hxA (Finset.mem_inter.mpr ⟨hxK, hBelA_sub hxA⟩))
        · obtain ⟨a, ha⟩ := hKA_ne
          have hxPK := hPK_dc a (Finset.mem_union_right _ (Finset.mem_inter.mp ha).1) x
            (Or.inl ⟨(Finset.mem_inter.mp ha).2, hBelB_sub hxB, D.hBelowB_KA x hxB a ha⟩)
          rcases Finset.mem_union.mp hxPK with hxP | hxK
          · exact hxP
          · exact False.elim (Finset.disjoint_left.mp D.hB_disj1 hxB (Finset.mem_inter.mpr ⟨hxK, hBelB_sub hxB⟩))
        · obtain ⟨b, hb⟩ := hKB_ne
          have hxPK := hPK_dc b (Finset.mem_union_right _ (Finset.mem_inter.mp hb).1) x
            (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hb).2, hBelC_sub hxC, D.hBelowC_KB x hxC b hb⟩))
          rcases Finset.mem_union.mp hxPK with hxP | hxK
          · exact hxP
          · exact False.elim (Finset.disjoint_left.mp D.hC_disj1 hxC (Finset.mem_inter.mpr ⟨hxK, hBelC_sub hxC⟩))
    -- From |m_i - m_j| < k/5, ALL THREE pairs must satisfy 2 * (m_i + m_j) < k!
    have hPA : P ∩ T.A = D.BelowA := by
      rw [hP_eq_Bel]; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      constructor
      · rintro ⟨(hA | hB) | hC, hxA⟩
        · exact hA
        · exact False.elim ((Finset.disjoint_left.mp T.hAB hxA) (hBelB_sub hB))
        · exact False.elim ((Finset.disjoint_right.mp T.hCA hxA) (hBelC_sub hC))
      · intro hA; exact ⟨Or.inl (Or.inl hA), hBelA_sub hA⟩
    have hPB : P ∩ T.B = D.BelowB := by
      rw [hP_eq_Bel]; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      constructor
      · rintro ⟨(hA | hB) | hC, hxB⟩
        · exact False.elim ((Finset.disjoint_right.mp T.hAB hxB) (hBelA_sub hA))
        · exact hB
        · exact False.elim ((Finset.disjoint_left.mp T.hBC hxB) (hBelC_sub hC))
      · intro hB; exact ⟨Or.inl (Or.inr hB), hBelB_sub hB⟩
    have hPC : P ∩ T.C = D.BelowC := by
      rw [hP_eq_Bel]; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      have hBelA_sub : D.BelowA ⊆ T.A := fun y hy => by rw [← D.hA_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelB_sub : D.BelowB ⊆ T.B := fun y hy => by rw [← D.hB_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      have hBelC_sub : D.BelowC ⊆ T.C := fun y hy => by rw [← D.hC_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
      constructor
      · rintro ⟨(hA | hB) | hC, hxC⟩
        · exact False.elim ((Finset.disjoint_left.mp T.hCA hxC) (hBelA_sub hA))
        · exact False.elim ((Finset.disjoint_right.mp T.hBC hxC) (hBelB_sub hB))
        · exact hC
      · intro hC; exact ⟨Or.inr hC, hBelC_sub hC⟩
    have hPKA : ((P ∪ K) ∩ T.A).card = D.BelowA.card + 2 * D.A₀.card := by
      rw [Finset.union_inter_distrib_right, hPA, Finset.card_union_of_disjoint D.hA_disj1,
          ← D.hA_K, Finset.card_union_of_disjoint D.hA_K_disj, D.hA_eq]; omega
    have hPKB : ((P ∪ K) ∩ T.B).card = D.BelowB.card + 2 * D.B₀.card := by
      rw [Finset.union_inter_distrib_right, hPB, Finset.card_union_of_disjoint D.hB_disj1,
          ← D.hB_K, Finset.card_union_of_disjoint D.hB_K_disj, D.hB_eq]; omega
    have hPKC : ((P ∪ K) ∩ T.C).card = D.BelowC.card + 2 * D.C₀.card := by
      rw [Finset.union_inter_distrib_right, hPC, Finset.card_union_of_disjoint D.hC_disj1,
          ← D.hC_K, Finset.card_union_of_disjoint D.hC_K_disj, D.hC_eq]; omega
    have hdiff1 := T.dc_indep_diff hP_dc halpha
    rw [hPA, hPB, hPC] at hdiff1
    have hdiff2 := T.dc_indep_diff hPK_dc halpha
    rw [hPKA, hPKB, hPKC] at hdiff2
    have hAll_lo : 2 * (D.A₀.card + D.B₀.card) < k ∧ 2 * (D.B₀.card + D.C₀.card) < k ∧
        2 * (D.C₀.card + D.A₀.card) < k := by
      have := D.hA_sum; have := D.hB_sum; have := D.hC_sum
      omega
    -- Now split on 2 * D.c ≤ k vs k < 2 * D.c:
    by_cases hc_le : 2 * D.c ≤ k
    · -- At least 2 of A, B, C jump in P ∪ K:
      dsimp only [BalTri.geHalfCount] at hPK_cnt
      rw [hPKA, hPKB, hPKC] at hPK_cnt
      by_cases hjA : k ≤ 2 * (D.BelowA.card + 2 * D.A₀.card)
      · by_cases hjB : k ≤ 2 * (D.BelowB.card + 2 * D.B₀.card)
        · exact T.case3_AB_contra D hno halpha hc_le hAll_lo.1 hAll_lo.2.1 hAll_lo.2.2 hjA hjB
        · have hjC : k ≤ 2 * (D.BelowC.card + 2 * D.C₀.card) := by
            by_contra hjC; simp only [hjA, hjB, hjC, ↓reduceIte] at hPK_cnt; omega
          exact T.rot.rot.case3_AB_contra D.rot.rot hno halpha hc_le hAll_lo.2.2 hAll_lo.1 hAll_lo.2.1 hjC hjA
      · have hjBC : k ≤ 2 * (D.BelowB.card + 2 * D.B₀.card) ∧ k ≤ 2 * (D.BelowC.card + 2 * D.C₀.card) := by
          by_cases hjB : k ≤ 2 * (D.BelowB.card + 2 * D.B₀.card) <;>
          by_cases hjC : k ≤ 2 * (D.BelowC.card + 2 * D.C₀.card) <;>
          simp only [hjA, hjB, hjC, ↓reduceIte] at hPK_cnt <;> omega
        exact T.rot.case3_AB_contra D.rot hno halpha hc_le hAll_lo.2.1 hAll_lo.2.2 hAll_lo.1 hjBC.1 hjBC.2
    · -- k < 2 * D.c: reverse orientation via D.rev (where 2 * D.rev.c = 2 * (k - D.c) < k)!
      have hc_rev : 2 * D.rev.c ≤ k := by dsimp only [SCCDecomp.rev]; omega
      have hlo_rev1 : 2 * (D.rev.A₀.card + D.rev.B₀.card) < k := by dsimp only [SCCDecomp.rev]; omega
      have hlo_rev2 : 2 * (D.rev.B₀.card + D.rev.C₀.card) < k := by dsimp only [SCCDecomp.rev]; omega
      have hlo_rev3 : 2 * (D.rev.C₀.card + D.rev.A₀.card) < k := by dsimp only [SCCDecomp.rev]; omega
      -- Since geHalfCount P ≤ 1, at least 2 of BelowA, BelowB, BelowC have 2 * |Below_i| < k,
      -- which means in D.rev, 2 * (Above_i + 2 * m_i) ≥ k!
      have hA_tot : D.BelowA.card + 2 * D.A₀.card + D.AboveA.card = k := by
        have := D.hA_sum; have := D.rev.hA_sum; have := D.hc_lt; dsimp only [SCCDecomp.rev] at *; omega
      have hB_tot : D.BelowB.card + 2 * D.B₀.card + D.AboveB.card = k := by
        have := D.hB_sum; have := D.rev.hC_sum; have := D.hc_lt; dsimp only [SCCDecomp.rev] at *; omega
      have hC_tot : D.BelowC.card + 2 * D.C₀.card + D.AboveC.card = k := by
        have := D.hC_sum; have := D.rev.hB_sum; have := D.hc_lt; dsimp only [SCCDecomp.rev] at *; omega
      dsimp only [BalTri.geHalfCount] at hP_cnt
      rw [hPA, hPB, hPC] at hP_cnt
      by_cases hltA : 2 * D.BelowA.card < k
      · have hjA' : k ≤ 2 * (D.rev.BelowA.card + 2 * D.rev.A₀.card) := by dsimp only [SCCDecomp.rev]; omega
        by_cases hltC : 2 * D.BelowC.card < k
        · have hjB' : k ≤ 2 * (D.rev.BelowB.card + 2 * D.rev.B₀.card) := by dsimp only [SCCDecomp.rev]; omega
          exact T.rev.case3_AB_contra D.rev hno halpha hc_rev hlo_rev1 hlo_rev2 hlo_rev3 hjA' hjB'
        · have hltB : 2 * D.BelowB.card < k := by
            by_contra hltB
            have hC_ge : k ≤ 2 * D.BelowC.card := by omega
            have hB_ge : k ≤ 2 * D.BelowB.card := by omega
            simp only [hB_ge, hC_ge, ↓reduceIte] at hP_cnt; omega
          have hjC' : k ≤ 2 * (D.rev.BelowC.card + 2 * D.rev.C₀.card) := by dsimp only [SCCDecomp.rev]; omega
          exact T.rev.rot.rot.case3_AB_contra D.rev.rot.rot hno halpha hc_rev hlo_rev3 hlo_rev1 hlo_rev2 hjC' hjA'
      · have hltBC : 2 * D.BelowB.card < k ∧ 2 * D.BelowC.card < k := by
          have hA_ge : k ≤ 2 * D.BelowA.card := by omega
          by_cases hB_ge : k ≤ 2 * D.BelowB.card <;> by_cases hC_ge : k ≤ 2 * D.BelowC.card <;>
          simp only [hA_ge, hB_ge, hC_ge, ↓reduceIte] at hP_cnt <;> omega
        have hjB' : k ≤ 2 * (D.rev.BelowB.card + 2 * D.rev.B₀.card) := by dsimp only [SCCDecomp.rev]; omega
        have hjC' : k ≤ 2 * (D.rev.BelowC.card + 2 * D.rev.C₀.card) := by dsimp only [SCCDecomp.rev]; omega
        exact T.rev.rot.case3_AB_contra D.rev.rot hno halpha hc_rev hlo_rev2 hlo_rev3 hlo_rev1 hjB' hjC'

end BalancedTripartiteGraph

end Erdos128BalancedTripartite

/-- **Main Reduction Theorem (`OMA.R_Erdos128_erdos_128_R4_H2_R1_H1_R1.main`):**
Reduces `OMA.R_Erdos128_erdos_128_R4_H2_R1.H1` (`G.Colorable 3` `R4.H2`) to `H1` and `H2`,
discharging `10 * e(G) ≤ n²` via `FiveColorableSparseHalf` and equal-class `k`-regular
via `BalancedTripartite`. -/
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4_H2_R1.H1 := by
  intro h1 h2 V inst G htf hev hsub hdiam halpha hexp hdeg hbad hcol3 _hpent hdonor htight
  have hn10 : Fintype.card V ^ 2 < 10 * G.edgeSet.ncard := by
    by_contra! hle
    obtain ⟨col⟩ := hcol3
    let col5 : V → Fin 5 := fun v => Fin.castLE (by decide) (col v)
    have hcol5 : ∀ u v, G.Adj u v → col5 u ≠ col5 v := by
      intro u v hadj heq
      have hval : (col u).1 = (col v).1 := by simpa [col5] using congrArg Fin.val heq
      exact col.valid hadj (Fin.ext hval)
    obtain ⟨V', hV', hed⟩ := Erdos128FiveColorable.low_density_chromatic_ge_six G hle col5 hcol5
    exact absurd hed (not_le_of_gt (hbad V' hV'))
  by_cases heq_col : ∃ col : G.Coloring (Fin 3),
      #(univ.filter fun v => col v = 0) = #(univ.filter fun v => col v = 1) ∧
      #(univ.filter fun v => col v = 1) = #(univ.filter fun v => col v = 2)
  · by_cases hreg_all : ∀ v : V, 3 * (G.neighborSet v).ncard = Fintype.card V
    · obtain ⟨col, h01, h12⟩ := heq_col
      let A : Finset V := univ.filter fun v => col v = 0
      let B : Finset V := univ.filter fun v => col v = 1
      let C : Finset V := univ.filter fun v => col v = 2
      let k : ℕ := #A
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB => by
        have h0 := (Finset.mem_filter.mp hvA).2
        have h1 := (Finset.mem_filter.mp hvB).2
        rw [h0] at h1; exact absurd h1 (by decide)
      have hBC : Disjoint B C := Finset.disjoint_left.mpr fun v hvB hvC => by
        have h1 := (Finset.mem_filter.mp hvB).2
        have h2 := (Finset.mem_filter.mp hvC).2
        rw [h1] at h2; exact absurd h2 (by decide)
      have hCA : Disjoint C A := Finset.disjoint_left.mpr fun v hvC hvA => by
        have h2 := (Finset.mem_filter.mp hvC).2
        have h0 := (Finset.mem_filter.mp hvA).2
        rw [h2] at h0; exact absurd h0 (by decide)
      have hABC : A ∪ B ∪ C = Finset.univ := by
        ext v
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro _; trivial
        · intro _
          have hfin : col v = 0 ∨ col v = 1 ∨ col v = 2 := by
            generalize col v = c
            fin_cases c <;> simp
          rcases hfin with h0 | h1 | h2
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
      have hk_eqB : #B = k := h01.symm
      have hk_eqC : #C = k := h12.symm.trans h01.symm
      have hV_eq : Fintype.card V = 3 * k := by
        have hu : #(A ∪ B ∪ C) = Fintype.card V := by rw [hABC, Finset.card_univ]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hCA.symm, hBC⟩),
          Finset.card_union_of_disjoint hAB, hk_eqB, hk_eqC] at hu
        change k + k + k = Fintype.card V at hu
        omega
      have hk_pos : 0 < k := by
        obtain ⟨v₀, _⟩ := hdeg
        have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hk_even : Even k := by
        rcases hev with ⟨m, hm⟩
        refine ⟨k / 2, ?_⟩
        omega
      have hA_ind : G.IsIndepSet (A : Set V) := fun u hu v hv _ hadj => by
        have hu0 := (Finset.mem_filter.mp hu).2
        have hv0 := (Finset.mem_filter.mp hv).2
        exact col.valid hadj (hu0.trans hv0.symm)
      have hB_ind : G.IsIndepSet (B : Set V) := fun u hu v hv _ hadj => by
        have hu1 := (Finset.mem_filter.mp hu).2
        have hv1 := (Finset.mem_filter.mp hv).2
        exact col.valid hadj (hu1.trans hv1.symm)
      have hC_ind : G.IsIndepSet (C : Set V) := fun u hu v hv _ hadj => by
        have hu2 := (Finset.mem_filter.mp hu).2
        have hv2 := (Finset.mem_filter.mp hv).2
        exact col.valid hadj (hu2.trans hv2.symm)
      have hreg_k : ∀ v : V, (G.neighborFinset v).card = k := by
        intro v
        have hnc := hreg_all v
        rw [← G.coe_neighborFinset v, Set.ncard_coe_finset] at hnc
        omega
      let T : Erdos128BalancedTripartite.BalTri G k :=
        ⟨htf, A, B, C, hAB, hBC, hCA, hABC, hA_ind, hB_ind, hC_ind,
          hk_pos, hk_even, rfl, hk_eqB, hk_eqC, hreg_k⟩
      have halpha_k : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 6 * k := by
        intro I hI
        have h := halpha (I : Set V) hI
        rw [Set.ncard_coe_finset] at h
        omega
      obtain ⟨S, hSc, hSe⟩ := Erdos128BalancedTripartite.balanced_tripartite_sparse_half T halpha_k
      have hS_nc : 2 * (S : Set V).ncard + 1 ≥ Fintype.card V := by
        rw [Set.ncard_coe_finset]
        omega
      have hS_le : 50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
        rw [hV_eq]; exact hSe
      exact absurd hS_le (not_le_of_gt (hbad (S : Set V) hS_nc))
    · push Not at hreg_all
      exact h1 V G htf hev hsub hdiam halpha hexp hdeg hbad hn10 hdonor htight heq_col hreg_all
  · exact h2 V G htf hev hsub hdiam halpha hexp hdeg hbad hn10 hdonor htight hcol3
      (fun col ⟨h01, h12⟩ => heq_col ⟨col, h01, h12⟩)

end OMA.R_Erdos128_erdos_128_R4_H2_R1_H1_R1
