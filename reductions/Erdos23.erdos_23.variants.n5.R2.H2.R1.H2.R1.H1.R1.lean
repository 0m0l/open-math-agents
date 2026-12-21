import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1
-- Credit: @bmbernie

/-!
Structural reduction of `Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1` (the minimum-degree
6 and 7 case on 23-vertex saturated triangle-free subgraphs with all cuts exceeding 38):
1. Transfers `(W, K)` (`W.card = 23`) to a maximal triangle-free `G : SimpleGraph (Fin 23)` and
   lifts pentagon homomorphisms or low-loss cuts back to `Fin 25`.
2. Eliminates all hexagon-free graphs via the Andrasfai template classification and positive-weight
   half-circle cuts on orders 8, 11, 14, 17, 20, and 23, producing an explicit 9-vertex pinned
   configuration (an induced 6-cycle `hex` plus 3 disjoint opposite-pair common-neighbor witnesses `opp`).
3. Eliminates all graphs of maximum degree `Δ(G) ≥ 12` analytically (`∀ x, G.degree x ≤ 11`),
   eliminates independent sets of size `≥ 13` (`α(G) ≤ 12`), proves a second low-degree vertex witness
   via order-22 minimum-degree-8 deletion and Grotzsch obstruction, and establishes degree-sum and
   edge-count bounds (`d(u) + d(v) ≤ 19`, `d(u) + d(v) ≤ 18` when `Δ ≤ 9`, `|E| ≤ 106`).
4. Splits the remaining 23-vertex induced-hexagon obstruction into four disjoint degree regimes:
   `H1` (`Δ = 11`), `H2` (`Δ = 10`), `H3` (`Δ ≤ 9, δ = 7`), and `H4` (`Δ ≤ 9, δ = 6`).
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1

namespace AndrasfaiStructure
open SimpleGraph

/-!
Local structural lemmas for Andrásfai templates in hexagon-free graphs.
The templates and attachment argument follow Łuczak, Polcyn and Reiher,
Strong Brandt–Thomassé Theorems, Section 3.
-/

open SimpleGraph


/-- The template indexed by `k` has degree `k+1` and `3*k+2` vertices. -/
private abbrev Index (k : ℕ) := Fin (3 * k + 2)

private abbrev n (k : ℕ) := 3 * k + 2

private abbrev d (k : ℕ) := k + 1

private def cyc {k : ℕ} (i : ℕ) : Index k := Fin.ofNat _ i

private theorem order_relation (k : ℕ) : n k + 1 = 3 * d k := by
  change 3 * k + 2 + 1 = 3 * (k + 1)
  omega

/-- The cyclic Andrásfai adjacency relation. -/
private def Adj {k : ℕ} (i j : Index k) : Prop :=
  d k ≤ (j - i).val ∧ (j - i).val < 2 * d k

/-- A labeled induced copy of an Andrásfai template. -/
private structure Copy {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  vertex : Index k → V
  injective : Function.Injective vertex
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ Adj i j

/-- Absence of an induced six-cycle. The hypothesis gives the six cross edges
and the three missing opposite edges. Triangle-freeness excludes the other chords. -/
private def NoHexagon {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : Fin 3 → V, (∀ i j, i ≠ j → G.Adj (a i) (b j)) →
    (∀ i, a i ≠ b i ∧ ¬ G.Adj (a i) (b i)) → False

/-- Every missing edge between distinct vertices has a common neighbor. -/
private def Saturated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

/-- The relative neighborhood of `q` agrees with the neighborhood of template index `i`. -/
private def Copy.Twin {V : Type*} {G : SimpleGraph V} {k : ℕ} (H : Copy G k)
    (q : V) (i : Index k) : Prop :=
  ∀ j, G.Adj q (H.vertex j) ↔ Adj i j

private theorem cyc_add {k : ℕ} (i j : ℕ) :
    (cyc (i + j) : Index k) = cyc i + cyc j := by
  apply Fin.ext
  simp [cyc, Fin.val_add, Nat.add_mod]

private theorem cyc_val {k : ℕ} (i : Index k) : cyc i.val = i := by
  apply Fin.ext
  simp [cyc]

private theorem val_cyc {k i : ℕ} (hi : i < n k) : (cyc i : Index k).val = i := by
  simp [cyc, Nat.mod_eq_of_lt hi]

private theorem adj_add_right {k : ℕ} (i j r : Index k) :
    Adj (i + r) (j + r) ↔ Adj i j := by
  have h : j + r - (i + r) = j - i := by abel
  simp [Adj, h]

private theorem val_sub_of_le {k : ℕ} {i j : Index k} (h : i.val ≤ j.val) :
    (j - i).val = j.val - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < n k at hi
  change j.val < n k at hj
  rw [Fin.val_sub]
  change (n k - i.val + j.val) % n k = j.val - i.val
  rw [show n k - i.val + j.val = (j.val - i.val) + n k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem val_sub_of_lt {k : ℕ} {i j : Index k} (h : i.val < j.val) :
    (i - j).val = n k - (j.val - i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < n k at hi
  change j.val < n k at hj
  rw [Fin.val_sub]
  change (n k - j.val + i.val) % n k = n k - (j.val - i.val)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem adj_symm {k : ℕ} {i j : Index k} (h : Adj i j) : Adj j i := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  unfold Adj at h ⊢
  by_cases hij : i.val < j.val
  · rw [val_sub_of_le hij.le] at h
    rw [val_sub_of_lt hij]
    omega
  · by_cases hji : j.val < i.val
    · rw [val_sub_of_lt hji] at h
      rw [val_sub_of_le hji.le]
      omega
    · have he : i = j := Fin.ext (by omega)
      subst j
      rw [sub_self, Fin.val_zero] at h
      omega

private theorem adj_forward_cyc {k a b : ℕ} (ha : a < n k) (hb : b < n k) (hab : a ≤ b) :
    Adj (cyc a : Index k) (cyc b) ↔ d k ≤ b - a ∧ b - a < 2 * d k := by
  have ha' := val_cyc (k := k) ha
  have hb' := val_cyc (k := k) hb
  have hab' : (cyc a : Index k).val ≤ (cyc b : Index k).val := by simpa [ha', hb'] using hab
  simp [Adj, val_sub_of_le hab', ha', hb']

private theorem adj_iff_linear {k : ℕ} (i j : Index k) :
    Adj i j ↔ d k ≤ max i.val j.val - min i.val j.val ∧
      max i.val j.val - min i.val j.val < 2 * d k := by
  by_cases hij : i.val ≤ j.val
  · rw [Adj, val_sub_of_le hij, max_eq_right hij, min_eq_left hij]
  · have hji : j.val ≤ i.val := by omega
    rw [show Adj i j ↔ Adj j i from ⟨adj_symm, adj_symm⟩]
    rw [Adj, val_sub_of_le hji, max_eq_left hji, min_eq_right hji]

private theorem noHex_cycle {V : Type*} {G : SimpleGraph V} (h : NoHexagon G)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂) (h₂₃ : G.Adj v₂ v₃)
    (h₃₄ : G.Adj v₃ v₄) (h₄₅ : G.Adj v₄ v₅) (h₅₀ : G.Adj v₅ v₀)
    (h₀₃ : v₀ ≠ v₃ ∧ ¬ G.Adj v₀ v₃) (h₁₄ : v₁ ≠ v₄ ∧ ¬ G.Adj v₁ v₄)
    (h₂₅ : v₂ ≠ v₅ ∧ ¬ G.Adj v₂ v₅) : False := by
  let a : Fin 3 → V := ![v₀, v₂, v₄]
  let b : Fin 3 → V := ![v₃, v₅, v₁]
  refine h a b ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact h₅₀.symm
    · exact h₀₁
    · exact h₂₃
    · exact h₁₂.symm
    · exact h₃₄.symm
    · exact h₄₅
  · intro i
    fin_cases i
    · exact h₀₃
    · exact h₂₅
    · exact ⟨h₁₄.1.symm, fun ha => h₁₄.2 ha.symm⟩

private theorem force_middle_neighbor {V : Type*} {G : SimpleGraph V} (h : NoHexagon G)
    {x y r a b c : V} (hxy : ¬ G.Adj x y)
    (hxr : G.Adj x r) (hyr : G.Adj y r)
    (hxa : G.Adj x a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcy : G.Adj c y)
    (hxc : ¬ G.Adj x c) (hya : ¬ G.Adj y a) (hxb : ¬ G.Adj x b) : G.Adj r b := by
  by_contra hrb
  apply noHex_cycle h hxr hyr.symm hcy.symm hbc.symm hab.symm hxa.symm
  · exact ⟨fun he => hxy (he ▸ hcy), hxc⟩
  · exact ⟨fun he => hxb (he ▸ hxr), hrb⟩
  · exact ⟨fun he => hxy (he ▸ hxa), hya⟩

private theorem template_common_neighbor {k : ℕ} (i j : Index k) (h : ¬ Adj i j) :
    ∃ z, Adj i z ∧ Adj j z := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  let s := (j - i).val
  have hn := (j - i).isLt
  change s < n k at hn
  change ¬(d k ≤ s ∧ s < 2 * d k) at h
  by_cases hs : s < d k
  · refine ⟨cyc (d k + s) + i, ?_, ?_⟩
    · have hval : (cyc (d k + s) : Index k).val = d k + s := val_cyc (by omega)
      change d k ≤ ((cyc (d k + s) + i) - i).val ∧
        ((cyc (d k + s) + i) - i).val < 2 * d k
      rw [add_sub_cancel_right, hval]
      omega
    · have hdiff : cyc (d k + s) + i - j = (cyc (d k) : Index k) := by
        rw [cyc_add, show cyc s = j - i from cyc_val (j - i)]
        abel
      have hval : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      simp [Adj, hdiff, hval]
  · have hs' : 2 * d k ≤ s := by omega
    refine ⟨cyc (d k) + i, ?_, ?_⟩
    · have hval : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      simp [Adj, hval]
    · have hdiff : cyc (d k) + i - j = (cyc (n k + d k - s) : Index k) := by
        have hz : (cyc (n k) : Index k) = 0 := Fin.ext (by simp [cyc])
        have ht : n k + d k - s + s = n k + d k := by omega
        have heq : (cyc (n k + d k - s) : Index k) + cyc s =
            cyc (n k) + cyc (d k) := by rw [← cyc_add, ht, cyc_add]
        rw [hz, zero_add, show cyc s = j - i from cyc_val (j - i)] at heq
        have hh := congrArg (· - (j - i)) heq
        rw [add_sub_cancel_right] at hh
        rw [hh]
        abel
      have hval : (cyc (n k + d k - s) : Index k).val = n k + d k - s := val_cyc (by omega)
      rw [Adj, hdiff, hval]
      omega

private theorem triangle_contra {V : Type*} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False :=
  G.isIndepSet_neighborSet_of_triangleFree hfree y hxy.symm hyz hzx.ne.symm hzx.symm

private theorem hexagon_third_index : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by
  decide +kernel

/-- A triangle-free graph with a hexagon has an induced copy in cyclic order. -/
private theorem exists_induced_hexagon {V : Type*} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hhex : ¬NoHexagon G) :
    ∃ e : Fin 6 ↪ V, ∀ i j, G.Adj (e i) (e j) ↔ i + 1 = j ∨ j + 1 = i := by
  classical
  unfold NoHexagon at hhex
  push Not at hhex
  obtain ⟨a, b, hab, hopp, _⟩ := hhex
  have hcross (i j : Fin 3) : G.Adj (a i) (b j) ↔ i ≠ j := by
    refine ⟨fun h he => (hopp j).2 (he ▸ h), hab i j⟩
  have hreverse (i j : Fin 3) : G.Adj (b i) (a j) ↔ i ≠ j := by
    rw [G.adj_comm, hcross, ne_comm]
  have haa (i j : Fin 3) : a i = a j ↔ i = j := by
    refine ⟨fun h => ?_, fun h => congrArg a h⟩
    by_contra hn
    exact (hopp j).2 (h ▸ hab i j hn)
  have hbb (i j : Fin 3) : b i = b j ↔ i = j := by
    refine ⟨fun h => ?_, fun h => congrArg b h⟩
    by_contra hn
    exact (hopp j).2 (h ▸ hab j i (Ne.symm hn))
  have hne (i j : Fin 3) : a i ≠ b j := by
    by_cases hij : i = j
    · subst j
      exact (hopp i).1
    · exact (hab i j hij).ne
  have hnon (i j : Fin 3) : b i ≠ a j := (hne j i).symm
  have hA (i j : Fin 3) : ¬G.Adj (a i) (a j) := by
    intro h
    obtain ⟨k, hik, hjk⟩ := hexagon_third_index i j
    exact triangle_contra ht h (hab j k hjk) (hab i k hik).symm
  have hB (i j : Fin 3) : ¬G.Adj (b i) (b j) := by
    intro h
    obtain ⟨k, hik, hjk⟩ := hexagon_third_index i j
    exact triangle_contra ht h (hab k j hjk.symm).symm (hab k i hik.symm)
  let p : Fin 6 → V := ![a 0, b 2, a 1, b 0, a 2, b 1]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p, haa, hbb, hne, hnon] at h ⊢
  refine ⟨⟨p, hp⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p, hcross, hreverse, hA, hB]

private def Copy.rotate {V : Type*} {G : SimpleGraph V} {k : ℕ} (H : Copy G k)
    (r : Index k) : Copy G k where
  vertex i := H.vertex (i + r)
  injective := fun _ _ h => add_right_cancel (H.injective h)
  adj_iff i j := (H.adj_iff (i + r) (j + r)).trans (adj_add_right i j r)

private theorem Copy.twin_of_short_neighbors_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G)
    (q : V) (h₀ : G.Adj q (H.vertex (cyc 0))) (h₂ : G.Adj q (H.vertex (cyc (2 * d k)))) :
    H.Twin q (cyc (d k)) := by
  have hsize := order_relation k
  have hd : 2 ≤ d k := Nat.succ_le_succ hk
  have hrequired : ∀ j : Index k, Adj (cyc (d k)) j → G.Adj q (H.vertex j) := by
    intro j hj
    let m := j.val
    let p := m - d k
    let s := m - 2 * d k + 1
    have hm : m < n k := j.isLt
    have hvd : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
    have hmcases : m = 0 ∨ 2 * d k ≤ m := by
      unfold Adj at hj
      by_cases hlt : m < d k
      · have hjlt : j.val < (cyc (d k) : Index k).val := by rw [hvd]; exact hlt
        rw [val_sub_of_lt hjlt, hvd] at hj
        change d k ≤ n k - (d k - m) ∧ n k - (d k - m) < 2 * d k at hj
        omega
      · have hjle : (cyc (d k) : Index k).val ≤ j.val := by rw [hvd]; omega
        rw [val_sub_of_le hjle, hvd] at hj
        change d k ≤ m - d k ∧ m - d k < 2 * d k at hj
        omega
    by_cases hm₀ : m = 0
    · have heq : cyc 0 = j := Fin.ext (by simpa [cyc, m] using hm₀.symm)
      simpa only [heq] using h₀
    by_cases hm₂ : m = 2 * d k
    · have heq : cyc (2 * d k) = j := Fin.ext (by rw [val_cyc (by omega)]; exact hm₂.symm)
      simpa only [heq] using h₂
    have hlarge : 2 * d k < m := by omega
    have hp : p < n k := by dsimp [p]; omega
    have hs : s < n k := by dsimp [s]; omega
    have h2d : 2 * d k < n k := by omega
    have hp_lo : d k < p := by dsimp [p]; omega
    have hp_hi : p + 1 < 2 * d k := by dsimp [p]; omega
    have hs_lo : 2 ≤ s := by dsimp [s]; omega
    have hs_hi : s < d k := by dsimp [s]; omega
    have h0p : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc p)) := by
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc (by omega) hp (by omega)]
      omega
    have hpm : G.Adj (H.vertex (cyc p)) (H.vertex j) := by
      rw [← cyc_val j]
      apply (H.adj_iff _ _).2
      have hpm : p ≤ m := by dsimp [p]; omega
      rw [adj_forward_cyc hp hm hpm]
      dsimp [p]
      omega
    have hms : G.Adj (H.vertex j) (H.vertex (cyc s)) := by
      suffices h : G.Adj (H.vertex (cyc s)) (H.vertex j) from h.symm
      rw [← cyc_val j]
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc hs hm (by omega)]
      dsimp [s]
      omega
    have hs2 : G.Adj (H.vertex (cyc s)) (H.vertex (cyc (2 * d k))) := by
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc hs h2d (by omega)]
      omega
    have h0s : H.vertex (cyc 0) ≠ H.vertex (cyc s) ∧
        ¬ G.Adj (H.vertex (cyc 0)) (H.vertex (cyc s)) := by
      constructor
      · intro he
        have hvals := congrArg Fin.val (H.injective he)
        rw [val_cyc (by omega : 0 < n k), val_cyc hs] at hvals
        omega
      · rw [H.adj_iff, adj_forward_cyc (by omega) hs (by omega)]
        omega
    have hp2 : H.vertex (cyc p) ≠ H.vertex (cyc (2 * d k)) ∧
        ¬ G.Adj (H.vertex (cyc p)) (H.vertex (cyc (2 * d k))) := by
      constructor
      · intro he
        have hvals := congrArg Fin.val (H.injective he)
        rw [val_cyc hp, val_cyc h2d] at hvals
        omega
      · rw [H.adj_iff, adj_forward_cyc hp h2d (by omega)]
        omega
    by_contra hqm
    have hne : q ≠ H.vertex j := by
      intro he
      have help := h₀
      rw [he] at help
      have haa := (H.adj_iff _ _).1 help.symm
      rw [← cyc_val j, adj_forward_cyc (by omega) hm (by omega)] at haa
      omega
    exact noHex_cycle hh h₀ h0p hpm hms hs2 h₂.symm ⟨hne, hqm⟩ h0s hp2
  intro j
  refine ⟨?_, hrequired j⟩
  intro hqj
  by_contra hnot
  obtain ⟨s, hds, hjs⟩ := template_common_neighbor (cyc (d k)) j hnot
  exact triangle_contra ht hqj ((H.adj_iff _ _).2 hjs) (hrequired s hds).symm

/-- Two opposite short neighbors fix a vertex's entire relative neighborhood
in any pentagon-or-larger Andrásfai template. -/
private theorem Copy.twin_of_short_neighbors {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G)
    (q : V) (i : Index k)
    (hₗ : G.Adj q (H.vertex (i - cyc (d k)))) (hᵣ : G.Adj q (H.vertex (i + cyc (d k)))) :
    H.Twin q i := by
  let r := i - cyc (d k)
  have hl : cyc 0 + r = r := by simp [cyc]
  have hr : cyc (2 * d k) + r = i + cyc (d k) := by
    rw [two_mul, cyc_add]
    dsimp [r]
    abel
  have h := (H.rotate r).twin_of_short_neighbors_at hk ht hh q
    (show G.Adj q (H.vertex (cyc 0 + r)) by rwa [hl])
    (show G.Adj q (H.vertex (cyc (2 * d k) + r)) by rwa [hr])
  intro j
  have htwin := h (j - r)
  change G.Adj q (H.vertex (j - r + r)) ↔ Adj (cyc (d k)) (j - r) at htwin
  have hi : cyc (d k) + r = i := by dsimp [r]; abel
  have hshift := adj_add_right (cyc (d k)) (j - r) r
  rw [hi, sub_add_cancel] at hshift
  rw [sub_add_cancel] at htwin
  exact htwin.trans hshift.symm

private theorem Copy.adjForward {V : Type*} {G : SimpleGraph V} {k a b : ℕ}
    (H : Copy G k) (ha : a < n k) (hb : b < n k) (h : a ≤ b) :
    G.Adj (H.vertex (cyc a)) (H.vertex (cyc b)) ↔ d k ≤ b - a ∧ b - a < 2 * d k :=
  (H.adj_iff _ _).trans (adj_forward_cyc ha hb h)

private theorem Copy.twin_distinct_of_adj_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) {x y : V} {i j : Index k}
    (hx : H.Twin x i) (hy : H.Twin y j) (hij : Adj i j) : x ≠ y := by
  intro he
  have h := (hx i).1 (he ▸ (hy i).2 (adj_symm hij))
  unfold Adj at h
  rw [sub_self, Fin.val_zero] at h
  have hd : 0 < d k := Nat.succ_pos k
  omega

private theorem Copy.long_twins_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (t : ℕ) (htlo : 1 ≤ t) (hthi : t + 2 ≤ d k) {x y : V}
    (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k + t))) :
    G.Adj x y := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hadj : Adj (cyc 0 : Index k) (cyc (d k + t)) := by
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  by_contra hxy
  obtain ⟨r, hxr, hyr⟩ := hsat x y (H.twin_distinct_of_adj_at hx hy hadj) hxy
  have hxa : G.Adj x (H.vertex (cyc (2 * d k - 1))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab : G.Adj (H.vertex (cyc (2 * d k - 1))) (H.vertex (cyc (t + 1))) :=
    ((H.adjForward (a := t + 1) (b := 2 * d k - 1) (by omega) (by omega) (by omega)).2
      (by omega)).symm
  have hbc : G.Adj (H.vertex (cyc (t + 1))) (H.vertex (cyc (2 * d k + t))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hcy : G.Adj (H.vertex (cyc (2 * d k + t))) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc : ¬ G.Adj x (H.vertex (cyc (2 * d k + t))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya : ¬ G.Adj y (H.vertex (cyc (2 * d k - 1))) := by
    rw [hy, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxb : ¬ G.Adj x (H.vertex (cyc (t + 1))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hrb := force_middle_neighbor hh hxy hxr hyr hxa hab hbc hcy hxc hya hxb
  have hxa' : G.Adj x (H.vertex (cyc (d k))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab' : G.Adj (H.vertex (cyc (d k))) (H.vertex (cyc (2 * d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hbc' : G.Adj (H.vertex (cyc (2 * d k))) (H.vertex (cyc 1)) :=
    ((H.adjForward (a := 1) (b := 2 * d k) (by omega) (by omega) (by omega)).2 (by omega)).symm
  have hcy' : G.Adj (H.vertex (cyc 1)) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    apply adj_symm
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc' : ¬ G.Adj x (H.vertex (cyc 1)) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya' : ¬ G.Adj y (H.vertex (cyc (d k))) := by
    rw [hy]
    intro h
    have h' := adj_symm h
    rw [adj_forward_cyc (by omega) (by omega) (by omega)] at h'
    omega
  have hxb' : ¬ G.Adj x (H.vertex (cyc (2 * d k))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hrb' := force_middle_neighbor hh hxy hxr hyr hxa' hab' hbc' hcy' hxc' hya' hxb'
  have heb : G.Adj (H.vertex (cyc (t + 1))) (H.vertex (cyc (2 * d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  exact triangle_contra ht hrb heb hrb'.symm

private theorem Copy.short_common_edges_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hh : NoHexagon G) {x y r : V}
    (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k)))
    (hxy : ¬ G.Adj x y) (hxr : G.Adj x r) (hyr : G.Adj y r)
    {j : ℕ} (hjlo : 1 ≤ j) (hjhi : j < d k) :
    G.Adj r (H.vertex (cyc j)) := by
  have hsize := order_relation k
  have hxa : G.Adj x (H.vertex (cyc (j + d k))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab : G.Adj (H.vertex (cyc (j + d k))) (H.vertex (cyc j)) :=
    ((H.adjForward (a := j) (b := j + d k) (by omega) (by omega) (by omega)).2 (by omega)).symm
  have hbc : G.Adj (H.vertex (cyc j)) (H.vertex (cyc (j + 2 * d k - 1))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hcy : G.Adj (H.vertex (cyc (j + 2 * d k - 1))) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc : ¬ G.Adj x (H.vertex (cyc (j + 2 * d k - 1))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya : ¬ G.Adj y (H.vertex (cyc (j + d k))) := by
    rw [hy, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxb : ¬ G.Adj x (H.vertex (cyc j)) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  exact force_middle_neighbor hh hxy hxr hyr hxa hab hbc hcy hxc hya hxb

private def copy_of_forward {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (ht : G.CliqueFree 3) (f : Index k → V) (hinj : Function.Injective f)
    (he : ∀ i j, Adj i j → G.Adj (f i) (f j)) : Copy G k where
  vertex := f
  injective := hinj
  adj_iff i j := ⟨fun hij => by
    by_contra hnot
    obtain ⟨z, hiz, hjz⟩ := template_common_neighbor i j hnot
    exact triangle_contra ht hij (he _ _ hjz) (he _ _ hiz).symm, he i j⟩

private abbrev Extended (k : ℕ) := Index k ⊕ Fin 3

private def placeValue (k : ℕ) : Extended k → ℕ
  | .inl i =>
    if i.val = 0 then n k + 2
    else if i.val < d k then i.val
    else if i.val < 2 * d k then i.val + 1
    else i.val + 2
  | .inr t =>
    if t.val = 0 then 0
    else if t.val = 1 then d k else 2 * d k + 1

private theorem placeValue_lt (k : ℕ) (p : Extended k) : placeValue k p < n (k + 1) := by
  have hn := order_relation k
  have hsize : n k + 3 = n (k + 1) := by
    change 3 * k + 2 + 3 = 3 * (k + 1) + 2
    omega
  have hd : 0 < d k := Nat.succ_pos k
  cases p with
  | inl i =>
      have hi : i.val < n k := i.isLt
      simp only [placeValue]
      split_ifs <;> omega
  | inr t =>
      simp only [placeValue]
      split_ifs <;> omega

private def place (k : ℕ) (p : Extended k) : Index (k + 1) :=
  ⟨placeValue k p, placeValue_lt k p⟩

private theorem place_injective (k : ℕ) : Function.Injective (place k) := by
  have hn := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  intro a b hab
  have heq : placeValue k a = placeValue k b := congrArg Fin.val hab
  cases a with
  | inl i =>
    have hi : i.val < n k := i.isLt
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      simp only [placeValue] at heq
      apply congrArg Sum.inl
      apply Fin.ext
      split_ifs at heq <;> omega
    | inr u =>
      have hu := u.isLt
      simp only [placeValue] at heq
      split_ifs at heq <;> omega
  | inr t =>
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      have ht := t.isLt
      simp only [placeValue] at heq
      split_ifs at heq <;> omega
    | inr u =>
      have ht := t.isLt
      have hu := u.isLt
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [placeValue] at heq
      split_ifs at heq <;> omega

private noncomputable def placeEquiv (k : ℕ) : Extended k ≃ Index (k + 1) :=
  Equiv.ofBijective (place k) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨place_injective k, by
      simp [Fintype.card_sum]
      omega⟩

private def extendedAdj (k : ℕ) : Extended k → Extended k → Prop
  | .inl i, .inl j => Adj i j
  | .inr t, .inl i =>
    if t.val = 0 then Adj (cyc 0) i
    else if t.val = 1 then Adj (cyc (d k)) i
    else 1 ≤ i.val ∧ i.val < d k
  | .inl i, .inr t =>
    if t.val = 0 then Adj (cyc 0) i
    else if t.val = 1 then Adj (cyc (d k)) i
    else 1 ≤ i.val ∧ i.val < d k
  | .inr t, .inr u => (t.val = 2 ∧ u.val ≠ 2) ∨ (u.val = 2 ∧ t.val ≠ 2)

set_option maxHeartbeats 5000000 in
private theorem place_adj (k : ℕ) (a b : Extended k)
    (h : Adj (place k a) (place k b)) : extendedAdj k a b := by
  have hn := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hd' : d (k + 1) = d k + 1 := rfl
  rw [adj_iff_linear] at h
  change d (k + 1) ≤ max (placeValue k a) (placeValue k b) -
      min (placeValue k a) (placeValue k b) ∧
      max (placeValue k a) (placeValue k b) -
      min (placeValue k a) (placeValue k b) < 2 * d (k + 1) at h
  rw [hd'] at h
  cases a with
  | inl i =>
    have hi : i.val < n k := i.isLt
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      change Adj i j
      rw [adj_iff_linear]
      simp only [placeValue] at h
      split_ifs at h <;> omega
    | inr u =>
      have hzero : (cyc 0 : Index k).val = 0 := val_cyc (by omega)
      have hdegree : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      have hu := u.isLt
      simp only [placeValue, extendedAdj, adj_iff_linear, hzero, hdegree] at h ⊢
      split_ifs at h ⊢ <;> omega
  | inr t =>
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      have hzero : (cyc 0 : Index k).val = 0 := val_cyc (by omega)
      have hdegree : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      have ht := t.isLt
      simp only [placeValue, extendedAdj, adj_iff_linear, hzero, hdegree] at h ⊢
      split_ifs at h ⊢ <;> omega
    | inr u =>
      have ht := t.isLt
      have hu := u.isLt
      simp only [placeValue, extendedAdj] at h ⊢
      split_ifs at h <;> omega

private theorem Copy.enlarge_of_short_twins_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    {x y : V} (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k))) (hxy : ¬ G.Adj x y) :
    Nonempty (Copy G (k + 1)) := by
  classical
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have h0d : Adj (cyc 0 : Index k) (cyc (d k)) := by
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hne := H.twin_distinct_of_adj_at hx hy h0d
  obtain ⟨r, hxr, hyr⟩ := hsat x y hne hxy
  have hn_x (i : Index k) : x ≠ H.vertex i := by
    intro he
    have hadj := (hx _).2 h0d
    rw [he] at hadj
    have hyx := (hy i).2 (adj_symm ((H.adj_iff _ _).1 hadj))
    rw [← he] at hyx
    exact hxy hyx.symm
  have hn_y (i : Index k) : y ≠ H.vertex i := by
    intro he
    have hadj := (hy _).2 (adj_symm h0d)
    rw [he] at hadj
    have hxy' := (hx i).2 (adj_symm ((H.adj_iff _ _).1 hadj))
    rw [← he] at hxy'
    exact hxy hxy'
  have hn_r (i : Index k) : r ≠ H.vertex i := by
    intro he
    have hxi : G.Adj x (H.vertex i) := by rwa [← he]
    have hyi : G.Adj y (H.vertex i) := by rwa [← he]
    exact triangle_contra ht ((H.adj_iff _ _).2 h0d)
      ((H.adj_iff _ _).2 ((hy i).1 hyi)) ((H.adj_iff _ _).2 ((hx i).1 hxi)).symm
  let v : Extended k → V := Sum.elim H.vertex ![x, y, r]
  have hv_inj : Function.Injective v := by
    intro a b he
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (H.injective he)
      | inr u =>
        fin_cases u
        · exact False.elim (hn_x i he.symm)
        · exact False.elim (hn_y i he.symm)
        · exact False.elim (hn_r i he.symm)
    | inr t =>
      cases b with
      | inl j =>
        fin_cases t
        · exact False.elim (hn_x j he)
        · exact False.elim (hn_y j he)
        · exact False.elim (hn_r j he)
      | inr u =>
        fin_cases t <;> fin_cases u <;> simp [v] at he ⊢ <;>
          exact False.elim (by first
            | exact hne he
            | exact hne he.symm
            | exact hxr.ne he
            | exact hxr.ne he.symm
            | exact hyr.ne he
            | exact hyr.ne he.symm)
  have hrv (i : Index k) (hi : 1 ≤ i.val ∧ i.val < d k) : G.Adj r (H.vertex i) := by
    simpa only [cyc_val] using H.short_common_edges_at hh hx hy hxy hxr hyr hi.1 hi.2
  have hve (a b : Extended k) (he : extendedAdj k a b) : G.Adj (v a) (v b) := by
    cases a with
    | inl i =>
      cases b with
      | inl j => exact (H.adj_iff _ _).2 he
      | inr u =>
        fin_cases u <;> norm_num [extendedAdj] at he
        · exact ((hx i).2 he).symm
        · exact ((hy i).2 he).symm
        · exact (hrv i ⟨he.1, Nat.lt_succ_of_le he.2⟩).symm
    | inr t =>
      cases b with
      | inl j =>
        fin_cases t <;> norm_num [extendedAdj] at he
        · exact (hx j).2 he
        · exact (hy j).2 he
        · exact hrv j ⟨he.1, Nat.lt_succ_of_le he.2⟩
      | inr u =>
        fin_cases t <;> fin_cases u <;> norm_num [extendedAdj] at he
        · exact hxr
        · exact hyr
        · exact hxr.symm
        · exact hyr.symm
  let e := placeEquiv k
  refine ⟨copy_of_forward ht (v ∘ e.symm) (hv_inj.comp e.symm.injective) ?_⟩
  intro i j he
  apply hve
  apply place_adj k
  change Adj (e (e.symm i)) (e (e.symm j))
  simpa only [Equiv.apply_symm_apply] using he

private theorem adj_reverse_diff {k : ℕ} {i j : Index k} (ha : Adj i j) :
    (i - j).val = n k - (j - i).val := by
  have hij : i ≠ j := by
    intro he
    subst j
    have hf := ha.1
    rw [sub_self, Fin.val_zero] at hf
    have hd : 0 < d k := Nat.succ_pos k
    omega
  by_cases hlt : i.val < j.val
  · rw [val_sub_of_le hlt.le, val_sub_of_lt hlt]
  · have hgt : j.val < i.val := by
      by_contra! hf
      exact hij (Fin.ext (by omega))
    rw [val_sub_of_le hgt.le, val_sub_of_lt hgt]
    have hi : i.val < n k := i.isLt
    omega

private theorem Copy.twin_rotate {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (r : Index k) {x : V} {i : Index k} (hx : H.Twin x i) :
    (H.rotate r).Twin x (i - r) := by
  intro j
  change G.Adj x (H.vertex (j + r)) ↔ Adj (i - r) j
  have h := adj_add_right (i - r) j r
  rw [sub_add_cancel] at h
  exact (hx (j + r)).trans h

/-- Relative twins of adjacent template vertices must be adjacent whenever
the next larger template is absent. -/
private theorem Copy.twin_edge_of_no_next {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) {x y : V} {i j : Index k}
    (hx : H.Twin x i) (hy : H.Twin y j) (ha : Adj i j) : G.Adj x y := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hshort {x y : V} {i j : Index k} (hxr : H.Twin x i) (hyr : H.Twin y j)
      (hij : (j - i).val = d k) : G.Adj x y := by
    by_contra hxy
    have hx0 := H.twin_rotate i hxr
    have hyD := H.twin_rotate i hyr
    rw [sub_self] at hx0
    have h0 : (cyc 0 : Index k) = 0 := Fin.ext (by simp [cyc])
    rw [← h0] at hx0
    have hval : j - i = cyc (d k) := by rw [← hij, cyc_val]
    rw [hval] at hyD
    exact hn ((H.rotate i).enlarge_of_short_twins_at ht hh hsat hx0 hyD hxy)
  by_cases hs : (j - i).val = d k
  · exact hshort hx hy hs
  by_cases hs' : (j - i).val = 2 * d k - 1
  · have hrev := adj_reverse_diff ha
    exact (hshort hy hx (by omega)).symm
  let t := (j - i).val - d k
  have ht₁ : 1 ≤ t := by have := ha.1; dsimp [t]; omega
  have ht₂ : t + 2 ≤ d k := by have := ha.2; dsimp [t]; omega
  have hx0 := H.twin_rotate i hx
  have hy' := H.twin_rotate i hy
  have h0 : (cyc 0 : Index k) = 0 := Fin.ext (by simp [cyc])
  rw [sub_self, ← h0] at hx0
  have hval : j - i = cyc (d k + t) := by
    have hv : d k + t = (j - i).val := by have := ha.1; dsimp [t]; omega
    rw [hv, cyc_val]
  rw [hval] at hy'
  exact (H.rotate i).long_twins_at ht hh hsat t ht₁ ht₂ hx0 hy'

private theorem adj_irrefl {k : ℕ} (i : Index k) : ¬ Adj i i := by
  simp [Adj, d]

private theorem template_twinFree {k : ℕ} {i j : Index k}
    (heq : ∀ z, Adj i z ↔ Adj j z) : i = j := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  let z := i + (cyc (d k) : Index k)
  have hdi : z - i = cyc (d k) := by dsimp [z]; abel
  have hdv := val_cyc (k := k) (i := d k) (by omega)
  have hzi : Adj i z := by
    rw [Adj, hdi, hdv]
    omega
  have hz : Adj j z := (heq z).1 hzi
  have hpred (a : Index k) (hv : 0 < (z - a).val) :
      ((z - 1) - a).val = (z - a).val - 1 := by
    rw [show z - 1 - a = z - a - 1 by abel]
    apply Fin.val_sub_one_of_ne_zero
    intro hh
    rw [hh, Fin.val_zero] at hv
    omega
  have hn : ¬ Adj i (z - 1) := by
    rw [Adj, hpred i (by rw [hdi, hdv]; omega), hdi, hdv]
    omega
  have hnj := fun hj => hn ((heq (z - 1)).2 hj)
  have hval : (z - j).val = d k := by
    by_contra hne
    apply hnj
    rw [Adj, hpred j (by have := hz.1; omega)]
    have hlo := hz.1
    have hhi := hz.2
    omega
  have hv : z - j = z - i := Fin.ext (by rw [hval, hdi, hdv])
  exact (sub_right_inj.mp hv).symm

private noncomputable def Copy.replace {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (i : Index k) (x : V) (hx : H.Twin x i)
    (hnew : ∀ j, x ≠ H.vertex j) : Copy G k where
  vertex j := if j = i then x else H.vertex j
  injective := by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exact False.elim (hnew b (by simpa [ha, hb] using h))
    · exact False.elim (hnew a (by simpa [ha, hb] using h.symm))
    · exact H.injective (by simpa [ha, hb] using h)
  adj_iff a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · simp [ha, hb, adj_irrefl]
    · simpa [ha, hb] using hx b
    · rw [if_neg ha, if_pos hb, G.adj_comm]
      exact (hx a).trans (by rw [hb]; exact ⟨adj_symm, adj_symm⟩)
    · simp [ha, hb, H.adj_iff]

private theorem Copy.twin_original_of_replaced {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) {j i : Index k} (_hij : i ≠ j)
    {q x : V} (hx : H.Twin x j) (hnew : ∀ u, x ≠ H.vertex u)
    (hq : (H.replace j x hx hnew).Twin q i) : H.Twin q i := by
  let H' := H.replace j x hx hnew
  have hOldTwin : H'.Twin (H.vertex j) j := by
    intro u
    by_cases hu : u = j
    · subst u
      have hnx : ¬ G.Adj (H.vertex j) x := fun ha => adj_irrefl j ((hx j).1 ha.symm)
      simp [H', Copy.replace, hnx, adj_irrefl]
    · simpa [H', Copy.replace, hu] using H.adj_iff j u
  intro u
  by_cases hu : u = j
  · subst u
    constructor
    · intro hqj
      by_contra hnot
      obtain ⟨v, hiv, hjv⟩ := template_common_neighbor i j hnot
      have hne : v ≠ j := fun he => adj_irrefl j (he ▸ hjv)
      have hqv := (hq v).2 hiv
      change G.Adj q (H'.vertex v) at hqv
      have hEq : H'.vertex v = H.vertex v := by simp [H', Copy.replace, hne]
      rw [hEq] at hqv
      exact triangle_contra ht hqj ((H.adj_iff _ _).2 hjv) hqv.symm
    · intro hij'
      exact H'.twin_edge_of_no_next ht hh hsat hn hq hOldTwin hij'
  · simpa [Copy.replace, hu] using hq u

private theorem exists_boundary {k : ℕ} {P : Index k → Prop}
    (hyes : ∃ i, P i) (hno : ∃ i, ¬ P i) : ∃ i, P i ∧ ¬ P (i - 1) := by
  by_contra! h
  obtain ⟨i, hi⟩ := hyes
  obtain ⟨j, hj⟩ := hno
  have hall (m : ℕ) : P (i - cyc m) := by
    induction m with
    | zero => simpa [cyc] using hi
    | succ m hm =>
      have hn : i - (cyc (m + 1) : Index k) = i - cyc m - 1 := by
        rw [cyc_add]
        have h1 : (cyc 1 : Index k) = 1 := rfl
        rw [h1]
        abel
      rw [hn]
      exact h _ hm
  have hn : i - cyc (i - j).val = j := by rw [cyc_val]; abel
  exact hj (hn ▸ hall (i - j).val)

private theorem Copy.exists_twin_of_neighbor_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V)
    (hyes : G.Adj q (H.vertex (cyc (d k)))) (hno : ¬ G.Adj q (H.vertex (cyc (d k - 1)))) :
    ∃ i, H.Twin q i := by
  classical
  have hsize := order_relation k
  have hd : 2 ≤ d k := Nat.succ_le_succ hk
  let i₀ : Index k := cyc 0
  let i₁ : Index k := cyc (d k - 1)
  let i₂ : Index k := cyc (d k)
  let i₃ : Index k := cyc (2 * d k - 1)
  have v₀ : i₀.val = 0 := val_cyc (by omega)
  have v₁ : i₁.val = d k - 1 := val_cyc (by omega)
  have v₂ : i₂.val = d k := val_cyc (by omega)
  have v₃ : i₃.val = 2 * d k - 1 := val_cyc (by omega)
  have h02 : G.Adj (H.vertex i₀) (H.vertex i₂) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h03 : G.Adj (H.vertex i₀) (H.vertex i₃) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h13 : G.Adj (H.vertex i₁) (H.vertex i₃) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h01 : ¬ G.Adj (H.vertex i₀) (H.vertex i₁) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have h12 : ¬ G.Adj (H.vertex i₁) (H.vertex i₂) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have h23 : ¬ G.Adj (H.vertex i₂) (H.vertex i₃) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have hneq : q ≠ H.vertex i₁ := fun he => h12 (he ▸ hyes)
  have hL0 : i₀ - cyc (d k) = i₃ := by
    apply Fin.ext
    rw [val_sub_of_lt (by omega : i₀.val < (cyc (d k) : Index k).val), v₀, v₂, v₃]
    omega
  have hR0 : i₀ + cyc (d k) = i₂ := by simp [i₀, i₂, cyc]
  by_cases hq3 : G.Adj q (H.vertex i₃)
  · exact ⟨i₀, H.twin_of_short_neighbors hk ht hh q i₀ (by rwa [hL0]) (by rwa [hR0])⟩
  obtain ⟨z, hqz, h1z⟩ := hsat q (H.vertex i₁) hneq hno
  have hz0 : G.Adj z (H.vertex i₀) := by
    by_contra hneg
    apply noHex_cycle hh hqz.symm hyes h02.symm h03 h13.symm h1z
    · exact ⟨fun he => h01 (he ▸ h1z.symm), hneg⟩
    · exact ⟨fun he => h23 (he ▸ hyes.symm), hq3⟩
    · exact ⟨fun he => by
        have hv := congrArg Fin.val (H.injective he)
        omega, fun he => h12 he.symm⟩
  have hL3 : i₃ - cyc (d k) = i₁ := by
    apply Fin.ext
    rw [val_sub_of_le (by omega : (cyc (d k) : Index k).val ≤ i₃.val), v₃, v₂, v₁]
    omega
  have hR3 : i₃ + cyc (d k) = i₀ := by
    dsimp [i₃, i₀]
    rw [← cyc_add, (show 2 * d k - 1 + d k = n k by omega)]
    apply Fin.ext
    simp [cyc]
  have hzt : H.Twin z i₃ := H.twin_of_short_neighbors hk ht hh z i₃
    (by rw [hL3]; exact h1z.symm) (by rwa [hR3])
  have hnew (j : Index k) : z ≠ H.vertex j := by
    intro he
    have htt (a : Index k) : Adj i₃ a ↔ Adj j a := by
      have hab := hzt a
      rw [he, H.adj_iff] at hab
      exact hab.symm
    have hej : i₃ = j := template_twinFree htt
    rw [← hej] at he
    exact hq3 (he ▸ hqz)
  let H' := H.replace i₃ z hzt hnew
  have hq2' : G.Adj q (H'.vertex i₂) := by
    have hneq : i₂ ≠ i₃ := fun he => by have hv := congrArg Fin.val he; omega
    simpa [H', Copy.replace, hneq] using hyes
  have hq3' : G.Adj q (H'.vertex i₃) := by
    simpa [H', Copy.replace] using hqz
  have hi : i₀ ≠ i₃ := fun he => by have hv := congrArg Fin.val he; omega
  exact ⟨i₀, H.twin_original_of_replaced ht hh hsat hn hi hzt hnew
    (H'.twin_of_short_neighbors hk ht hh q i₀ (by rwa [hL0]) (by rwa [hR0]))⟩

private theorem Copy.exists_twin_of_neighbor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V) (hyes : ∃ i, G.Adj q (H.vertex i)) :
    ∃ i, H.Twin q i := by
  by_cases hk : 1 ≤ k
  · have hsize := order_relation k
    have hd : 2 ≤ d k := Nat.succ_le_succ hk
    have h02 : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc (d k))) :=
      (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
    have hno : ∃ i, ¬ G.Adj q (H.vertex i) := by
      by_contra! hall
      exact triangle_contra ht (hall (cyc 0)) h02 (hall (cyc (d k))).symm
    obtain ⟨i, hi₁, hi₂⟩ := exists_boundary hyes hno
    let r := i - (cyc (d k) : Index k)
    have h₁ : cyc (d k) + r = i := by dsimp [r]; abel
    have h₂ : cyc (d k - 1) + r = i - 1 := by
      have hc : (cyc (d k - 1) : Index k) + 1 = cyc (d k) := by
        rw [show (1 : Index k) = cyc 1 from rfl, ← cyc_add,
          show d k - 1 + 1 = d k by omega]
      rw [← h₁, ← hc]
      abel
    obtain ⟨j, hj⟩ := (H.rotate r).exists_twin_of_neighbor_at hk ht hh hsat hn q
      (show G.Adj q (H.vertex (cyc (d k) + r)) by rwa [h₁])
      (show ¬ G.Adj q (H.vertex (cyc (d k - 1) + r)) by rwa [h₂])
    refine ⟨j + r, ?_⟩
    intro u
    have hju := hj (u - r)
    change G.Adj q (H.vertex (u - r + r)) ↔ Adj j (u - r) at hju
    have hr := adj_add_right j (u - r) r
    rw [sub_add_cancel] at hr hju
    exact hju.trans hr.symm
  · have he : k = 0 := by omega
    subst k
    have hadj : Adj (0 : Index 0) 1 := by unfold Adj; decide
    have hadj' := (H.adj_iff _ _).2 hadj
    have ha : ∀ u : Index 0, G.Adj q (H.vertex u) →
        H.Twin q (u + 1) := by
      intro u hu j
      fin_cases u <;> fin_cases j
      · exact iff_of_true hu (adj_symm hadj)
      · exact iff_of_false
          (fun ha : G.Adj q (H.vertex 1) => triangle_contra ht hu hadj' ha.symm)
          (adj_irrefl _)
      · exact iff_of_false (fun ha => triangle_contra ht ha hadj' hu.symm) (adj_irrefl _)
      · exact iff_of_true hu hadj
    obtain ⟨i, hi⟩ := hyes
    exact ⟨i + 1, ha i hi⟩

private theorem Copy.all_twins_of_no_next {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V) : ∃ i, H.Twin q i := by
  classical
  by_cases hyes : ∃ i, G.Adj q (H.vertex i)
  · exact H.exists_twin_of_neighbor ht hh hsat hn q hyes
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have h02 : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc (d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hneq : q ≠ H.vertex (cyc 0) := by
    intro he
    exact hyes ⟨cyc (d k), he.symm ▸ h02⟩
  obtain ⟨z, hqz, h0z⟩ := hsat q (H.vertex (cyc 0)) hneq (fun ha => hyes ⟨cyc 0, ha⟩)
  obtain ⟨j, hzt⟩ := H.exists_twin_of_neighbor ht hh hsat hn z ⟨cyc 0, h0z.symm⟩
  have hnew (i : Index k) : z ≠ H.vertex i := fun he => hyes ⟨i, he ▸ hqz⟩
  let H' := H.replace j z hzt hnew
  have hqj : G.Adj q (H'.vertex j) := by simpa [H', Copy.replace] using hqz
  obtain ⟨i, hq⟩ := H'.exists_twin_of_neighbor ht hh hsat hn q ⟨j, hqj⟩
  have hij : i ≠ j := by
    intro he
    have h := (hq j).1 hqj
    rw [he] at h
    exact adj_irrefl j h
  exact ⟨i, H.twin_original_of_replaced ht hh hsat hn hij hzt hnew hq⟩

private theorem exists_copy_zero {V : Type*} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y : V} (hxy : G.Adj x y) : Nonempty (Copy G 0) := by
  let f : Index 0 → V := ![x, y]
  have hAdj₀ : ¬ Adj (0 : Index 0) 0 := adj_irrefl _
  have hAdj₁ : ¬ Adj (1 : Index 0) 1 := adj_irrefl _
  refine ⟨copy_of_forward ht f ?_ ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first | exact False.elim (hxy.ne h) | exact False.elim (hxy.ne h.symm)
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact (hAdj₀ h).elim
    · exact hxy
    · exact hxy.symm
    · exact (hAdj₁ h).elim

/-- A maximal triangle-free graph with no induced hexagon is an Andrásfai
blow-up. This is the forward direction of Łuczak, Polcyn and Reiher,
Proposition 3.7. -/
private theorem andrasfai_blowup_of_no_hexagon {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hne : ∃ x y : V, x ≠ y) :
    ∃ k : ℕ, ∃ f : V → Index k, Function.Surjective f ∧
      ∀ x y, G.Adj x y ↔ Adj (f x) (f y) := by
  classical
  obtain ⟨x, y, hxy⟩ := hne
  have hbase : Nonempty (Copy G 0) := by
    by_cases he : G.Adj x y
    · exact exists_copy_zero ht he
    · obtain ⟨z, hxz, _⟩ := hsat x y hxy he
      exact exists_copy_zero ht hxz
  let P := fun k : ℕ => Nonempty (Copy G k)
  let upper := Fintype.card V
  let k := Nat.findGreatest P upper
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le upper) hbase
  obtain ⟨H⟩ := hk
  have hn : ¬ Nonempty (Copy G (k + 1)) := by
    rintro ⟨H'⟩
    have hcard := Fintype.card_le_of_injective _ H'.injective
    have hk_le : k + 1 ≤ upper := by
      simp [upper, Index] at hcard ⊢
      omega
    have hle : k + 1 ≤ k := Nat.le_findGreatest hk_le ⟨H'⟩
    omega
  choose f hf using H.all_twins_of_no_next ht hh hsat hn
  refine ⟨k, f, ?_, ?_⟩
  · intro i
    refine ⟨H.vertex i, template_twinFree ?_⟩
    intro j
    exact (hf (H.vertex i) j).symm.trans (H.adj_iff i j)
  · intro u v
    refine ⟨?_, H.twin_edge_of_no_next ht hh hsat hn (hf u) (hf v)⟩
    intro huv
    by_contra hnot
    obtain ⟨z, huz, hvz⟩ := template_common_neighbor (f u) (f v) hnot
    exact triangle_contra ht huv ((hf v z).2 hvz) ((hf u z).2 huz).symm
end AndrasfaiStructure

section AndrasfaiWeightsSection
open Finset
open scoped BigOperators

/-!
Finite weighted cuts on Andrásfai templates for the 23-vertex case.
The index (k) labels the template of degree (k+3).
-/

open Finset
open scoped BigOperators


private def compositions : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | n + 1, total =>
    (List.range (total + 1)).flatMap fun x =>
      (compositions n (total - x)).map (x :: ·)

private theorem ofFn_mem_compositions {n m : ℕ} (a : Fin n → ℕ)
    (ha : ∑ i, a i = m) : List.ofFn a ∈ compositions n m := by
  induction n generalizing m with
  | zero =>
    simp at ha
    simp [compositions, ← ha]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ha
    rw [List.ofFn_succ, compositions, List.mem_flatMap]
    refine ⟨a 0, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    exact ⟨List.ofFn (fun i => a i.succ), ih _ (by omega), rfl⟩

/-- The number of classes in the Andrásfai template of degree `k + 3`. -/
private def andOrder (k : ℕ) : ℕ := 3 * k + 8

private instance (k : ℕ) : NeZero (andOrder k) := ⟨by simp [andOrder]⟩

private def cyc {k : ℕ} (j : ℕ) : Fin (andOrder k) := Fin.ofNat _ j

/-- Sum of a cyclic block of `k+3` consecutive class sizes. -/
private def andWindow {k : ℕ} (w : Fin (andOrder k) → ℕ) (i : Fin (andOrder k)) : ℕ :=
  ∑ j : Fin (k + 3), w (i + cyc j.val)

private def reconstructed {k : ℕ} (base : ℕ) (e : Fin (andOrder k) → ℕ)
    (i : Fin (andOrder k)) : ℕ :=
  base + e i + e (i + cyc (k + 3)) + e (i + cyc (2 * (k + 3)))

/-- Monochromatic edges of a half-circle partition of a weighted Andrásfai template. -/
private def andArcLoss {k : ℕ} (w : Fin (andOrder k) → ℕ) (r : Fin (andOrder k)) : ℕ :=
  ∑ i : Fin (andOrder k), ∑ j : Fin (andOrder k),
    if k + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k + 3) ∧
        (i.val < andOrder k / 2 ↔ j.val < andOrder k / 2)
    then w (i + r) * w (j + r) else 0

private def arcPairs : (k : ℕ) → Finset (Fin (andOrder k) × Fin (andOrder k))
  | 0 => {(0, 3), (4, 7)}
  | 1 => {(0, 4), (5, 9), (5, 10), (6, 10)}
  | 2 => {(0, 5), (0, 6), (1, 6), (7, 12), (7, 13), (8, 13)}
  | 3 => {(0, 6), (0, 7), (1, 7), (8, 14), (8, 15), (8, 16), (9, 15), (9, 16), (10, 16)}
  | 4 => {(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (10, 17), (10, 18),
      (10, 19), (11, 18), (11, 19), (12, 19)}
  | 5 => {(0, 8), (0, 9), (0, 10), (1, 9), (1, 10), (2, 10), (11, 19), (11, 20),
      (11, 21), (11, 22), (12, 20), (12, 21), (12, 22), (13, 21), (13, 22), (14, 22)}
  | _ => ∅

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem arcPairs_eq (k : Fin 6) :
    arcPairs k.val = (univ ×ˢ univ).filter fun p =>
      k.val + 3 ≤ p.2.val - p.1.val ∧ p.2.val - p.1.val < 2 * (k.val + 3) ∧
        (p.1.val < andOrder k.val / 2 ↔ p.2.val < andOrder k.val / 2) := by
  fin_cases k <;> decide +kernel

private def andArcLossFast {k : ℕ} (w : Fin (andOrder k) → ℕ) (r : Fin (andOrder k)) : ℕ :=
  ∑ p ∈ arcPairs k, w (p.1 + r) * w (p.2 + r)

private theorem andArcLossFast_eq (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (r : Fin (andOrder k.val)) : andArcLossFast w r = andArcLoss w r := by
  rw [andArcLossFast, arcPairs_eq k, Finset.sum_filter, andArcLoss]
  exact Finset.sum_product' univ univ (fun i j =>
    if k.val + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k.val + 3) ∧
        (i.val < andOrder k.val / 2 ↔ j.val < andOrder k.val / 2)
    then w (i + r) * w (j + r) else 0)

private theorem andArcLoss_eleven_formula (w : Fin (andOrder 1) → ℕ) (r : Fin (andOrder 1)) :
    andArcLoss w r = w (0 + r) * w (4 + r) + w (5 + r) * w (9 + r) +
      w (5 + r) * w (10 + r) + w (6 + r) * w (10 + r) := by
  rw [← andArcLossFast_eq (1 : Fin 6)]
  simp [andArcLossFast, arcPairs, add_assoc, add_comm]

private def reconstructedFromList (k base : ℕ) (e : List ℕ) (i : Fin (andOrder k)) : ℕ :=
  reconstructed base (fun j => e[j.val]?.getD 0) i

private def checkProfile (k base budget : ℕ) (e : List ℕ) : Bool :=
  (List.finRange (andOrder k)).any
    fun r => decide (andArcLossFast (reconstructedFromList k base e) r ≤ budget)

private def checkProfiles (k base excess budget : ℕ) : Bool :=
  (compositions (andOrder k) excess).all (checkProfile k base budget)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem checked_fin22 (k : Fin 2) : checkProfiles k.val 2 (2 - 2 * k.val) 16 = true := by
  fin_cases k <;> decide +kernel

private theorem reconstructedFromList_ofFn {k : ℕ} (base : ℕ) (e : Fin (andOrder k) → ℕ) :
    reconstructedFromList k base (List.ofFn e) = reconstructed base e := by
  have he (i : Fin (andOrder k)) : (List.ofFn e)[i.val]?.getD 0 = e i := by
    simp
  funext i
  simp only [reconstructedFromList, reconstructed, he]

private theorem exists_arc_of_excess (k : Fin 6) (base excess budget : ℕ)
    (hcheck : checkProfiles k.val base excess budget = true) (e : Fin (andOrder k.val) → ℕ)
    (he : ∑ i, e i = excess) :
    ∃ r, andArcLoss (reconstructed base e) r ≤ budget := by
  have hc : (compositions (andOrder k.val) excess).all
      (checkProfile k.val base budget) = true := hcheck
  have hprof := List.all_eq_true.mp hc _ (ofFn_mem_compositions e he)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hprof
  simp only [decide_eq_true_eq, reconstructedFromList_ofFn, andArcLossFast_eq k] at hr
  exact ⟨r, hr⟩

private theorem cyc_add {k : ℕ} (s t : ℕ) :
    (cyc (s + t) : Fin (andOrder k)) = cyc s + cyc t := by
  apply Fin.ext
  simp [cyc, Fin.val_add, Nat.add_mod]

private theorem cyc_val {k : ℕ} (i : Fin (andOrder k)) : cyc i.val = i := by
  apply Fin.ext
  simp [cyc]

private theorem sum_windows {k : ℕ} (w : Fin (andOrder k) → ℕ) :
    (∑ i, andWindow w i) = (k + 3) * ∑ i, w i := by
  unfold andWindow
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin (k + 3), ∑ i : Fin (andOrder k), w (i + cyc j.val))
        = ∑ _j : Fin (k + 3), ∑ i, w i := by
      exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight (cyc j.val)) w
    _ = (k + 3) * ∑ i, w i := by simp

private theorem three_windows {k : ℕ} (w : Fin (andOrder k) → ℕ)
    (i : Fin (andOrder k)) :
    andWindow w i + andWindow w (i + cyc (k + 3)) +
      andWindow w (i + cyc (2 * (k + 3))) = (∑ j, w j) + w i := by
  let h := k + 3
  have hsize : h + h + h = andOrder k + 1 := by simp [h, andOrder]; omega
  calc
    andWindow w i + andWindow w (i + cyc h) + andWindow w (i + cyc (2 * h))
        = ∑ j : Fin (h + h + h), w (i + cyc j.val) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [andWindow, Fin.val_castAdd, Fin.val_natAdd, cyc_add, add_assoc, two_mul, h]
    _ = ∑ j : Fin (andOrder k + 1), w (i + cyc j.val) := by
      exact Fintype.sum_equiv (finCongr hsize) _ _ (fun j => rfl)
    _ = (∑ j, w j) + w i := by
      rw [Fin.sum_univ_castSucc]
      have hz : (cyc (andOrder k) : Fin (andOrder k)) = 0 := by
        apply Fin.ext
        simp [cyc]
      simp only [Fin.val_castSucc, Fin.val_last, cyc_val, hz, add_zero]
      exact congrArg (· + w i) (Equiv.sum_comp (Equiv.addLeft i) w)

private theorem exists_andArcLoss_of_checked (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (vertices degree base excess budget : ℕ)
    (hbase : vertices + base = 3 * degree)
    (hexcess : andOrder k.val * degree + excess = (k.val + 3) * vertices)
    (hcheck : checkProfiles k.val base excess budget = true)
    (hw : ∑ i, w i = vertices) (hmin : ∀ i, degree ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ budget := by
  let e (i : Fin (andOrder k.val)) := andWindow w i - degree
  have hsum : (∑ i, e i) + andOrder k.val * degree = (k.val + 3) * vertices := by
    calc
      (∑ i, e i) + andOrder k.val * degree = ∑ i, (e i + degree) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ i, andWindow w i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hmin i)
      _ = (k.val + 3) * vertices := by rw [sum_windows, hw]
  have he : ∑ i, e i = excess := by omega
  have hrec : reconstructed base e = w := by
    funext i
    have h := three_windows w i
    have hmin₀ := hmin i
    have hmin₁ := hmin (i + cyc (k.val + 3))
    have hmin₂ := hmin (i + cyc (2 * (k.val + 3)))
    rw [hw] at h
    simp only [reconstructed, e]
    omega
  rw [← hrec]
  exact exists_arc_of_excess k base excess budget hcheck e he

private theorem exists_andArcLoss_le_fin22 (k : Fin 2) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 22) (hmin : ∀ i, 8 ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ 16 := by
  refine exists_andArcLoss_of_checked (k.castLE (by decide : 2 ≤ 6)) w 22 8 2
    (2 - 2 * k.val) 16 (by decide) ?_ (checked_fin22 k) hw hmin
  have hk := k.isLt
  change (3 * k.val + 8) * 8 + (2 - 2 * k.val) = (k.val + 3) * 22
  omega

/-- Edges of the cyclic Andrásfai template, in terms of modular differences. -/
private def andAdjacent {k : ℕ} (i j : Fin (andOrder k)) : Prop :=
  k + 3 ≤ (j - i).val ∧ (j - i).val < 2 * (k + 3)

private instance {k : ℕ} : DecidableRel (@andAdjacent k) := fun i j => by
  unfold andAdjacent
  infer_instance

private def arcMultiplicity (k : ℕ) (s : Fin (andOrder k)) : ℕ :=
  ((arcPairs k).filter fun p => p.2 - p.1 = s).card

private def arcMultiplicityBound : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | _ => 7

set_option maxRecDepth 10000 in
private theorem arcMultiplicity_add_neg_le (k : Fin 6) :
    ∀ s : Fin (andOrder k.val), arcMultiplicity k.val s + arcMultiplicity k.val (-s) ≤
      if andAdjacent 0 s then arcMultiplicityBound k.val else 0 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem andAdjacent_symm_fin (k : Fin 6) :
    ∀ i j : Fin (andOrder k.val), andAdjacent i j → andAdjacent j i := by
  fin_cases k <;> decide +kernel

private def andGraph (k : Fin 6) : SimpleGraph (Fin (andOrder k.val)) where
  Adj := andAdjacent
  symm := ⟨fun i j => andAdjacent_symm_fin k i j⟩
  loopless := ⟨fun i h => by
    have hl := h.1
    rw [sub_self, Fin.val_zero] at hl
    omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem andAdjacent_no_triangle (k : Fin 6) :
    ∀ i j l : Fin (andOrder k.val), andAdjacent i j → andAdjacent j l →
      ¬andAdjacent i l := by
  fin_cases k <;> decide +kernel

section ArcAverage

open SimpleGraph
open scoped Classical

private theorem weighted_template_edges_le (k : Fin 6) (e : Fin (andOrder k.val) → ℕ) :
    (∑ i, ∑ j, if andAdjacent i j then e i * e j else 0) ≤
      2 * ((∑ i, e i) ^ 2 / 4) := by
  let V := Σ i, Fin (e i)
  let B := (andGraph k).comap (Sigma.fst : V → Fin (andOrder k.val))
  have ht : B.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact andAdjacent_no_triangle k a.1 b.1 c.1 hab hbc hac
  have hsize : Fintype.card V = ∑ i, e i := by simp [V]
  have hMantel := CliqueFree.card_edgeFinset_le (r := 2) ht
  dsimp only at hMantel
  rw [hsize] at hMantel
  have hchoose : ((∑ i, e i) % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  simp only [hchoose, add_zero, Nat.reduceSub, mul_one, Nat.reduceMul] at hMantel
  have hcard : B.edgeFinset.card ≤ (∑ i, e i) ^ 2 / 4 :=
    hMantel.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have hsum : (∑ x : V, ∑ y : V, if B.Adj x y then (1 : ℕ) else 0) =
      ∑ i, ∑ j, if andAdjacent i j then e i * e j else 0 := by
    rw [Fintype.sum_sigma (fun x : V => ∑ y : V, if B.Adj x y then (1 : ℕ) else 0)]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs =>
      enter [2, a]
      rw [Fintype.sum_sigma (fun y : V => if B.Adj ⟨i, a⟩ y then (1 : ℕ) else 0)]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : andAdjacent i j <;> simp [B, andGraph, h]
  rw [← hsum]
  calc
    (∑ x : V, ∑ y : V, if B.Adj x y then (1 : ℕ) else 0) = 2 * B.edgeFinset.card := by
      rw [B.two_mul_card_edgeFinset, Finset.card_filter, ← Finset.sum_product']
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

set_option maxHeartbeats 1000000 in
private theorem sum_arc_extra_bound (k : Fin 6) (e : Fin (andOrder k.val) → ℕ) :
    (∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r)) ≤
      arcMultiplicityBound k.val * ((∑ i, e i) ^ 2 / 4) := by
  let Z (s : Fin (andOrder k.val)) := ∑ i, e i * e (i + s)
  have hreflect (s : Fin (andOrder k.val)) : Z (-s) = Z s := by
    symm
    calc
      Z s = ∑ i, e (i + s) * e (i + s + -s) := by
        unfold Z
        refine sum_congr rfl fun i _ => ?_
        rw [add_neg_cancel_right, mul_comm]
      _ = Z (-s) := Equiv.sum_comp (Equiv.addRight s) (fun i => e i * e (i + -s))
  have hgroup :
      (∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r)) =
        ∑ s, arcMultiplicity k.val s * Z s := by
    rw [sum_comm]
    calc
      (∑ p ∈ arcPairs k.val, ∑ r, e (p.1 + r) * e (p.2 + r)) =
          ∑ p ∈ arcPairs k.val, Z (p.2 - p.1) := by
        refine sum_congr rfl fun p _ => ?_
        calc
          (∑ r, e (p.1 + r) * e (p.2 + r)) =
              ∑ r, e (r + p.1) * e (r + p.1 + (p.2 - p.1)) := by
            refine sum_congr rfl fun r _ => ?_
            rw [add_comm p.1 r, add_assoc, add_comm p.1, sub_add_cancel, add_comm r p.2]
          _ = Z (p.2 - p.1) := Equiv.sum_comp (Equiv.addRight p.1)
            (fun i => e i * e (i + (p.2 - p.1)))
      _ = _ := by
        rw [← Finset.sum_fiberwise (arcPairs k.val)
          (fun p : Fin (andOrder k.val) × Fin (andOrder k.val) => p.2 - p.1)
          (fun p => Z (p.2 - p.1))]
        refine sum_congr rfl fun s _ => ?_
        calc
          _ = ∑ _p ∈ (arcPairs k.val).filter (fun p => p.2 - p.1 = s), Z s :=
            sum_congr rfl fun p hp => congrArg Z (Finset.mem_filter.mp hp).2
          _ = _ := by simp [arcMultiplicity]
  have hside : (∑ s, if andAdjacent 0 s then Z s else 0) =
      ∑ i, ∑ j, if andAdjacent i j then e i * e j else 0 := by
    trans ∑ s, ∑ i, if andAdjacent 0 s then e i * e (i + s) else 0
    · refine sum_congr rfl fun s _ => ?_
      by_cases hs : andAdjacent 0 s <;> simp [Z, hs]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      (∑ s, if andAdjacent 0 s then e i * e (i + s) else 0) =
          ∑ s, if andAdjacent i (s + i) then e i * e (s + i) else 0 := by
        simp [andAdjacent, add_comm i]
      _ = _ := Equiv.sum_comp (Equiv.addRight i)
        (fun j => if andAdjacent i j then e i * e j else 0)
  have hneg : (∑ s, arcMultiplicity k.val (-s) * Z s) =
      ∑ s, arcMultiplicity k.val s * Z s := by
    calc
      _ = ∑ s, arcMultiplicity k.val (-s) * Z (-s) := by
        refine sum_congr rfl fun s _ => ?_
        rw [hreflect]
      _ = _ := Equiv.sum_comp (Equiv.neg _) (fun s => arcMultiplicity k.val s * Z s)
  have hb :
      (∑ s, (arcMultiplicity k.val s + arcMultiplicity k.val (-s)) * Z s) ≤
        arcMultiplicityBound k.val * ∑ s, if andAdjacent 0 s then Z s else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have h := Nat.mul_le_mul_right (Z s) (arcMultiplicity_add_neg_le k s)
    by_cases hs : andAdjacent 0 s <;> simpa [hs] using h
  simp only [add_mul, sum_add_distrib, hneg, hside] at hb
  rw [hgroup]
  have hb' := hb.trans (Nat.mul_le_mul_left _ (weighted_template_edges_le k e))
  rw [← two_mul, ← Nat.mul_assoc, Nat.mul_comm (arcMultiplicityBound k.val) 2,
    Nat.mul_assoc] at hb'
  exact Nat.le_of_mul_le_mul_left hb' (by decide : 0 < 2)

private theorem arcAverage_numeric (k : Fin 6) :
    2 ≤ k.val →
      (arcPairs k.val).card * (andOrder k.val + 2 * (23 - andOrder k.val)) +
        arcMultiplicityBound k.val * ((23 - andOrder k.val) ^ 2 / 4) <
          20 * andOrder k.val := by
  fin_cases k <;> decide +kernel

private theorem exists_andArcLoss_le_of_average (k : Fin 6) (N budget : ℕ)
    (w : Fin (andOrder k.val) → ℕ) (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (havg : (arcPairs k.val).card * (andOrder k.val + 2 * (N - andOrder k.val)) +
      arcMultiplicityBound k.val * ((N - andOrder k.val) ^ 2 / 4) <
        (budget + 1) * andOrder k.val) :
    ∃ r, andArcLoss w r ≤ budget := by
  let e (i : Fin (andOrder k.val)) := w i - 1
  have hsplit (i) : w i = 1 + e i := by have := hpos i; dsimp [e]; omega
  have he : (∑ i, e i) = N - andOrder k.val := by
    unfold e
    rw [sum_tsub_distrib _ (fun i _ => hpos i)]
    simp [hw]
  have hrotate (i : Fin (andOrder k.val)) : (∑ r, e (i + r)) = ∑ r, e r := by
    calc
      (∑ r, e (i + r)) = ∑ r, e (r + i) := by simp only [add_comm i]
      _ = _ := Equiv.sum_comp (Equiv.addRight i) e
  have hsum :
      (∑ r, andArcLoss w r) = (arcPairs k.val).card * (andOrder k.val + 2 * (∑ i, e i)) +
        ∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r) := by
    simp_rw [← andArcLossFast_eq k, andArcLossFast, hsplit]
    rw [sum_comm (s := (univ : Finset (Fin (andOrder k.val)))) (t := arcPairs k.val)]
    have hs (p : Fin (andOrder k.val) × Fin (andOrder k.val)) :
        (∑ r, (1 + e (p.1 + r)) * (1 + e (p.2 + r))) =
          (andOrder k.val + 2 * (∑ i, e i)) + ∑ r, e (p.1 + r) * e (p.2 + r) := by
      simp only [add_mul, mul_add, one_mul, mul_one, sum_add_distrib, hrotate, sum_const,
        card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
      omega
    simp_rw [hs, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sum_comm
      (s := arcPairs k.val) (t := (univ : Finset (Fin (andOrder k.val))))]
    rw [Nat.mul_add]
  by_contra! hn
  have hlo : (budget + 1) * andOrder k.val ≤ ∑ r, andArcLoss w r := by
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset (Fin (andOrder k.val))))
      (f := fun _ => budget + 1) (g := andArcLoss w) (fun r _ => hn r))
  have hhi := sum_arc_extra_bound k e
  rw [he] at hhi hsum
  omega

/-- A blow-up with at least fourteen nonempty classes and twenty-three vertices
has a half-circle cut of cost at most nineteen, by the average over rotations. -/
private theorem exists_andArcLoss_le_fin23_of_fourteen (k : Fin 6) (hk : 2 ≤ k.val)
    (w : Fin (andOrder k.val) → ℕ) (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 19 :=
  exists_andArcLoss_le_of_average k 23 19 w hw hpos (arcAverage_numeric k hk)

end ArcAverage

private theorem dot_le_pair_totals (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    a * c + b * d ≤ (a + b - 1) * (c + d - 1) + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
    show c + 1 + (d + 1) - 1 = c + d + 1 by omega]
  nlinarith

private theorem two_mul_dot_le_of_opposite {a b c d : ℕ} (ha : a ≤ b) (hc : d ≤ c) :
    2 * (a * c + b * d) ≤ (a + b) * (c + d) := by
  have ha' : (a : ℤ) ≤ b := by exact_mod_cast ha
  have hc' : (d : ℤ) ≤ c := by exact_mod_cast hc
  have hp := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hc')
  exact_mod_cast (show 2 * ((a : ℤ) * c + b * d) ≤ (a + b) * (c + d) by nlinarith)

private theorem dot_align {a b c d budget : ℕ} (h : budget + 1 ≤ a * c + b * d)
    (hprod : (a + b) * (c + d) < 2 * (budget + 1)) :
    (a < b ↔ c < d) ∧ a ≠ b ∧ c ≠ d := by
  have hnor (ha : a ≤ b) (hc : d ≤ c) : False := by
    have := two_mul_dot_le_of_opposite ha hc
    omega
  have hrev (ha : b ≤ a) (hc : c ≤ d) : False := by
    have h' := two_mul_dot_le_of_opposite ha hc
    rw [add_comm b a, add_comm d c, add_comm (b * d) (a * c)] at h'
    omega
  refine ⟨⟨fun h' => lt_of_not_ge (fun hc => hnor h'.le hc),
    fun h' => lt_of_not_ge (fun ha => hrev ha h'.le)⟩, ?_, ?_⟩
  · intro hab
    obtain hc | hc := le_total c d
    · exact hrev hab.ge hc
    · exact hnor hab.le hc
  · intro hcd
    obtain ha | ha := le_total a b
    · exact hnor ha hcd.ge
    · exact hrev ha hcd.le

private theorem four_cycle_weight_ge {a b c d : ℕ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
    (h : a + b + c + d = 19) (hab : 19 ≤ a * b)
    (hbc : 19 ≤ b * c) (hda : 19 ≤ d * a) : 4 ≤ a := by
  by_contra! hlt
  obtain h1 | h2 | h3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  · subst a
    simp only [one_mul, mul_one] at hab hda
    omega
  · subst a
    rw [mul_comm d] at hda
    omega
  · subst a
    rw [mul_comm d] at hda
    have hb : 7 ≤ b := by omega
    have hd : 7 ≤ d := by omega
    have hp := Nat.mul_le_mul (show b ≤ 8 by omega) (show c ≤ 2 by omega)
    omega

private theorem four_cycle_pair_prod_le {a b c d : ℕ} (h : a + b + c + d = 19)
    (hc : 4 ≤ c) (hd : 4 ≤ d) (hcd : 19 ≤ c * d) :
    (a + 1) * (b + 1) ≤ 36 := by
  have hsum : (a + 1) + (b + 1) ≤ 12 := by
    by_contra! hh
    have hc' : c = 4 := by omega
    have hd' : d = 4 := by omega
    simp [hc', hd'] at hcd
  have hm := four_mul_le_sq_add (a + 1) (b + 1)
  have hh := Nat.pow_le_pow_left hsum 2
  rw [mul_assoc] at hm
  omega

private theorem sum_fin_eight (w : Fin 8 → ℕ) :
    (∑ i, w i) = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + w 7)))))) := by
  iterate 7 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_one]
  rfl

set_option maxHeartbeats 1000000 in
/-- The four half-circle cuts for eight classes have a cheap cut because
three align the opposite pairs in reverse order and one in the same order. -/
private theorem exists_andArcLoss_eight (N budget : ℕ) (w : Fin (andOrder 0) → ℕ)
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (hfour : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a + b + c + d = N - 4 →
      budget ≤ a * b → budget ≤ b * c → budget ≤ c * d → budget ≤ d * a →
      (a + 1) * (b + 1) < 2 * (budget + 1)) :
    ∃ r, andArcLoss w r ≤ budget := by
  by_contra! hn
  let x (i : Fin 4) := w (Fin.ofNat _ i.val)
  let y (i : Fin 4) := w (Fin.ofNat _ (i.val + 4))
  let u (i : Fin 4) := x i + y i - 1
  have hlu (i : Fin 4) : 0 < u i := by
    have ha : 0 < x i := hpos _
    have hb : 0 < y i := hpos _
    change 0 < x i + y i - 1
    omega
  have hu (i : Fin 4) : x i + y i = u i + 1 := by
    have := hlu i
    dsimp [u] at *
    omega
  have htotal : u 0 + u 1 + u 2 + u 3 = N - 4 := by
    have hs : x 0 + y 0 + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3) = N := by
      have h := (sum_fin_eight w).symm.trans hw
      change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + w 7)))))) = N at h
      change w 0 + w 4 + (w 1 + w 5) + (w 2 + w 6) + (w 3 + w 7) = N
      omega
    rw [hu 0, hu 1, hu 2, hu 3] at hs
    omega
  have hxp (i : Fin 4) : 0 < x i := hpos _
  have hyp (i : Fin 4) : 0 < y i := hpos _
  have hdot03 : budget + 1 ≤ x 0 * x 3 + y 0 * y 3 := by
    have h := hn 0
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 0 * w 3 + w 4 * w 7 at h
    exact h
  have hdot01 : budget + 1 ≤ x 0 * y 1 + y 0 * x 1 := by
    have h := hn 1
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 1 * w 4 + w 5 * w 0 at h
    change budget + 1 ≤ w 0 * w 5 + w 4 * w 1
    rw [mul_comm (w 0), mul_comm (w 4)]
    omega
  have hdot12 : budget + 1 ≤ x 1 * y 2 + y 1 * x 2 := by
    have h := hn 2
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 2 * w 5 + w 6 * w 1 at h
    change budget + 1 ≤ w 1 * w 6 + w 5 * w 2
    rw [mul_comm (w 1), mul_comm (w 5)]
    omega
  have hdot23 : budget + 1 ≤ x 2 * y 3 + y 2 * x 3 := by
    have h := hn 3
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 3 * w 6 + w 7 * w 2 at h
    change budget + 1 ≤ w 2 * w 7 + w 6 * w 3
    rw [mul_comm (w 2), mul_comm (w 6)]
    omega
  have hup (i j : Fin 4) (h : budget + 1 ≤ x i * y j + y i * x j) :
      budget ≤ u i * u j := by
    have hp := dot_le_pair_totals (x i) (y i) (y j) (x j) (hxp i) (hyp i) (hyp j) (hxp j)
    rw [add_comm (y j)] at hp
    change _ ≤ u i * u j + 1 at hp
    omega
  have hp03 : budget ≤ u 0 * u 3 := by
    have hp := dot_le_pair_totals (x 0) (y 0) (x 3) (y 3) (hxp _) (hyp _) (hxp _) (hyp _)
    change _ ≤ u 0 * u 3 + 1 at hp
    omega
  have hp01 := hup 0 1 hdot01
  have hp12 := hup 1 2 hdot12
  have hp23 := hup 2 3 hdot23
  have hp30 : budget ≤ u 3 * u 0 := by rwa [mul_comm]
  have hp32 : budget ≤ u 3 * u 2 := by rwa [mul_comm]
  have hp21 : budget ≤ u 2 * u 1 := by rwa [mul_comm]
  have hp10 : budget ≤ u 1 * u 0 := by rwa [mul_comm]
  have hsign03 := dot_align hdot03 (by
    rw [hu, hu]
    exact hfour _ _ _ _ (hlu 0) (hlu 3) (hlu 2) (hlu 1) (by omega) hp03 hp32 hp21 hp10)
  have hsign01 := dot_align hdot01 (by
    rw [add_comm (y 1), hu, hu]
    exact hfour _ _ _ _ (hlu 0) (hlu 1) (hlu 2) (hlu 3) htotal hp01 hp12 hp23 hp30)
  have hsign12 := dot_align hdot12 (by
    rw [add_comm (y 2), hu, hu]
    exact hfour _ _ _ _ (hlu 1) (hlu 2) (hlu 3) (hlu 0) (by omega) hp12 hp23 hp30 hp01)
  have hsign23 := dot_align hdot23 (by
    rw [add_comm (y 3), hu, hu]
    exact hfour _ _ _ _ (hlu 2) (hlu 3) (hlu 0) (hlu 1) (by omega) hp23 hp30 hp01 hp12)
  omega

private theorem exists_andArcLoss_le_fin23_eight (w : Fin (andOrder 0) → ℕ)
    (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 19 := by
  apply exists_andArcLoss_eight 23 19 w hw hpos
  intro a b c d ha hb hc hd h hab hbc hcd hda
  have hc' := four_cycle_weight_ge ⟨hc, hd, ha, hb⟩ (by omega) hcd hda hbc
  have hd' := four_cycle_weight_ge ⟨hd, ha, hb, hc⟩ (by omega) hda hab hcd
  exact (four_cycle_pair_prod_le h hc' hd' hcd).trans_lt (by decide)

section

open scoped Classical

private noncomputable def fiberCount {V W : Type*} [Fintype V] (f : V → W) (i : W) : ℕ :=
  (univ.filter fun x => f x = i).card

private theorem sum_comp_fiberCount {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (h : W → ℕ) :
    (∑ x, h (f x)) = ∑ i, fiberCount f i * h i := by
  rw [← Finset.sum_fiberwise (univ : Finset V) f (fun x => h (f x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (∑ x ∈ (univ : Finset V).filter (fun x => f x = i), h (f x))
        = ∑ _x ∈ (univ : Finset V).filter (fun x => f x = i), h i :=
      Finset.sum_congr rfl fun x hx => congrArg h (Finset.mem_filter.mp hx).2
    _ = fiberCount f i * h i := by simp [fiberCount]

private theorem sum_matrix_fiberCount {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (h : W → W → ℕ) :
    (∑ x, ∑ y, h (f x) (f y)) =
      ∑ i, ∑ j, fiberCount f i * fiberCount f j * h i j := by
  calc
    (∑ x, ∑ y, h (f x) (f y)) =
        ∑ x, ∑ j, fiberCount f j * h (f x) j :=
      Finset.sum_congr rfl fun x _ => sum_comp_fiberCount f (h (f x))
    _ = ∑ i, fiberCount f i * (∑ j, fiberCount f j * h i j) :=
      sum_comp_fiberCount f (fun i => ∑ j, fiberCount f j * h i j)
    _ = _ := by simp_rw [Finset.mul_sum, Nat.mul_assoc]

private theorem min_window_of_neighbor_degrees {V : Type*} [Fintype V] (k : ℕ)
    (G : SimpleGraph V) (d : ℕ)
    (f : V → Fin (andOrder k)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (hd : ∀ x, d ≤ G.degree x) (i : Fin (andOrder k)) :
    d ≤ andWindow (fiberCount f) i := by
  obtain ⟨x, hx⟩ := hf (i - cyc (k + 3))
  have hy (y : V) (hxy : G.Adj x y) :
      ∃ j : Fin (k + 3), f y = i + cyc j.val := by
    have ⟨hlo, hhi⟩ := he x y hxy
    let j : Fin (k + 3) := ⟨(f y - f x).val - (k + 3), by omega⟩
    refine ⟨j, ?_⟩
    have hdiff : f y - f x = cyc (k + 3) + cyc j.val := by
      rw [← cyc_add, show k + 3 + j.val = (f y - f x).val by dsimp [j]; omega, cyc_val]
    have heq := congrArg (· + f x) hdiff
    rw [sub_add_cancel, hx] at heq
    calc
      f y = cyc (k + 3) + cyc j.val + (i - cyc (k + 3)) := heq
      _ = i + cyc j.val := by abel
  calc
    d ≤ G.degree x := hd x
    _ = ∑ y : V, if G.Adj x y then 1 else 0 := by
      rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    _ ≤ ∑ y : V, ∑ j : Fin (k + 3), if f y = i + cyc j.val then 1 else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : G.Adj x y
      · obtain ⟨j, hj⟩ := hy y hxy
        have hsingle : (if f y = i + cyc j.val then (1 : ℕ) else 0) ≤
            ∑ j : Fin (k + 3), if f y = i + cyc j.val then (1 : ℕ) else 0 :=
          (Finset.single_le_sum (s := (univ : Finset (Fin (k + 3))))
            (f := fun j => if f y = i + cyc j.val then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        rw [if_pos hj] at hsingle
        simpa only [if_pos hxy] using hsingle
      · simp [hxy]
    _ = andWindow (fiberCount f) i := by
      rw [Finset.sum_comm]
      unfold andWindow
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_boole]
      simp only [Nat.cast_id, fiberCount]
      congr 1
      ext z
      simp

/-- A cyclic Andrásfai template of degree `k+3` can receive a surjective
homomorphism from a graph of minimum degree `d` only if the average weighted
template degree is at least `d`. -/
private theorem andrasfai_degree_bound {V : Type*} [Fintype V] (k : ℕ)
    (G : SimpleGraph V) (d : ℕ)
    (f : V → Fin (andOrder k)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (hd : ∀ x, d ≤ G.degree x) :
    andOrder k * d ≤ (k + 3) * Fintype.card V := by
  have hsum : ∑ i, fiberCount f i = Fintype.card V := by
    simpa using (sum_comp_fiberCount f (fun _ => 1)).symm
  calc
    andOrder k * d = ∑ _i : Fin (andOrder k), d := by simp
    _ ≤ ∑ i, andWindow (fiberCount f) i :=
      Finset.sum_le_sum fun i _ => min_window_of_neighbor_degrees k G d f hf he hd i
    _ = (k + 3) * Fintype.card V := by rw [sum_windows, hsum]

private theorem val_sub_of_le {k : ℕ} {i j : Fin (andOrder k)} (h : i ≤ j) :
    (j - i).val = j.val - i.val := by
  have hij : i.val ≤ j.val := h
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub, show andOrder k - i.val + j.val = (j.val - i.val) + andOrder k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem exists_cut_of_andrasfai_map_using {V : Type*} [Fintype V]
    (k : Fin 6) (G : SimpleGraph V) (d b : ℕ)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, d ≤ G.degree x)
    (harc : ∀ w : Fin (andOrder k.val) → ℕ, (∑ i, w i) = Fintype.card V →
      (∀ i, 0 < w i) → (∀ i, d ≤ andWindow w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  let w := fiberCount f
  have hw : ∑ i, w i = Fintype.card V := by
    have h := sum_comp_fiberCount f (fun _ => 1)
    simpa [w] using h.symm
  have hpos (i : Fin (andOrder k.val)) : 0 < w i := by
    obtain ⟨x, hx⟩ := hf i
    unfold w fiberCount
    refine Finset.card_pos.mpr ⟨x, ?_⟩
    simp [hx]
  obtain ⟨r, hr⟩ := harc w hw hpos (min_window_of_neighbor_degrees k G d f hf he hd)
  let g (x : V) := f x - r
  let c (x : V) : Bool := decide ((g x).val < andOrder k.val / 2)
  let forward (x y : V) : ℕ := if G.Adj x y ∧ g x < g y ∧ c x = c y then 1 else 0
  let kernel (i j : Fin (andOrder k.val)) : ℕ :=
    if k.val + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k.val + 3) ∧
      (i.val < andOrder k.val / 2 ↔ j.val < andOrder k.val / 2) then 1 else 0
  have he' (x y : V) (hxy : G.Adj x y) : andAdjacent (g x) (g y) := by
    simpa [andAdjacent, g, sub_sub_sub_cancel_right] using he x y hxy
  have hs (x y : V) :
      (if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = forward x y + forward y x := by
    by_cases hxy : G.Adj x y
    · have hne : g x ≠ g y := by
        intro heq
        have h := (he' x y hxy).1
        rw [heq, sub_self, Fin.val_zero] at h
        omega
      obtain hlt | hgt := lt_or_gt_of_ne hne
      · simp [forward, hxy, hxy.symm, hlt, not_lt_of_gt hlt]
      · simp [forward, hxy, hxy.symm, hgt, not_lt_of_gt hgt, eq_comm (a := c y)]
    · have hyx : ¬ G.Adj y x := fun hyx => hxy hyx.symm
      simp [forward, hxy, hyx]
  have hm (x y : V) : forward x y ≤ kernel (g x) (g y) := by
    by_cases h : G.Adj x y ∧ g x < g y ∧ c x = c y
    · have he'' := he' x y h.1
      unfold andAdjacent at he''
      rw [val_sub_of_le h.2.1.le] at he''
      have hc : (g x).val < andOrder k.val / 2 ↔ (g y).val < andOrder k.val / 2 := by
        simpa [c] using h.2.2
      simp [forward, kernel, h, he''.1, he''.2, hc]
    · simp [forward, h]
  have fibers (i : Fin (andOrder k.val)) : fiberCount g i = w (i + r) := by
    unfold fiberCount w
    congr 1
    ext x
    simp [g, sub_eq_iff_eq_add]
  have hforward : (∑ x, ∑ y, forward x y) ≤ andArcLoss w r := by
    calc
      (∑ x, ∑ y, forward x y) ≤ ∑ x, ∑ y, kernel (g x) (g y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hm x y
      _ = ∑ i, ∑ j, fiberCount g i * fiberCount g j * kernel i j :=
        sum_matrix_fiberCount g kernel
      _ = andArcLoss w r := by
        simp only [andArcLoss, kernel, fibers]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split <;> simp
  refine ⟨c, ?_⟩
  simp_rw [hs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => forward y x)]
  omega

private theorem exists_cut_of_andrasfai_map_card22 {V : Type*} [Fintype V] (k : Fin 2)
    (G : SimpleGraph V) (hcard : Fintype.card V = 22)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, 8 ≤ G.degree x) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 :=
  exists_cut_of_andrasfai_map_using (k.castLE (by decide : 2 ≤ 6)) G 8 16 f hf he hd fun w hw _ =>
    exists_andArcLoss_le_fin22 k w (hcard ▸ hw)

/-- A weighted arc bound valid for all nonempty fibers gives a cut in any graph
with a surjective adjacency-preserving map to the template. -/
private theorem exists_cut_of_andrasfai_map_of_weighted_cut {V : Type*} [Fintype V]
    (k : Fin 6) (G : SimpleGraph V) (b : ℕ)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (harc : ∀ w : Fin (andOrder k.val) → ℕ, (∑ i, w i) = Fintype.card V →
      (∀ i, 0 < w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b :=
  exists_cut_of_andrasfai_map_using k G 0 b f hf he (fun _ => Nat.zero_le _) fun w hw hp _ =>
    harc w hw hp

end

private def pentagonColor (r i : Fin 5) : Bool :=
  decide (i - r = 2 ∨ i - r = 4)

private theorem pentagonColor_eq_of_adj :
    ∀ r i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      (pentagonColor r i = pentagonColor r j ↔
        (i = r ∧ j = r + 1) ∨ (j = r ∧ i = r + 1)) := by
  decide +kernel

private theorem pentagonColor_coverage :
    ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      (∑ r : Fin 5, if pentagonColor r i = pentagonColor r j then (1 : ℕ) else 0) = 1 := by
  decide +kernel

section

open scoped Classical

private theorem ordered_sum_eq_twice_edge_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, ← Finset.sum_product']
  rfl

/-- A graph mapped into the pentagon has a cut losing at most one fifth
of its edges, rounded down. -/
private theorem exists_cut_of_pentagon_map_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (b : ℕ) (he : G.edgeFinset.card ≤ 5 * b + 4) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  let loss (r : Fin 5) := ∑ x : V, ∑ y : V,
    if G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y) then (1 : ℕ) else 0
  have hsum : (∑ r, loss r) = 2 * G.edgeFinset.card := by
    dsimp only [loss]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [← ordered_sum_eq_twice_edge_card G]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · simpa [hxy] using pentagonColor_coverage (f x) (f y) (hf x y hxy)
    · simp [hxy]
  have hex : ∃ r, loss r ≤ 2 * b := by
    by_contra! h
    have heven (r : Fin 5) : ∃ m, loss r = 2 * m := by
      let M : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
          symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, hxy.2.symm⟩⟩
          loopless := ⟨fun x hx => G.loopless.irrefl x hx.1⟩ }
      refine ⟨_, Eq.trans ?_ (ordered_sum_eq_twice_edge_card M)⟩
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
      · simp [M, hxy]
      · simp [M, hxy]
    have hlow : 5 * (2 * b + 2) ≤ ∑ r, loss r := by
      calc
        5 * (2 * b + 2) = ∑ _r : Fin 5, (2 * b + 2) := by simp
        _ ≤ ∑ r, loss r := by
          refine Finset.sum_le_sum fun r _ => ?_
          obtain ⟨m, hm⟩ := heven r
          have hr := h r
          omega
    omega
  obtain ⟨r, hr⟩ := hex
  exact ⟨fun x => pentagonColor r (f x), hr⟩

private theorem exists_cut_of_pentagon_map_width {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (width : ℕ) (hv : 2 * Fintype.card V < 5 * (width + 1)) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
      2 * (width ^ 2 / 4) := by
  let w := fiberCount f
  have hw : ∑ i, w i = Fintype.card V := by
    simpa [w] using (sum_comp_fiberCount f (fun _ => 1)).symm
  have hex : ∃ r, w r + w (r + 1) ≤ width := by
    by_contra! h
    have hs : 5 * (width + 1) ≤ ∑ r : Fin 5, (w r + w (r + 1)) := by
      calc
        5 * (width + 1) = ∑ _r : Fin 5, (width + 1) := by simp
        _ ≤ ∑ r, (w r + w (r + 1)) := Finset.sum_le_sum fun r _ => h r
    rw [Finset.sum_add_distrib] at hs
    have hshift : (∑ r, w (r + 1)) = ∑ r, w r := Equiv.sum_comp (Equiv.addRight 1) w
    rw [hshift, hw] at hs
    omega
  obtain ⟨r, hr⟩ := hex
  have hprod : w r * w (r + 1) ≤ width ^ 2 / 4 := by
    have hle : 0 ≤ (w r : ℤ) := by positivity
    have hle' : 0 ≤ (w (r + 1) : ℤ) := by positivity
    have hsum : (w r : ℤ) + (w (r + 1) : ℤ) ≤ width := by exact_mod_cast hr
    have haux : 4 * ((w r : ℤ) * (w (r + 1) : ℤ)) ≤ (width : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((w r : ℤ) - (w (r + 1) : ℤ)),
        mul_nonneg (sub_nonneg.mpr hsum)
          (show 0 ≤ (width : ℤ) + (w r : ℤ) + (w (r + 1) : ℤ) by positivity)]
    have hnat : 4 * (w r * w (r + 1)) ≤ width ^ 2 := by exact_mod_cast haux
    omega
  let h (i j : Fin 5) : ℕ :=
    (if i = r ∧ j = r + 1 then 1 else 0) + (if i = r + 1 ∧ j = r then 1 else 0)
  refine ⟨fun x => pentagonColor r (f x), ?_⟩
  calc
    (∑ x, ∑ y, if G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
          then (1 : ℕ) else 0) ≤ ∑ x, ∑ y, h (f x) (f y) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
      · have hc := (pentagonColor_eq_of_adj r (f x) (f y) (hf x y hxy.1)).mp hxy.2
        rw [if_pos hxy]
        rcases hc with hc | hc <;> simp [h, hc]
      · simp [hxy]
    _ = 2 * (w r * w (r + 1)) := by
      rw [sum_matrix_fiberCount]
      change (∑ i, ∑ j, w i * w j * h i j) = _
      have one (a b : Fin 5) :
          (∑ i, ∑ j, w i * w j * (if i = a ∧ j = b then 1 else 0)) = w a * w b := by
        calc
          (∑ i, ∑ j, w i * w j * (if i = a ∧ j = b then 1 else 0)) =
              ∑ i, if i = a then w i * w b else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = a <;> simp [hi, mul_ite]
          _ = _ := by simp
      simp_rw [h, Nat.mul_add, Finset.sum_add_distrib]
      rw [one, one, two_mul, Nat.mul_comm (w (r + 1))]
    _ ≤ 2 * (width ^ 2 / 4) := by omega

private theorem exists_cut_of_pentagon_map_card22 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (hv : Fintype.card V ≤ 22) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 :=
  exists_cut_of_pentagon_map_width G f hf 8 (by omega)

end
end AndrasfaiWeightsSection

namespace ArcEleven
open Finset
open scoped BigOperators

/-!
Weighted cuts of the eleven-class Andrásfai template. The finite check assigns
private class sizes and can stop as soon as a cut works for every completion.
-/

open Finset
open scoped BigOperators


private def base (n : ℕ) : ℕ := max 1 n

private def degreeBound (a b : ℕ) : ℕ := if a = 0 then b else 0

private def pairFree (a b : ℕ) : Prop := a = 0 ∧ b = 0

private instance (a b : ℕ) : Decidable (pairFree a b) := by
  unfold pairFree
  infer_instance

private def jointFree (a : Fin 11 → ℕ) (r : Fin 11) : Prop :=
  pairFree (a (0 + r)) (a (4 + r)) ∨ pairFree (a (5 + r)) (a (9 + r)) ∨
    pairFree (a (5 + r)) (a (10 + r)) ∨ pairFree (a (6 + r)) (a (10 + r))

private instance (a : Fin 11 → ℕ) (r : Fin 11) : Decidable (jointFree a r) := by
  unfold jointFree
  infer_instance

private def maxDegree (a : Fin 11 → ℕ) (r : Fin 11) : ℕ :=
  let b := base ∘ a
  max (degreeBound (a (0 + r)) (b (4 + r))) <|
  max (degreeBound (a (4 + r)) (b (0 + r))) <|
  max (degreeBound (a (5 + r)) (b (9 + r) + b (10 + r))) <|
  max (degreeBound (a (9 + r)) (b (5 + r))) <|
  max (degreeBound (a (6 + r)) (b (10 + r)))
    (degreeBound (a (10 + r)) (b (5 + r) + b (6 + r)))

private def weightedCost (w : Fin 11 → ℕ) (r : Fin 11) : ℕ :=
  w (0 + r) * w (4 + r) + w (5 + r) * w (9 + r) +
    w (5 + r) * w (10 + r) + w (6 + r) * w (10 + r)

private def upperBound (a : Fin 11 → ℕ) (r : Fin 11) (reserve : ℕ) : ℕ :=
  weightedCost (base ∘ a) r + reserve * maxDegree a r +
    if jointFree a r then reserve ^ 2 / 4 else 0

private theorem six_entries_le (e : Fin 11 → ℕ) (r : Fin 11) :
    e (0 + r) + e (4 + r) + e (5 + r) + e (9 + r) + e (6 + r) + e (10 + r) ≤
      ∑ i, e i := by
  have hs := Finset.sum_le_sum_of_subset
    (show ({0, 4, 5, 9, 6, 10} : Finset (Fin 11)) ⊆ univ from subset_univ _)
    (f := fun i => e (i + r))
  have hr : (∑ i, e (i + r)) = ∑ i, e i := Equiv.sum_comp (Equiv.addRight r) e
  rw [hr] at hs
  simpa [Finset.sum_insert, add_assoc, add_left_comm, add_comm] using hs

private theorem upperBound_sound (w a : Fin 11 → ℕ) (r : Fin 11)
    (hpos : ∀ i, 0 < w i) (ha : ∀ i, a i ≠ 0 → a i = w i) :
    weightedCost w r ≤ upperBound a r ((∑ i, w i) - ∑ i, base (a i)) := by
  let b (i : Fin 11) := base (a i)
  let e (i : Fin 11) := w i - b i
  let R := (∑ i, w i) - ∑ i, b i
  let M := maxDegree a r
  have hp (i : Fin 11) : 1 ≤ w i := by have := hpos i; omega
  have hb (i : Fin 11) : b i ≤ w i := by
    by_cases hi : a i = 0
    · simpa [b, base, hi] using hp i
    · simp only [b, base, ha i hi, max_eq_right (hp i), le_refl]
  have hparts (i : Fin 11) : w i = b i + e i := (Nat.add_sub_of_le (hb i)).symm
  have he (i : Fin 11) (hi : a i ≠ 0) : e i = 0 := by
    simp only [e, b, base, ha i hi, max_eq_right (hp i), Nat.sub_self]
  have hsum : ∑ i, e i = R := sum_tsub_distrib _ (fun i _ => hb i)
  have hR := (six_entries_le e r).trans_eq hsum
  have hterm (i : Fin 11) (v : ℕ) (hle : degreeBound (a i) v ≤ M) : e i * v ≤ e i * M := by
    by_cases hi : a i = 0
    · exact Nat.mul_le_mul_left (e i) (by simpa [degreeBound, hi] using hle)
    · simp [he i hi]
  have hl0 := hterm (0 + r) (b (4 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl4 := hterm (4 + r) (b (0 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl5 := hterm (5 + r) (b (9 + r) + b (10 + r))
    (by dsimp [M, maxDegree, b]; omega)
  have hl9 := hterm (9 + r) (b (5 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl6 := hterm (6 + r) (b (10 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl10 := hterm (10 + r) (b (5 + r) + b (6 + r))
    (by dsimp [M, maxDegree, b]; omega)
  have hlin : e (0 + r) * b (4 + r) + e (4 + r) * b (0 + r) +
      e (5 + r) * (b (9 + r) + b (10 + r)) + e (9 + r) * b (5 + r) +
      e (6 + r) * b (10 + r) + e (10 + r) * (b (5 + r) + b (6 + r)) ≤ R * M := by
    have hh := Nat.mul_le_mul_right M hR
    simp only [add_mul] at hh
    omega
  have hquad : weightedCost e r ≤ if jointFree a r then R ^ 2 / 4 else 0 := by
    by_cases hj : jointFree a r
    · rw [if_pos hj, Nat.le_div_iff_mul_le (by decide)]
      let p := e (0 + r) + e (5 + r) + e (6 + r)
      let q := e (4 + r) + e (9 + r) + e (10 + r)
      have hpq : p + q ≤ R := by dsimp [p, q]; omega
      have hterm : weightedCost e r ≤ p * q := by
        unfold weightedCost p q
        nlinarith
      calc
        weightedCost e r * 4 ≤ p * q * 4 := Nat.mul_le_mul_right 4 hterm
        _ ≤ (p + q) ^ 2 := by simpa only [Nat.mul_comm _ 4, ← Nat.mul_assoc]
          using four_mul_le_sq_add p q
        _ ≤ R ^ 2 := Nat.pow_le_pow_left hpq 2
    · rw [if_neg hj]
      have hz (i j : Fin 11) (h : ¬pairFree (a i) (a j)) : e i * e j = 0 := by
        by_cases hi : a i = 0
        · have hj' : a j ≠ 0 := fun hz => h ⟨hi, hz⟩
          rw [he j hj', mul_zero]
        · rw [he i hi, zero_mul]
      unfold weightedCost
      rw [hz _ _ (fun hh => hj (Or.inl hh)),
        hz _ _ (fun hh => hj (Or.inr (Or.inl hh))),
        hz _ _ (fun hh => hj (Or.inr (Or.inr (Or.inl hh)))),
        hz _ _ (fun hh => hj (Or.inr (Or.inr (Or.inr hh))))]
  change weightedCost w r ≤ weightedCost b r + R * M +
    (if jointFree a r then R ^ 2 / 4 else 0)
  have hdecomp : weightedCost w r = weightedCost b r +
      (e (0 + r) * b (4 + r) + e (4 + r) * b (0 + r) +
        e (5 + r) * (b (9 + r) + b (10 + r)) + e (9 + r) * b (5 + r) +
        e (6 + r) * b (10 + r) + e (10 + r) * (b (5 + r) + b (6 + r))) +
      weightedCost e r := by
    unfold weightedCost
    conv_lhs => simp only [hparts]
    ring
  omega

private def candidateCut (N budget : ℕ) (a : Fin 11 → ℕ) : Bool :=
  (List.finRange 11).any fun r => decide (upperBound a r (N - ∑ i, base (a i)) ≤ budget)

private def check (N budget cap : ℕ) (a : Fin 11 → ℕ) (todo : List (Fin 11)) : Bool :=
  let reserve := N - ∑ i, base (a i)
  if todo.length * cap < reserve then true
  else if candidateCut N budget a then true
  else match todo with
    | [] => false
    | i :: more => (List.range (min reserve cap + 1)).all fun v =>
        check N budget cap (Function.update a i (v + 1)) more
termination_by structural todo

set_option maxHeartbeats 1000000 in
private theorem check_sound (N budget cap : ℕ) (w a : Fin 11 → ℕ) (todo : List (Fin 11))
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ cap + 1)
    (hfix : ∀ i, a i ≠ 0 → a i = w i) (hzero : ∀ i, a i = 0 ↔ i ∈ todo)
    (hnd : todo.Nodup) (hcheck : check N budget cap a todo = true) :
    ∃ r, weightedCost w r ≤ budget := by
  let R := N - ∑ i, base (a i)
  let e (i : Fin 11) := w i - base (a i)
  have hp (i : Fin 11) : 1 ≤ w i := by have := hpos i; omega
  have hb (i : Fin 11) : base (a i) ≤ w i := by
    by_cases hi : a i = 0
    · simpa [base, hi] using hp i
    · simp [base, hfix i hi, max_eq_right (hp i)]
  have he : ∑ i, e i = R := by
    unfold R e
    rw [sum_tsub_distrib _ (fun i _ => hb i), hw]
  have hR : R ≤ todo.length * cap := by
    calc
      R = ∑ i, e i := he.symm
      _ ≤ ∑ i, if i ∈ todo.toFinset then cap else 0 := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : a i = 0
        · simp [List.mem_toFinset, (hzero i).mp hi, e, hi, base]
          have := hcap i
          omega
        · simp [e, base, hfix i hi, max_eq_right (hp i)]
      _ = todo.length * cap := by
        rw [← sum_filter]
        have hf : (univ.filter fun i => i ∈ todo.toFinset) = todo.toFinset := by
          ext i
          simp
        rw [hf, sum_const, Nat.nsmul_eq_mul, List.toFinset_card_of_nodup hnd]
  have hex (hc : candidateCut N budget a = true) : ∃ r, weightedCost w r ≤ budget := by
    obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hc
    have hu := upperBound_sound w a r hpos hfix
    rw [hw] at hu
    exact ⟨r, hu.trans (of_decide_eq_true hr)⟩
  by_cases hc : candidateCut N budget a = true
  · exact hex hc
  have hrec := hcheck
  rw [check.eq_def, if_neg (Nat.not_lt_of_ge hR), if_neg hc] at hrec
  cases todo with
  | nil => simp at hrec
  | cons i more =>
    have haz : a i = 0 := (hzero i).mpr (by simp)
    have hiR : w i - 1 ≤ R := by
      rw [← he]
      have hh := single_le_sum (s := (univ : Finset (Fin 11))) (f := e)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [e, haz, base] using hh
    have hv : w i - 1 ∈ List.range (min R cap + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (le_min hiR (by have := hcap i; omega)))
    have hchild := List.all_eq_true.mp hrec _ hv
    rw [Nat.sub_add_cancel (hpos i)] at hchild
    have hno : i ∉ more := (List.nodup_cons.mp hnd).1
    refine check_sound N budget cap w (Function.update a i (w i)) more hw hpos hcap ?_ ?_
      (List.nodup_cons.mp hnd).2 hchild
    · intro j hj
      by_cases hij : j = i
      · simp [hij]
      · simp only [Function.update_of_ne hij] at hj ⊢
        exact hfix j hj
    · intro j
      by_cases hij : j = i
      · simp [hij, (hpos i).ne', hno]
      · simp [hzero, hij]
termination_by todo.length

private def remainingClasses : List (Fin 11) := [4, 5, 6, 9, 10, 1, 2, 3, 7, 8]

private def checkTop (N budget cap : ℕ) : Bool :=
  check N budget cap (fun i => if i = 0 then cap + 1 else 0) remainingClasses

private theorem remainingClasses_correct : remainingClasses.Nodup ∧
    ∀ i : Fin 11, i ≠ 0 ↔ i ∈ remainingClasses := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem exists_cut_of_checkedTop (N budget : ℕ) (w : Fin 11 → ℕ)
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (hcheck : ∀ cap ≤ N - 11, checkTop N budget cap = true) :
    ∃ r, andArcLoss (k := 1) w r ≤ budget := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (univ : Finset (Fin 11)) w univ_nonempty
  let u (i : Fin 11) := w (i + t)
  let cap := u 0 - 1
  have ht0 : w t = u 0 := by simp [u]
  have hcap (i : Fin 11) : u i ≤ cap + 1 := by
    have hp := hpos t
    have hmax := ht (i + t) (mem_univ _)
    change u i ≤ w t at hmax
    omega
  have hu : ∑ i, u i = N := (Equiv.sum_comp (Equiv.addRight t) w).trans hw
  have hcapN : cap ≤ N - 11 := by
    calc
      cap ≤ ∑ i, (u i - 1) := single_le_sum (s := (univ : Finset (Fin 11)))
        (f := fun i => u i - 1) (fun _ _ => Nat.zero_le _) (mem_univ 0)
      _ = N - 11 := by
        rw [sum_tsub_distrib _ (fun i _ => hpos (i + t))]
        simp [hu]
  let a (i : Fin 11) := if i = 0 then cap + 1 else 0
  have ha (i : Fin 11) (hi : a i ≠ 0) : a i = u i := by
    have h0 : i = 0 := by by_contra hn; simp [a, hn] at hi
    subst i
    have hp := hpos t
    simp only [a, if_pos rfl, cap]
    omega
  have hz (i : Fin 11) : a i = 0 ↔ i ∈ remainingClasses := by
    rw [← remainingClasses_correct.2]
    by_cases hi : i = 0 <;> simp [a, hi]
  obtain ⟨r, hr⟩ := check_sound N budget cap u a remainingClasses hu (fun i => hpos (i + t))
    hcap ha hz remainingClasses_correct.1 (hcheck cap hcapN)
  refine ⟨r + t, ?_⟩
  calc
    andArcLoss (k := 1) w (r + t) = weightedCost w (r + t) :=
      andArcLoss_eleven_formula w (r + t)
    _ ≤ budget := by simpa only [weightedCost, u, add_assoc] using hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem checked23 (cap : Fin 13) : checkTop 23 19 cap.val = true := by
  fin_cases cap <;> decide +kernel

private theorem andArcLoss_eleven_fin23 (w : Fin 11 → ℕ) (hw : ∑ i, w i = 23)
    (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss (k := 1) w r ≤ 19 :=
  exists_cut_of_checkedTop 23 19 w hw hpos
    (fun cap hc => checked23 ⟨cap, by omega⟩)
end ArcEleven

section GrotzschSection
open Finset SimpleGraph
open scoped BigOperators

/-!
The Grötzsch graph, with the vertex weights of Häggkvist's construction, gives
a minimum-degree obstruction for candidate extremal graphs on 23 vertices.
-/

open Finset SimpleGraph
open scoped BigOperators


/-- Adjacency in the Mycielskian of the pentagon. The vertices (0,dots,4) are
the original pentagon, (5,dots,9) are its shadows, and (10) is the apex. -/
private def grotzschAdj (i j : Fin 11) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if b = 10 then decide (5 ≤ a ∧ a < 10)
  else if a < 5 then decide ((a + 1) % 5 = b % 5 ∨ (b % 5 + 1) % 5 = a)
  else false

private def weight (i : Fin 11) : ℕ :=
  if i.val < 5 then 3 else if i.val < 10 then 2 else 4

private theorem sum_weight : ∑ i : Fin 11, weight i = 29 := by
  decide +kernel


private lemma eq_one_or_zero_g {a : ℕ} (h : a ≤ 1) : a = 1 ∨ a = 0 := by omega
private lemma zero_of_eq_one_add_le_g {a b : ℕ} (ha : a = 1) (h : a + b ≤ 1) : b = 0 := by omega
private lemma five_cycle_le_two_g {a b c d e : ℕ}
    (h1 : a + b ≤ 1) (h2 : b + c ≤ 1) (h3 : c + d ≤ 1) (h4 : d + e ≤ 1) (h5 : e + a ≤ 1) :
    a + b + c + d + e ≤ 2 := by
  by_cases ha : a = 0 <;> omega

private lemma cycle_case_bound_g (xa xb xc xd xe ya yb yc yd ye : ℕ)
    (ha : xa = 1) (hya : ya ≤ 1)
    (eab : xa + xb ≤ 1) (eae : xa + xe ≤ 1) (ecd : xc + xd ≤ 1)
    (eyb : yb + xa ≤ 1) (eye : ye + xa ≤ 1)
    (eyd_c : yd + xc ≤ 1) (eyc_d : yc + xd ≤ 1) :
    3 * (xa + xb + xc + xd + xe) + 2 * (ya + yb + yc + yd + ye) ≤ 10 := by
  have hxb : xb = 0 := zero_of_eq_one_add_le_g ha eab
  have hxe : xe = 0 := zero_of_eq_one_add_le_g ha eae
  have hyb : yb = 0 := zero_of_eq_one_add_le_g ha (Nat.add_comm xa yb ▸ eyb)
  have hye : ye = 0 := zero_of_eq_one_add_le_g ha (Nat.add_comm xa ye ▸ eye)
  rw [ha, hxb, hxe, hyb, hye]
  by_cases hxc : xc = 0 <;> omega

private theorem independent_weight_le :
    ∀ s : Fin 11 → Bool,
      (∀ i j, s i = true → s j = true → grotzschAdj i j = false) →
      (∑ i : Fin 11, if s i then weight i else 0) ≤ 10 := by
  intro s hs
  let x (i : Fin 11) : ℕ := if s i then 1 else 0
  have hx (i : Fin 11) : x i ≤ 1 := by dsimp [x]; split_ifs <;> omega
  have he (i j : Fin 11) (hadj : grotzschAdj i j = true) : x i + x j ≤ 1 := by
    dsimp [x]
    cases hi : s i <;> cases hj : s j <;> simp
    exact Bool.noConfusion ((hs i j hi hj).symm.trans hadj)
  have hterm (i : Fin 11) : (if s i then weight i else 0) = weight i * x i := by
    dsimp [x]; cases s i <;> simp
  have hsum : (∑ i : Fin 11, if s i then weight i else 0) =
      3 * (x 0 + x 1 + x 2 + x 3 + x 4) + 2 * (x 5 + x 6 + x 7 + x 8 + x 9) + 4 * x 10 := by
    simp_rw [hterm]
    iterate 10 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_one]
    change weight 0 * x 0 + (weight 1 * x 1 + (weight 2 * x 2 + (weight 3 * x 3 +
      (weight 4 * x 4 + (weight 5 * x 5 + (weight 6 * x 6 + (weight 7 * x 7 +
      (weight 8 * x 8 + (weight 9 * x 9 + weight 10 * x 10))))))))) = _
    have w0 : weight 0 = 3 := rfl; have w1 : weight 1 = 3 := rfl; have w2 : weight 2 = 3 := rfl
    have w3 : weight 3 = 3 := rfl; have w4 : weight 4 = 3 := rfl
    have w5 : weight 5 = 2 := rfl; have w6 : weight 6 = 2 := rfl; have w7 : weight 7 = 2 := rfl
    have w8 : weight 8 = 2 := rfl; have w9 : weight 9 = 2 := rfl; have w10 : weight 10 = 4 := rfl
    rw [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]
    ring
  rw [hsum]
  have e01 := he 0 1 (by decide); have e12 := he 1 2 (by decide); have e23 := he 2 3 (by decide)
  have e34 := he 3 4 (by decide); have e40 := he 4 0 (by decide)
  have e51 := he 5 1 (by decide); have e54 := he 5 4 (by decide)
  have e60 := he 6 0 (by decide); have e62 := he 6 2 (by decide)
  have e71 := he 7 1 (by decide); have e73 := he 7 3 (by decide)
  have e82 := he 8 2 (by decide); have e84 := he 8 4 (by decide)
  have e93 := he 9 3 (by decide); have e90 := he 9 0 (by decide)
  have ea5 := he 10 5 (by decide); have ea6 := he 10 6 (by decide); have ea7 := he 10 7 (by decide)
  have ea8 := he 10 8 (by decide); have ea9 := he 10 9 (by decide)
  rcases eq_one_or_zero_g (hx 10) with h10 | h10
  · rw [h10, zero_of_eq_one_add_le_g h10 ea5, zero_of_eq_one_add_le_g h10 ea6,
        zero_of_eq_one_add_le_g h10 ea7, zero_of_eq_one_add_le_g h10 ea8,
        zero_of_eq_one_add_le_g h10 ea9]
    have hc := five_cycle_le_two_g e01 e12 e23 e34 e40
    omega
  · rw [h10, mul_zero, add_zero]
    rcases eq_one_or_zero_g (hx 0) with hx0 | hx0
    · exact cycle_case_bound_g _ _ _ _ _ _ _ _ _ _ hx0 (hx 5) e01 (Nat.add_comm (x 4) (x 0) ▸ e40) e23 e60 e90 e82 e73
    · rcases eq_one_or_zero_g (hx 1) with hx1 | hx1
      · have hb := cycle_case_bound_g _ _ _ _ _ _ _ _ _ _ hx1 (hx 6) e12 (Nat.add_comm (x 0) (x 1) ▸ e01) e34 e71 e51 e93 e84
        omega
      · rcases eq_one_or_zero_g (hx 2) with hx2 | hx2
        · have hb := cycle_case_bound_g _ _ _ _ _ _ _ _ _ _ hx2 (hx 7) e23 (Nat.add_comm (x 1) (x 2) ▸ e12) e40 e82 e62 e54 e90
          omega
        · rcases eq_one_or_zero_g (hx 3) with hx3 | hx3
          · have hb := cycle_case_bound_g _ _ _ _ _ _ _ _ _ _ hx3 (hx 8) e34 (Nat.add_comm (x 2) (x 3) ▸ e23) e01 e93 e73 e60 e51
            omega
          · rcases eq_one_or_zero_g (hx 4) with hx4 | hx4
            · have hb := cycle_case_bound_g _ _ _ _ _ _ _ _ _ _ hx4 (hx 9) e40 (Nat.add_comm (x 3) (x 4) ▸ e34) e12 e54 e84 e71 e62
              omega
            · have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8; have h9 := hx 9
              omega

private abbrev ThreeTriples := Fin 3 ⊕ (Fin 3 ⊕ Fin 3)

private def good_triple_mask (s : ThreeTriples → Bool) (p : Fin 3) : Prop :=
  s (.inl p) = true ∧ s (.inr (.inl p)) = true ∧
    ∀ j : Fin 3, j ≠ p → s (.inr (.inr j)) = true

private lemma heavy_three_triples_nat {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (e01 : a0 + b1 ≤ 1) (e02 : a0 + b2 ≤ 1) (e10 : a1 + b0 ≤ 1)
    (e12 : a1 + b2 ≤ 1) (e20 : a2 + b0 ≤ 1) (e21 : a2 + b1 ≤ 1)
    (q0 : a0 + c0 ≤ 1) (q1 : a1 + c1 ≤ 1) (q2 : a2 + c2 ≤ 1)
    (r0 : b0 + c0 ≤ 1) (r1 : b1 + c1 ≤ 1) (r2 : b2 + c2 ≤ 1)
    (hsum : 3 < (a0 + a1 + a2) + ((b0 + b1 + b2) + (c0 + c1 + c2))) :
    (a0 = 1 ∧ b0 = 1 ∧ c1 = 1 ∧ c2 = 1) ∨
    (a1 = 1 ∧ b1 = 1 ∧ c0 = 1 ∧ c2 = 1) ∨
    (a2 = 1 ∧ b2 = 1 ∧ c0 = 1 ∧ c1 = 1) := by
  rcases eq_one_or_zero_g hc0 with h0 | h0 <;>
    rcases eq_one_or_zero_g hc1 with h1 | h1 <;>
    rcases eq_one_or_zero_g hc2 with h2 | h2 <;> omega

private theorem heavy_three_triples :
    ∀ s : ThreeTriples → Bool,
      (∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr (.inl j)) = false) →
      (∀ i : Fin 3, s (.inl i) = true → s (.inr (.inr i)) = false) →
      (∀ i : Fin 3, s (.inr (.inl i)) = true → s (.inr (.inr i)) = false) →
      3 < (∑ i : ThreeTriples, if s i then (1 : ℕ) else 0) →
      good_triple_mask s 0 ∨ good_triple_mask s 1 ∨ good_triple_mask s 2 := by
  intro s hab hac hbc hsum
  let v (x : ThreeTriples) : ℕ := if s x then 1 else 0
  have hv (x : ThreeTriples) : v x ≤ 1 := by dsimp [v]; split_ifs <;> omega
  have hpair (x y : ThreeTriples) (h : s x = true → s y = false) : v x + v y ≤ 1 := by
    dsimp [v]; cases hx : s x <;> cases hy : s y <;> simp
    exact Bool.noConfusion (hy.symm.trans (h hx))
  have hsum_eq : (∑ i : ThreeTriples, if s i then (1 : ℕ) else 0) =
      (v (.inl 0) + v (.inl 1) + v (.inl 2)) +
      ((v (.inr (.inl 0)) + v (.inr (.inl 1)) + v (.inr (.inl 2))) +
       (v (.inr (.inr 0)) + v (.inr (.inr 1)) + v (.inr (.inr 2)))) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_three, v]
  rw [hsum_eq] at hsum
  have veo (x : ThreeTriples) (h : v x = 1) : s x = true := by
    dsimp [v] at h; cases hx : s x <;> simp [hx] at h; rfl
  rcases heavy_three_triples_nat
      (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
      (hpair _ _ (hab 0 1 (by decide))) (hpair _ _ (hab 0 2 (by decide)))
      (hpair _ _ (hab 1 0 (by decide))) (hpair _ _ (hab 1 2 (by decide)))
      (hpair _ _ (hab 2 0 (by decide))) (hpair _ _ (hab 2 1 (by decide)))
      (hpair _ _ (hac 0)) (hpair _ _ (hac 1)) (hpair _ _ (hac 2))
      (hpair _ _ (hbc 0)) (hpair _ _ (hbc 1)) (hpair _ _ (hbc 2)) hsum with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine Or.inl ⟨veo _ h1, veo _ h2, fun j hj => ?_⟩
    have c1 := veo _ h3; have c2 := veo _ h4
    fin_cases j <;> simp_all
  · refine Or.inr (Or.inl ⟨veo _ h1, veo _ h2, fun j hj => ?_⟩)
    have c0 := veo _ h3; have c2 := veo _ h4
    fin_cases j <;> simp_all
  · refine Or.inr (Or.inr ⟨veo _ h1, veo _ h2, fun j hj => ?_⟩)
    have c0 := veo _ h3; have c1 := veo _ h4
    fin_cases j <;> simp_all

section

open scoped Classical

private theorem weighted_neighbors_le {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (f : Fin 11 → V)
    (hf : ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j)) (v : V) :
    (∑ i : Fin 11, if G.Adj v (f i) then weight i else 0) ≤ 10 := by
  let s (i : Fin 11) : Bool := decide (G.Adj v (f i))
  change (∑ i : Fin 11, if G.Adj v (f i) then weight i else 0) ≤ 10
  convert independent_weight_le s (fun i j hi hj => ?_) using 1
  · simp [s]
  · by_contra hh
    have hij := hf i j (Bool.eq_true_of_not_eq_false hh)
    have hi' : G.Adj v (f i) := of_decide_eq_true hi
    have hj' : G.Adj v (f j) := of_decide_eq_true hj
    exact G.isIndepSet_neighborSet_of_triangleFree ht v hi' hj' hij.ne hij

/-- Any triangle-free host of the Grötzsch graph has minimum degree at most
`10 / 29` of its order. The map need only preserve the listed adjacencies. -/
private theorem minimumDegree_le_of_grotzsch_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (f : Fin 11 → V)
    (hf : ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j)) :
    29 * d ≤ 10 * Fintype.card V := by
  calc
    29 * d = ∑ i : Fin 11, weight i * d := by rw [← Finset.sum_mul, sum_weight]
    _ ≤ ∑ i : Fin 11, weight i * G.degree (f i) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hd (f i))
    _ = ∑ v : V, ∑ i : Fin 11, if G.Adj v (f i) then weight i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Finset.mul_sum]
      simp only [Nat.mul_one]
      change _ = ∑ v : V, if G.Adj v (f i) then weight i else 0
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext v
      simp [G.adj_comm]
    _ ≤ ∑ _v : V, 10 :=
      Finset.sum_le_sum fun v _ => weighted_neighbors_le G ht f hf v
    _ = 10 * Fintype.card V := by simp [Nat.mul_comm]

private theorem no_grotzsch_map_fin23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) :
    ¬ ∃ f : Fin 11 → Fin 23, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  rintro ⟨f, hf⟩
  have h := minimumDegree_le_of_grotzsch_map G ht 8 hd f hf
  norm_num at h

private theorem exists_heavy_neighbor {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (d t : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (f : I → V) (hcount : Fintype.card V * t < Fintype.card I * d) :
    ∃ w, t < ∑ i : I, if G.Adj w (f i) then 1 else 0 := by
  by_contra! h
  have hlo : Fintype.card I * d ≤ ∑ i : I, G.degree (f i) := by
    calc
      Fintype.card I * d = ∑ _i : I, d := by simp
      _ ≤ ∑ i : I, G.degree (f i) := Finset.sum_le_sum fun i _ => hd (f i)
  have hhi : (∑ i : I, G.degree (f i)) ≤ Fintype.card V * t := by
    calc
      (∑ i : I, G.degree (f i)) =
          ∑ i : I, ∑ w : V, if G.Adj w (f i) then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← G.card_neighborFinset_eq_degree, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        congr 1
        ext w
        simp [G.adj_comm]
      _ = ∑ w : V, ∑ i : I, if G.Adj w (f i) then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _w : V, t := Finset.sum_le_sum fun w _ => h w
      _ = Fintype.card V * t := by simp
  exact (not_le_of_gt hcount) (hlo.trans hhi)

private abbrev TwoTriples := Fin 3 ⊕ Fin 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem heavy_two_triples :
    ∀ s : TwoTriples → Bool,
      (∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr j) = false) →
      2 < (∑ i : TwoTriples, if s i then (1 : ℕ) else 0) →
      (∀ i, s (.inl i) = true) ∨ (∀ i, s (.inr i) = true) := by
  decide +kernel

private theorem nonadj_of_common_neighbor {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) {x u v : V} (hu : G.Adj x u) (hv : G.Adj x v) :
    ¬ G.Adj u v := by
  intro huv
  exact G.isIndepSet_neighborSet_of_triangleFree ht x hu hv huv.ne huv

private theorem exists_common_side_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d)
    (a b : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j)) :
    ∃ x, (∀ i, G.Adj x (a i)) ∨ (∀ i, G.Adj x (b i)) := by
  let f : TwoTriples → V := Sum.elim a b
  have hc : Fintype.card V * 2 < Fintype.card TwoTriples * d := by
    have h : Fintype.card TwoTriples = 6 := by decide
    rw [h]
    omega
  obtain ⟨x, hx⟩ := exists_heavy_neighbor G d 2 hd f hc
  let s (i : TwoTriples) : Bool := decide (G.Adj x (f i))
  have hs : ∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr j) = false := by
    intro i j hij hi
    apply decide_eq_false
    intro hj
    exact nonadj_of_common_neighbor G ht (of_decide_eq_true hi) hj (hcross i j hij)
  have hmass : 2 < (∑ i : TwoTriples, if s i then (1 : ℕ) else 0) := by
    simpa [s] using hx
  rcases heavy_two_triples s hs hmass with h | h
  · exact ⟨x, Or.inl fun i => of_decide_eq_true (h i)⟩
  · exact ⟨x, Or.inr fun i => of_decide_eq_true (h i)⟩

private theorem exists_common_opposite_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d)
    (a b c : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i)) :
    ∃ x, ∃ p : Fin 3, G.Adj x (a p) ∧ G.Adj x (b p) ∧
      ∀ j : Fin 3, j ≠ p → G.Adj x (c j) := by
  let f : ThreeTriples → V := Sum.elim a (Sum.elim b c)
  have hc : Fintype.card V * 3 < Fintype.card ThreeTriples * d := by
    have h : Fintype.card ThreeTriples = 9 := by decide
    rw [h]
    omega
  obtain ⟨x, hx⟩ := exists_heavy_neighbor G d 3 hd f hc
  let s (i : ThreeTriples) : Bool := decide (G.Adj x (f i))
  have hs (i j : ThreeTriples) (hij : G.Adj (f i) (f j)) :
      s i = true → s j = false := by
    intro hi
    apply decide_eq_false
    intro hj
    exact nonadj_of_common_neighbor G ht (of_decide_eq_true hi) hj hij
  have hmass : 3 < (∑ i : ThreeTriples, if s i then (1 : ℕ) else 0) := by
    simpa [s] using hx
  have he : ∃ p, good_triple_mask s p := by
    rcases heavy_three_triples s (fun i j hij => hs _ _ (hcross i j hij))
      (fun i => hs _ _ (hac i)) (fun i => hs _ _ (hbc i)) hmass with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨p, ha, hb, hc⟩ := he
  exact ⟨x, p, of_decide_eq_true ha, of_decide_eq_true hb, fun j hj =>
    of_decide_eq_true (hc j hj)⟩

set_option maxHeartbeats 5000000 in
private theorem grotzsch_map_of_configuration {V : Type*} (G : SimpleGraph V)
    (a b c : Fin 3 → V) (x q : V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i))
    (hxb : ∀ i, G.Adj x (b i))
    (hcc : ∀ j, j ≠ 0 → G.Adj (c 0) (c j))
    (hqa : G.Adj q (a 1)) (hqb : G.Adj q (b 1)) (hqc : G.Adj q (c 2)) :
    ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  let f : Fin 11 → V := ![a 1, b 0, c 0, c 2, b 2, x, c 1, a 2, a 0, q, b 1]
  refine ⟨f, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [grotzschAdj] at hij
  all_goals
    simp [f]
    first
    | exact hcross _ _ (by decide)
    | exact (hcross _ _ (by decide)).symm
    | exact hac _
    | exact (hac _).symm
    | exact hbc _
    | exact (hbc _).symm
    | exact hxb _
    | exact (hxb _).symm
    | exact hcc _ (by decide)
    | exact (hcc _ (by decide)).symm
    | exact hqa
    | exact hqa.symm
    | exact hqb
    | exact hqb.symm
    | exact hqc
    | exact hqc.symm

private theorem grotzsch_map_of_hexagon_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d) (a b c : Fin 3 → V) (x : V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i))
    (hxb : ∀ i, G.Adj x (b i)) :
    ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  obtain ⟨t, p, hta, htb, htc⟩ :=
    exists_common_opposite_neighbor G ht d hd hcount a b c hcross hac hbc
  let c' (i : Fin 3) := if i = p then t else c i
  have hac' (i : Fin 3) : G.Adj (a i) (c' i) := by
    by_cases hi : i = p
    · simpa [c', hi] using hta.symm
    · simpa [c', hi] using hac i
  have hbc' (i : Fin 3) : G.Adj (b i) (c' i) := by
    by_cases hi : i = p
    · simpa [c', hi] using htb.symm
    · simpa [c', hi] using hbc i
  have hcc' (i : Fin 3) (hi : i ≠ p) : G.Adj (c' p) (c' i) := by
    simpa [c', hi] using htc i hi
  have finish (j k : Fin 3) (hjp : j ≠ p) (hkp : k ≠ p) (hjk : j ≠ k)
      (q : V) (hqa : G.Adj q (a j)) (hqb : G.Adj q (b j)) (hqc : G.Adj q (c' k)) :
      ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
    let r : Fin 3 → Fin 3 := ![p, j, k]
    have hr : Function.Injective r := by
      intro s u he
      fin_cases s <;> fin_cases u <;> simp [r] at he ⊢ <;> aesop
    refine grotzsch_map_of_configuration G (a ∘ r) (b ∘ r) (c' ∘ r) x q
      (fun s u hsu => hcross _ _ (fun he => hsu (hr he)))
      (fun s => hac' (r s)) (fun s => hbc' (r s)) (fun s => hxb (r s))
      (fun s hs => hcc' (r s) (fun he => hs (hr (by simpa [r] using he)))) ?_ ?_ ?_
    · simpa [r] using hqa
    · simpa [r] using hqb
    · simpa [r] using hqc
  let j : Fin 3 := p + 1
  let k : Fin 3 := p + 2
  have hjp : j ≠ p := by fin_cases p <;> decide
  have hkp : k ≠ p := by fin_cases p <;> decide
  have hjk : j ≠ k := by fin_cases p <;> decide
  let u : Fin 3 → V := ![a j, b j, c' k]
  let v : Fin 3 → V := ![a k, b k, c' j]
  have huv (s t : Fin 3) (hst : s ≠ t) : G.Adj (u s) (v t) := by
    fin_cases s <;> fin_cases t <;> norm_num at hst
    · simpa [u, v] using hcross j k hjk
    · simpa [u, v] using hac' j
    · simpa [u, v] using (hcross k j hjk.symm).symm
    · simpa [u, v] using hbc' j
    · simpa [u, v] using (hac' k).symm
    · simpa [u, v] using (hbc' k).symm
  obtain ⟨q, hq | hq⟩ := exists_common_side_neighbor G ht d hd hcount u v huv
  · exact finish j k hjp hkp hjk q (hq 0) (hq 1) (hq 2)
  · exact finish k j hkp hjp hjk.symm q (hq 0) (hq 1) (hq 2)

/-- A triangle-free graph with minimum degree greater than `10/29` of its order
has no induced hexagon whose opposite pairs have common neighbors.
The local configuration follows Łuczak, Polcyn and Reiher, Lemma 3.1. -/
private theorem no_hexagon_of_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hbound : 10 * Fintype.card V < 29 * d) (a b : Fin 3 → V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hcommon : ∀ i, ∃ c, G.Adj (a i) c ∧ G.Adj (b i) c) :
    False := by
  choose c hac hbc using hcommon
  have hcount : Fintype.card V < 3 * d := by omega
  have hmap : ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
    obtain ⟨x, hxa | hxb⟩ := exists_common_side_neighbor G ht d hd hcount a b hcross
    · exact grotzsch_map_of_hexagon_aux G ht d hd hcount b a c x
        (fun i j hij => (hcross j i hij.symm).symm) hbc hac hxa
    · exact grotzsch_map_of_hexagon_aux G ht d hd hcount a b c x hcross hac hbc hxb
  obtain ⟨f, hf⟩ := hmap
  exact (not_le_of_gt hbound) (minimumDegree_le_of_grotzsch_map G ht d hd f hf)

/-- In a maximal triangle-free graph, distinct nonadjacent vertices have a common neighbor. -/
private theorem exists_common_neighbor_of_maximal {V : Type*} {G : SimpleGraph V}
    (h : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨s, hx, hy, hsx, hsy⟩ := G.exists_of_maximal_cliqueFree_not_adj h hne hn
  have hc := hsx.card_eq
  rw [Finset.card_insert_of_notMem hx] at hc
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨z, hsx.isClique (by simp) (by simp) (by simpa using hx),
    hsy.isClique (by simp) (by simp) (by simpa using hy)⟩

/-- In a maximal triangle-free graph with minimum degree above `10/29` of its
order, the two shores of an induced hexagon cannot occur. -/
private theorem no_hexagon_of_maximal_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hm : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (d : ℕ)
    (hd : ∀ v, d ≤ G.degree v) (hbound : 10 * Fintype.card V < 29 * d)
    (a b : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hopp : ∀ i, a i ≠ b i ∧ ¬ G.Adj (a i) (b i)) : False :=
  no_hexagon_of_minDegree G hm.1 d hd hbound a b hcross fun i =>
    exists_common_neighbor_of_maximal hm (hopp i).1 (hopp i).2

private theorem no_hexagon_fin23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (a b : Fin 3 → Fin 23)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hcommon : ∀ i, ∃ c, G.Adj (a i) c ∧ G.Adj (b i) c) :
    False :=
  no_hexagon_of_minDegree G ht 8 hd (by decide) a b hcross hcommon

end
end GrotzschSection

section HighMinDegreeSection
open Finset SimpleGraph
open scoped BigOperators Classical

/-!
High-minimum-degree cases of the 23- and 25-vertex bipartization bounds.
-/

open Finset SimpleGraph
open scoped BigOperators Classical


private def firstOfOpposite (i : Fin 3) : Fin 6 := i.castLE (by decide)

private def secondOfOpposite (i : Fin 3) : Fin 6 := firstOfOpposite i + 3

private def hexagonAdj (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i

private instance (i j : Fin 6) : Decidable (hexagonAdj i j) := by
  unfold hexagonAdj
  infer_instance

private theorem hexagon_opposites_distinct : ∀ i,
    firstOfOpposite i ≠ secondOfOpposite i ∧
      ¬hexagonAdj (firstOfOpposite i) (secondOfOpposite i) := by
  decide +kernel

private theorem hexagon_opposites_cover : ∀ i j,
    j ≠ firstOfOpposite i → j ≠ secondOfOpposite i →
      hexagonAdj (firstOfOpposite i) j ∨ hexagonAdj (secondOfOpposite i) j := by
  decide +kernel

private theorem hexagon_opposites_not_shared : ∀ i j,
    ¬(hexagonAdj (firstOfOpposite i) j ∧ hexagonAdj (secondOfOpposite i) j) := by
  decide +kernel

private theorem hexagon_distinct_pairs : ∀ i j,
    firstOfOpposite i = firstOfOpposite j ∨ firstOfOpposite i = secondOfOpposite j → i = j := by
  decide +kernel

/-- In a maximal triangle-free graph, the three opposite pairs of an induced
hexagon have distinct witnesses outside the hexagon. Each witness sees just
its own pair among the six vertices. -/
private theorem exists_hexagon_opposite_witnesses {V : Type*} (G : SimpleGraph V)
    (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (e : Fin 6 ↪ V) (he : ∀ i j, G.Adj (e i) (e j) ↔ i + 1 = j ∨ j + 1 = i) :
    ∃ f : Fin 3 ↪ V, (∀ i j, f i ≠ e j) ∧
      ∀ i j, G.Adj (f i) (e j) ↔ j.val = i.val ∨ j.val = i.val + 3 := by
  have hcommon (i : Fin 3) : ∃ x,
      G.Adj (e (firstOfOpposite i)) x ∧ G.Adj (e (secondOfOpposite i)) x :=
    exists_common_neighbor_of_maximal hmax (e.injective.ne (hexagon_opposites_distinct i).1)
      (fun h => (hexagon_opposites_distinct i).2 ((he _ _).mp h))
  choose f hfirst hsecond using hcommon
  have hf (i j) : G.Adj (f i) (e j) ↔ j = firstOfOpposite i ∨ j = secondOfOpposite i := by
    constructor
    · intro h
      by_contra! hne
      obtain hf' | hs' := hexagon_opposites_cover i j hne.1 hne.2
      · have hbad := (he _ _).mpr hf'
        exact G.isIndepSet_neighborSet_of_triangleFree hmax.1 (f i)
          (hfirst i).symm h hbad.ne hbad
      · have hbad := (he _ _).mpr hs'
        exact G.isIndepSet_neighborSet_of_triangleFree hmax.1 (f i)
          (hsecond i).symm h hbad.ne hbad
    · rintro (rfl | rfl)
      · exact (hfirst i).symm
      · exact (hsecond i).symm
  have hinj : Function.Injective f := by
    intro i j h
    have hadj : G.Adj (f j) (e (firstOfOpposite i)) := h ▸ (hfirst i).symm
    exact hexagon_distinct_pairs i j ((hf j _).mp hadj)
  refine ⟨⟨f, hinj⟩, ?_, ?_⟩
  · intro i j h
    exact hexagon_opposites_not_shared i j
      ⟨(he _ _).mp (h ▸ hfirst i), (he _ _).mp (h ▸ hsecond i)⟩
  · intro i j
    change G.Adj (f i) (e j) ↔ _
    rw [hf]
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- Every vertex of a maximal triangle-free graph covers the graph in two
steps. Counting the first step and excluding its repeated starting vertex
gives the order bound in terms of its degree and the maximum degree. -/
private theorem card_le_one_add_degree_mul_of_maximal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (D : ℕ) (hd : ∀ x, G.degree x ≤ D) (v : V) :
    Fintype.card V ≤ 1 + G.degree v * D := by
  let S := G.neighborFinset v
  let T (x : V) := (G.neighborFinset x).erase v
  have hT (x : V) (hx : x ∈ S) : (T x).card ≤ D - 1 := by
    have h : v ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp hx).symm
    rw [show T x = (G.neighborFinset x).erase v from rfl, card_erase_of_mem h,
      G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd x) _
  have hcover : (univ : Finset V) = insert v S ∪ S.biUnion T := by
    ext x
    simp only [mem_univ, true_iff, mem_union, mem_insert, mem_biUnion]
    by_cases hx : x = v
    · exact Or.inl (Or.inl hx)
    by_cases h : G.Adj v x
    · exact Or.inl (Or.inr ((G.mem_neighborFinset v x).mpr h))
    obtain ⟨y, hvy, hxy⟩ := exists_common_neighbor_of_maximal hmax (Ne.symm hx) h
    exact Or.inr ⟨y, (G.mem_neighborFinset v y).mpr hvy,
      mem_erase.mpr ⟨hx, (G.mem_neighborFinset y x).mpr hxy.symm⟩⟩
  have h0 : v ∉ S := by simp [S]
  have hsize : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  calc
    Fintype.card V = (univ : Finset V).card := card_univ.symm
    _ = (insert v S ∪ S.biUnion T).card := congrArg Finset.card hcover
    _ ≤ (insert v S).card + ∑ x ∈ S, (T x).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ (G.degree v + 1) + G.degree v * (D - 1) := by
      rw [card_insert_of_notMem h0, hsize]
      have hb := sum_le_sum (s := S) fun x hx => hT x hx
      simpa [sum_const, Nat.nsmul_eq_mul, hsize] using
        Nat.add_le_add_left hb (G.degree v + 1)
    _ = 1 + G.degree v * D := by
      by_cases hz : D = 0
      · have hzero : G.degree v = 0 := by have := hd v; omega
        simp [hz, hzero]
      · calc
          _ = 1 + G.degree v * ((D - 1) + 1) := by
            rw [mul_add, mul_one]
            ac_rfl
          _ = _ := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]

/-- On at least twenty-three vertices of odd order, maximal triangle-free
graphs have a vertex of degree at least six. -/
private theorem exists_degree_ge_six_of_large_odd_maximal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (hn : 23 ≤ Fintype.card V) (hodd : Fintype.card V % 2 = 1) :
    ∃ v, 6 ≤ G.degree v := by
  by_contra! h
  have h5 (x : V) : G.degree x ≤ 5 := by have := h x; omega
  have hdeg (x : V) : G.degree x = 5 := by
    have := card_le_one_add_degree_mul_of_maximal G hmax 5 h5 x
    have := h5 x
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Nat.nsmul_eq_mul] at hsum
  omega

private theorem exists_andrasfai_map_of_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ x, d ≤ G.degree x)
    (hbound : 10 * Fintype.card V < 29 * d) (hne : ∃ x y : V, x ≠ y) :
    ∃ k : ℕ, ∃ f : V → AndrasfaiStructure.Index k, Function.Surjective f ∧
      ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y) := by
  obtain ⟨H, hGH, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun H : SimpleGraph V => H.CliqueFree 3) G ht
  have hHd (v : V) : d ≤ H.degree v := (hd v).trans (G.degree_le_of_le hGH)
  have hHex : AndrasfaiStructure.NoHexagon H := fun a b hcross hopp =>
    no_hexagon_of_maximal_minDegree H hmax d hHd hbound a b hcross hopp
  have hsat : AndrasfaiStructure.Saturated H := fun _ _ hne hnot =>
    exists_common_neighbor_of_maximal hmax hne hnot
  obtain ⟨k, f, hf, he⟩ := AndrasfaiStructure.andrasfai_blowup_of_no_hexagon H hmax.1 hHex hsat hne
  exact ⟨k, f, hf, fun x y hx => (he x y).1 (hGH hx)⟩

private def bipartiteLabel (i : AndrasfaiStructure.Index 0) : Bool := decide (i.val = 0)

private theorem bipartiteLabel_adj :
    ∀ i j : AndrasfaiStructure.Index 0, AndrasfaiStructure.Adj i j →
      bipartiteLabel i ≠ bipartiteLabel j := by
  unfold AndrasfaiStructure.Adj
  decide +kernel

private theorem cut_of_bipartite_template {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → AndrasfaiStructure.Index 0)
    (hf : ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y)) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
  refine ⟨fun x => bipartiteLabel (f x), ?_⟩
  have hn (x y : V) : ¬(G.Adj x y ∧ bipartiteLabel (f x) = bipartiteLabel (f y)) :=
    fun hxy => bipartiteLabel_adj _ _ (hf x y hxy.1) hxy.2
  simp [hn]

private def cycleLabel (i : AndrasfaiStructure.Index 1) : Fin 5 := Fin.ofNat 5 (3 * i.val)

private theorem cycleLabel_adj :
    ∀ i j : AndrasfaiStructure.Index 1, AndrasfaiStructure.Adj i j →
      cycleLabel i + 1 = cycleLabel j ∨ cycleLabel j + 1 = cycleLabel i := by
  unfold AndrasfaiStructure.Adj
  decide +kernel

private def translate (k : ℕ) : AndrasfaiStructure.Index (k + 2) ≃ Fin (andOrder k) :=
  finCongr (by unfold andOrder; omega)

private theorem translate_adj (k : ℕ) (i j : AndrasfaiStructure.Index (k + 2)) :
    andAdjacent (translate k i) (translate k j) ↔ AndrasfaiStructure.Adj i j := by
  unfold andAdjacent AndrasfaiStructure.Adj
  simp only [Fin.val_sub, translate, finCongr_apply, Fin.val_cast]
  have ht : andOrder k = 3 * (k + 2) + 2 := by unfold andOrder; omega
  rw [ht]

private theorem mono_loss_le_of_graph_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) (c : V → Bool) :
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
      ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : G.Adj i j ∧ c i = c j
  · simp [hij, hGH hij.1]
  · simp [hij]

private theorem cut_of_andrasfai_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 25) (b k : ℕ)
    (f : V → AndrasfaiStructure.Index k) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y))
    (hcycle : ∀ g : V → Fin 5,
      (∀ x y, G.Adj x y → g x + 1 = g y ∨ g y + 1 = g x) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b)
    (harc : ∀ t : Fin 6, ∀ w : Fin (andOrder t.val) → ℕ,
      (∑ i, w i) = Fintype.card V → (∀ i, 0 < w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f he
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact hcycle (cycleLabel ∘ f) (fun x y hxy => cycleLabel_adj _ _ (he x y hxy))
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hsize : andOrder t ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_surjective g hg
  let j : Fin 6 := ⟨t, by unfold andOrder at hsize; omega⟩
  exact exists_cut_of_andrasfai_map_of_weighted_cut j G b g hg
    (fun x y hxy => (translate_adj t _ _).2 (he x y hxy)) (harc j)

private theorem weightedCut23 (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss w r ≤ 19 := by
  by_cases hk0 : k = 0
  · subst k
    exact exists_andArcLoss_le_fin23_eight w hw hpos
  by_cases hk1 : k = 1
  · subst k
    exact ArcEleven.andArcLoss_eleven_fin23 w hw hpos
  exact exists_andArcLoss_le_fin23_of_fourteen k (by omega) w hw hpos

/-- A triangle-free graph of order 22 and minimum degree at least eight
has a cut losing at most 16 edges. -/
private theorem cut22_of_minDegree_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hcard : Fintype.card V = 22) (hd : ∀ x, 8 ≤ G.degree x) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨k, f, hf, he⟩ :=
    exists_andrasfai_map_of_degree G ht 8 hd (by rw [hcard]; decide) (exists_pair_ne V)
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f he
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact exists_cut_of_pentagon_map_card22 G (cycleLabel ∘ f)
      (fun x y hx => cycleLabel_adj _ _ (he x y hx)) hcard.le
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hEg (x y : V) (hxy : G.Adj x y) : andAdjacent (g x) (g y) :=
    (translate_adj t _ _).2 (he x y hxy)
  have hb := andrasfai_degree_bound t G 8 g hg hEg hd
  rw [hcard] at hb
  change (3 * t + 8) * 8 ≤ (t + 3) * 22 at hb
  let s : Fin 2 := ⟨t, by omega⟩
  exact exists_cut_of_andrasfai_map_card22 s G hcard g hg hEg hd

private noncomputable def mono {V : Type*} (G : SimpleGraph V) (c : V → Bool) (x y : V) : ℕ :=
  if G.Adj x y ∧ c x = c y then 1 else 0

private theorem decompose_at_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (x : V)
    (hs : ∀ i j, a i j = a j i) (hd : a x x = 0) :
    (∑ i, ∑ j, a i j) =
      (∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, a i j) +
        2 * ∑ j ∈ univ.erase x, a x j := by
  let U := (univ : Finset V).erase x
  have hx : x ∉ U := notMem_erase _ _
  have hu : insert x U = univ := insert_erase (mem_univ x)
  calc
    (∑ i, ∑ j, a i j) = ∑ i ∈ insert x U, ∑ j ∈ insert x U, a i j := by rw [hu]
    _ = (∑ i ∈ U, ∑ j ∈ U, a i j) + 2 * ∑ j ∈ U, a x j := by
      simp only [sum_insert hx, hd, zero_add, sum_add_distrib]
      conv_lhs =>
        enter [2, 1, 2, i]
        rw [hs i x]
      rw [two_mul]
      ac_rfl

/-- A single vertex of degree at most seven can be reinserted into the
order-22 high-minimum-degree cut at a cost of at most three edges. -/
private theorem sparse23_of_delete_to_minDegree_eight (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (x : Fin 23) (hd : G.degree x ≤ 7)
    (hrest : ∀ y, 8 ≤ (G.induce ((univ.erase x : Finset (Fin 23)) : Set (Fin 23))).degree y) :
    ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 38 := by
  let U := (univ : Finset (Fin 23)).erase x
  let K := G.induce (U : Set (Fin 23))
  have hcard : Fintype.card ↥(U : Set (Fin 23)) = 22 := by
    simp [U]
  have hK : K.CliqueFree 3 := (G.cliqueFree_induce_iff (U : Set (Fin 23)) 3).2
    (fun s _ hs => ht s hs)
  obtain ⟨c, hc⟩ := cut22_of_minDegree_eight K hK hcard hrest
  let extend (b : Bool) (y : Fin 23) := if hy : y ∈ U then c ⟨y, hy⟩ else b
  let cost (b : Bool) := ∑ j ∈ U, mono G (extend b) x j
  have hsum : cost false + cost true = G.degree x := by
    unfold cost
    rw [← sum_add_distrib]
    have hrow : (∑ y ∈ U, if G.Adj x y then (1 : ℕ) else 0) = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, sum_boole]
      simp only [Nat.cast_id]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter, U, mem_erase, mem_univ, and_true, SimpleGraph.mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨h.ne.symm, h⟩⟩
    rw [← hrow]
    refine sum_congr rfl fun j hj => ?_
    have hnx : x ∉ U := notMem_erase _ _
    cases h : c ⟨j, hj⟩ <;> simp [extend, mono, hnx, hj, h]
  have hcut (b : Bool) :
      (∑ i ∈ U, ∑ j ∈ U, mono G (extend b) i j) ≤ 32 := by
    rw [← sum_coe_sort]
    have heq : (∑ i : ↥U, ∑ j ∈ U, mono G (extend b) i j) =
        ∑ i : ↥U, ∑ j : ↥U, mono K c i j := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_coe_sort]
      refine sum_congr rfl fun j _ => ?_
      simp [mono, extend, K, i.property, j.property]
    rw [heq]
    exact hc
  have hex : ∃ b, cost b ≤ 3 := by
    by_cases h : cost false ≤ 3
    · exact ⟨false, h⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨extend b, ?_⟩
  change (∑ i, ∑ j, mono G (extend b) i j) ≤ 38
  rw [decompose_at_vertex _ x
    (fun i j => by simp [mono, G.adj_comm i j, eq_comm (a := extend b i)])
    (by simp [mono])]
  have ha := hcut b
  change (∑ i ∈ U, ∑ j ∈ U, mono G (extend b) i j) + 2 * cost b ≤ 38
  omega
end HighMinDegreeSection


namespace HighDegreeSplit23

open Finset
open scoped BigOperators Classical

private abbrev V23 := Fin 23
private abbrev Graph23 := SimpleGraph V23
private abbrev Bag23 := Finset V23

private noncomputable def S23 (G : Graph23) (x : V23) : Bag23 := G.neighborFinset x
private noncomputable def R23 (G : Graph23) (x : V23) : Bag23 := (univ.erase x) \ S23 G x
private noncomputable def row23 (G : Graph23) (B : Bag23) (s : V23) : Bag23 := B.filter (G.Adj s)
private def red23 (T : Bag23) (v : V23) : Bool := decide (v ∈ T)

private def loss23 (J T : Bag23) (b : Bool) : ℕ :=
  (if b = false then 1 else 0) + ∑ v ∈ J, if red23 T v = b then 1 else 0

private def h23 (J T : Bag23) : ℕ := min (loss23 J T true) (loss23 J T false)
private def choose23 (J T : Bag23) : Bool := decide (loss23 J T true ≤ loss23 J T false)

private noncomputable def paint23 (G : Graph23) (x : V23) (T : Bag23) (v : V23) : Bool :=
  if v ∈ S23 G x then choose23 (row23 G (R23 G x) v) T else if v = x then false else red23 T v

private noncomputable def mono23 (G : Graph23) (f : V23 → Bool) (u v : V23) : ℕ :=
  if G.Adj u v ∧ f u = f v then 1 else 0

private noncomputable def inside23 (G : Graph23) (B T : Bag23) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, if u < v then mono23 G (red23 T) u v else 0

private noncomputable def cost23 (G : Graph23) (x : V23) (T : Bag23) : ℕ :=
  inside23 G (R23 G x) T + ∑ s ∈ S23 G x, h23 (row23 G (R23 G x) s) T

private noncomputable def merit23 (G : Graph23) (B J : Bag23) : ℕ := ∑ v ∈ B, h23 J (row23 G B v)

private lemma inS23 (G : Graph23) (x v : V23) : v ∈ S23 G x ↔ G.Adj x v := by simp [S23]
private lemma inR23 (G : Graph23) (x v : V23) : v ∈ R23 G x ↔ v ≠ x ∧ v ∉ S23 G x := by simp [R23]

private lemma sep23 (G : Graph23) (x : V23) (f : V23 → ℕ) :
    ∑ v : V23, f v = (∑ v ∈ R23 G x, f v) + (∑ v ∈ S23 G x, f v) + f x := by
  have hs : S23 G x ⊆ univ.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨((inS23 G x v).mp hv).ne.symm, mem_univ _⟩
  rw [R23, sum_sdiff hs, sum_erase_add _ _ (mem_univ x)]

private lemma noTriangle23 (G : Graph23) (ht : G.CliqueFree 3) {s u v : V23}
    (hu : G.Adj s u) (hv : G.Adj s v) : ¬ G.Adj u v := by
  intro he
  exact (SimpleGraph.isIndepSet_neighborSet_of_triangleFree G ht s) hu hv he.ne he

private lemma isBest23 (J T : Bag23) : loss23 J T (choose23 J T) = h23 J T := by
  by_cases H : loss23 J T true ≤ loss23 J T false
  · simp [choose23, H, h23]
  · simp [choose23, H, h23, min_eq_right (le_of_not_ge H)]

private lemma monoSym23 (G : Graph23) (f : V23 → Bool) (u v : V23) :
    mono23 G f u v = mono23 G f v u := by
  unfold mono23
  simp only [G.adj_comm u v, eq_comm (a := f u)]

private lemma twice23 (B : Bag23) (w : V23 → V23 → ℕ) (hw : ∀ u v, w u v = w v u)
    (hd : ∀ u, w u u = 0) :
    (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * ∑ u ∈ B, ∑ v ∈ B, if u < v then w u v else 0 := by
  let a := fun u v => if u < v then w u v else 0
  have H (u v : V23) : w u v = a u v + a v u := by
    rcases lt_trichotomy u v with h | h | h
    · simp [a, h, not_lt_of_ge h.le]
    · subst v; simp [a, hd]
    · simp [a, h, not_lt_of_ge h.le, hw u v]
  change _ = 2 * ∑ u ∈ B, ∑ v ∈ B, a u v
  have hh : (∑ u ∈ B, ∑ v ∈ B, a v u) = ∑ u ∈ B, ∑ v ∈ B, a u v := Finset.sum_comm
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (a u v + a v u) :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => H u v))
    _ = _ := by simp only [sum_add_distrib, hh, two_mul]

private theorem exactCost23 (G : Graph23) (x : V23) (ht : G.CliqueFree 3) (T : Bag23) :
    (∑ u : V23, ∑ v : V23, if G.Adj u v ∧ paint23 G x T u = paint23 G x T v then 1 else 0)
      = 2 * cost23 G x T := by
  let A := S23 G x
  let B := R23 G x
  let f := paint23 G x T
  let w := mono23 G f
  have fx : f x = false := by simp [f, paint23, inS23]
  have fr (v : V23) (hv : v ∈ B) : f v = red23 T v := by
    obtain ⟨h₁, h₂⟩ := (inR23 G x v).mp hv
    simp [f, paint23, h₁, h₂]
  have fs (s : V23) (hs : s ∈ A) : f s = choose23 (row23 G B s) T := by
    change s ∈ S23 G x at hs
    simp [f, paint23, hs, B]
  have wx (v : V23) (hv : v ∈ B) : w x v = 0 := by
    have hh : ¬ G.Adj x v := fun h => ((inR23 G x v).mp hv).2 ((inS23 G x v).mpr h)
    simp [w, mono23, hh]
  have wa (s t : V23) (hs : s ∈ A) (ht' : t ∈ A) : w s t = 0 := by
    have hn := noTriangle23 G ht ((inS23 G x s).mp hs) ((inS23 G x t).mp ht')
    simp [w, mono23, hn]
  have wr : (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * inside23 G B T := by
    have hr : (∑ u ∈ B, ∑ v ∈ B, w u v) = ∑ u ∈ B, ∑ v ∈ B, mono23 G (red23 T) u v :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => by simp only [w, mono23, fr u hu, fr v hv]
    rw [hr]
    exact twice23 B _ (monoSym23 G _) (by intro u; simp [mono23])
  have ws (s : V23) (hs : s ∈ A) : w s x + (∑ v ∈ B, w s v) = h23 (row23 G B s) T := by
    rw [← isBest23, ← fs s hs]
    have adj := ((inS23 G x s).mp hs).symm
    simp only [w, mono23, fx, adj, true_and, loss23, row23, sum_filter]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    rw [fr v hv]
    by_cases e : G.Adj s v <;> simp [e, eq_comm]
  have sym (u v : V23) : w u v = w v u := monoSym23 G f u v
  have hm : (∑ u ∈ B, ∑ s ∈ A, w u s) = ∑ s ∈ A, ∑ u ∈ B, w s u := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun u _ => sym u s
  have w1 : (∑ v ∈ B, w x v) = 0 := sum_eq_zero wx
  have w2 : (∑ v ∈ B, w v x) = 0 := sum_eq_zero fun v hv => (sym v x).trans (wx v hv)
  have w3 : (∑ s ∈ A, ∑ t ∈ A, w s t) = 0 :=
    sum_eq_zero fun s hs => sum_eq_zero fun t ht' => wa s t hs ht'
  have w4 : (∑ s ∈ A, w x s) = ∑ s ∈ A, w s x := sum_congr rfl fun s _ => sym x s
  have w5 : w x x = 0 := by simp [w, mono23]
  have w6 : (∑ s ∈ A, w s x) + (∑ s ∈ A, ∑ v ∈ B, w s v) = ∑ s ∈ A, h23 (row23 G B s) T := by
    rw [← sum_add_distrib]; exact sum_congr rfl ws
  change (∑ u, ∑ v, w u v) = 2 * (inside23 G B T + ∑ s ∈ A, h23 (row23 G B s) T)
  have spl (q : V23 → ℕ) : (∑ u, q u) = (∑ u ∈ B, q u) + (∑ u ∈ A, q u) + q x := sep23 G x q
  rw [spl]
  have inn (u : V23) := spl (w u)
  simp only [inn, sum_add_distrib, w1, w2, w3, w4, w5, hm, wr]
  omega

private def ind23 (G : Graph23) (J : Bag23) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v
private noncomputable def d23 (G : Graph23) (B : Bag23) (v : V23) : ℕ := (row23 G B v).card
private noncomputable def a23 (G : Graph23) (u v : V23) : ℕ := if G.Adj u v then 1 else 0
private noncomputable def vol23 (G : Graph23) (B J : Bag23) : ℕ := ∑ v ∈ J, d23 G B v
private noncomputable def edges23 (G : Graph23) (B : Bag23) : ℕ := inside23 G B ∅

private lemma indRow23 (G : Graph23) (ht : G.CliqueFree 3) (B : Bag23) (s : V23) :
    ind23 G (row23 G B s) :=
  fun _ hu _ hv => noTriangle23 G ht (mem_filter.mp hu).2 (mem_filter.mp hv).2

private lemma rowSub23 (G : Graph23) (B : Bag23) (v : V23) : row23 G B v ⊆ B := filter_subset _ _

private lemma adeg23 (G : Graph23) (B : Bag23) (u : V23) : (∑ v ∈ B, a23 G u v) = d23 G B u := by
  simp [a23, d23, row23]

private lemma aSym23 (G : Graph23) (u v : V23) : a23 G u v = a23 G v u := by
  simp only [a23, G.adj_comm u v]

private lemma sumdeg23 (G : Graph23) (B : Bag23) : vol23 G B B = 2 * edges23 G B := by
  have m (u v : V23) : mono23 G (red23 ∅) u v = a23 G u v := by simp [mono23, a23, red23]
  unfold vol23 edges23 inside23
  simp only [← adeg23, m]
  exact twice23 B _ (aSym23 G) (by intro v; simp [a23])

private lemma totaldeg23 (G : Graph23) (x v : V23) :
    G.degree v = d23 G (R23 G x) v + d23 G (S23 G x) v + a23 G v x := by
  have hh : row23 G univ v = G.neighborFinset v := by ext; simp [row23]
  have H := sep23 G x (a23 G v)
  simp only [adeg23] at H
  simpa only [d23, hh, SimpleGraph.degree] using H

private lemma independentCut23 (G : Graph23) (B J : Bag23) (sub : J ⊆ B) (hi : ind23 G J) :
    inside23 G B J + vol23 G B J = edges23 G B := by
  let t := fun u v => if u ∈ J then a23 G u v else 0
  have hh (u v : V23) : a23 G u v = mono23 G (red23 J) u v + t u v + t v u := by
    by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · have hn := hi u hu v hv
      simp [mono23, a23, t, hn, G.adj_comm v u]
    all_goals simp [mono23, a23, red23, hu, hv, t, G.adj_comm v u]
  have hv : (∑ u ∈ B, ∑ v ∈ B, t u v) = vol23 G B J := by
    have hu (u : V23) : (∑ v ∈ B, t u v) = if u ∈ J then d23 G B u else 0 := by
      by_cases he : u ∈ J <;> simp [t, he, adeg23]
    have hset : B.filter (fun u => u ∈ J) = J := by
      ext v; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
    simp only [hu, ← sum_filter, hset, vol23]
  have hw : (∑ u ∈ B, ∑ v ∈ B, t v u) = vol23 G B J := by rw [sum_comm, hv]
  have hr : (∑ u ∈ B, ∑ v ∈ B, mono23 G (red23 J) u v) = 2 * inside23 G B J :=
    twice23 B _ (monoSym23 G _) (by intro v; simp [mono23])
  have H : (∑ u ∈ B, ∑ v ∈ B, a23 G u v) =
      ∑ u ∈ B, ∑ v ∈ B, (mono23 G (red23 J) u v + t u v + t v u) :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => hh u v
  simp only [adeg23, sum_add_distrib, hr, hv, hw] at H
  change vol23 G B B = _ at H
  rw [sumdeg23] at H
  omega

private lemma lossTrue23 (J T : Bag23) : loss23 J T true = (J ∩ T).card := by simp [loss23, red23]

private lemma lossFalse23 (J T : Bag23) : loss23 J T false = 1 + (J \ T).card := by
  have he : J.filter (fun v => v ∉ T) = J \ T := by ext; simp
  have hh : (∑ v ∈ J, if v ∉ T then 1 else 0) = (J \ T).card := by rw [← sum_filter, he]; simp
  simpa [loss23, red23] using hh

private lemma hEq23 (J T : Bag23) : h23 J T = min (J ∩ T).card (1 + (J \ T).card) := by
  rw [h23, lossTrue23, lossFalse23]

private lemma hle23 (J T : Bag23) : h23 J T ≤ (J.card + 1) / 2 := by
  rw [hEq23]
  have he := card_sdiff_add_card_inter J T
  omega

private lemma hit23 (G : Graph23) (B J : Bag23) (sub : J ⊆ B) (v : V23) :
    J ∩ row23 G B v = row23 G J v := by
  ext w; simp only [mem_inter, row23, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sub h.1, h.2⟩⟩

private lemma zeroHit23 (G : Graph23) (B J : Bag23) (hi : ind23 G J) (v : V23) (hv : v ∈ J) :
    h23 J (row23 G B v) = 0 := by
  have hz : J ∩ row23 G B v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hi v hv u (mem_inter.mp hu).1 (mem_filter.mp (mem_inter.mp hu).2).2
  simp [hEq23, hz]

private lemma meritBound23 (G : Graph23) (B J : Bag23) (sub : J ⊆ B) (hi : ind23 G J) :
    merit23 G B J ≤ (B.card - J.card) * ((J.card + 1) / 2) := by
  have hs : (∑ v ∈ J, h23 J (row23 G B v)) = 0 := sum_eq_zero (zeroHit23 G B J hi)
  unfold merit23
  rw [← sum_sdiff sub, hs, add_zero, ← card_sdiff_of_subset sub]
  calc
    _ ≤ ∑ _v ∈ B \ J, ((J.card + 1) / 2) := sum_le_sum fun _ _ => hle23 J _
    _ = _ := by simp

private lemma volSym23 (G : Graph23) (B J : Bag23) : vol23 G B J = vol23 G J B := by
  simp only [vol23, ← adeg23]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => aSym23 G v u

private lemma squareSum23 (G : Graph23) (B : Bag23) :
    (∑ v ∈ B, vol23 G B (row23 G B v)) = ∑ v ∈ B, d23 G B v * d23 G B v := by
  simp only [vol23, row23, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm _ v, ← sum_filter]
  simp [d23, row23]

private def pen23 (n : ℕ) : ℕ := n * n + 16 - 8 * n
private noncomputable def variance23 (G : Graph23) (B : Bag23) : ℕ := ∑ v ∈ B, pen23 (d23 G B v)

private lemma penId23 (n : ℕ) : pen23 n + 8 * n = n * n + 16 := by
  have h : 8 * n ≤ n * n + 16 := by
    rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h <;> nlinarith
  unfold pen23
  omega

private lemma penLow23 (n : ℕ) : 7 ≤ pen23 n + 2 * n := by
  have := penId23 n
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h <;> nlinarith

private lemma scale23 {α : Type*} [DecidableEq α] (b : Finset α) (c : ℕ) (f : α → ℕ) :
    (∑ v ∈ b, c * f v) = c * ∑ v ∈ b, f v := by
  rw [← mul_sum]

private lemma lowV23 (G : Graph23) (B J : Bag23) (sub : J ⊆ B) :
    7 * J.card ≤ variance23 G B + 2 * vol23 G B J := by
  have H : (∑ _v ∈ J, 7) ≤ ∑ v ∈ J, (pen23 (d23 G B v) + 2 * d23 G B v) :=
    sum_le_sum fun _ _ => penLow23 _
  have hh : (∑ v ∈ J, pen23 (d23 G B v)) ≤ variance23 G B := sum_le_sum_of_subset sub
  simp only [sum_add_distrib, scale23, sum_const, nsmul_eq_mul, Nat.cast_id] at H
  unfold vol23
  omega

private lemma atEmpty23 (G : Graph23) (x : V23) : cost23 G x ∅ = edges23 G (R23 G x) := by
  simp [cost23, hEq23, edges23]

private lemma atSingle23 (G : Graph23) (x v : V23) (hv : v ∈ R23 G x) :
    cost23 G x {v} + d23 G (R23 G x) v = edges23 G (R23 G x) + d23 G (S23 G x) v := by
  have he := independentCut23 G (R23 G x) {v} (by simpa) (by simp [ind23])
  simp only [vol23, sum_singleton] at he
  have hj (s : V23) : h23 (row23 G (R23 G x) s) {v} = a23 G v s := by
    rw [hEq23]
    by_cases hvs : G.Adj v s
    · have hin : v ∈ row23 G (R23 G x) s := mem_filter.mpr ⟨hv, hvs.symm⟩
      have hi : row23 G (R23 G x) s ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hin)
      simp [hi, a23, hvs]
    · have hout : v ∉ row23 G (R23 G x) s := fun h => hvs (mem_filter.mp h).2.symm
      have hi : row23 G (R23 G x) s ∩ {v} = ∅ := by ext u; simp; rintro h rfl; exact hout h
      simp [hi, a23, hvs]
  simp only [cost23, hj, adeg23]
  omega

private noncomputable def small23 (G : Graph23) (B I : Bag23) : Bag23 :=
  (B \ I).filter fun v => 2 * d23 G I v ≤ I.card

private noncomputable def big23 (G : Graph23) (B I : Bag23) : Bag23 := (B \ I) \ small23 G B I

private lemma smallSub23 (G : Graph23) (B I : Bag23) : small23 G B I ⊆ B \ I := filter_subset _ _

private lemma pieces23 (G : Graph23) (B I : Bag23) (sub : I ⊆ B) (f : V23 → ℕ) :
    (∑ v ∈ big23 G B I, f v) + (∑ v ∈ small23 G B I, f v) + (∑ v ∈ I, f v) = ∑ v ∈ B, f v := by
  rw [big23, sum_sdiff (smallSub23 G B I), sum_sdiff sub]

private lemma inBig23 (G : Graph23) (B I : Bag23) (v : V23) (hv : v ∈ big23 G B I) :
    v ∈ B \ I ∧ I.card < 2 * d23 G I v := by
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hv
  exact ⟨h₁, by by_contra hh; exact h₂ (mem_filter.mpr ⟨h₁, by omega⟩)⟩

private lemma across23 (G : Graph23) (ht : G.CliqueFree 3) (J : Bag23) {v w : V23}
    (hadj : G.Adj v w) : d23 G J v + d23 G J w ≤ J.card := by
  have H : Disjoint (row23 G J v) (row23 G J w) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact noTriangle23 G ht (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hadj
  unfold d23
  rw [← card_union_of_disjoint H]
  exact card_le_card (union_subset (rowSub23 ..) (rowSub23 ..))

private lemma bigInd23 (G : Graph23) (ht : G.CliqueFree 3) (B I : Bag23) : ind23 G (big23 G B I) := by
  intro u hu v hv he
  have := across23 G ht I he
  have := (inBig23 G B I u hu).2
  have := (inBig23 G B I v hv).2
  omega

private lemma selfZero23 (G : Graph23) (J : Bag23) (hi : ind23 G J) (v : V23) (hv : v ∈ J) :
    d23 G J v = 0 := by
  rw [← adeg23]; exact sum_eq_zero fun u hu => by simp [a23, hi v hv u hu]

private lemma volZero23 (G : Graph23) (J : Bag23) (hi : ind23 G J) : vol23 G J J = 0 :=
  sum_eq_zero (selfZero23 G J hi)

private lemma scoreHit23 (G : Graph23) (B I : Bag23) (sub : I ⊆ B) (v : V23) :
    h23 I (row23 G B v) = min (d23 G I v) (1 + I.card - d23 G I v) := by
  rw [hEq23, hit23 G B I sub]
  have hh := card_sdiff_add_card_inter I (row23 G B v)
  rw [hit23 G B I sub] at hh
  unfold d23
  omega

private lemma vols23 (G : Graph23) (B I X : Bag23) (sub : I ⊆ B) :
    vol23 G X (big23 G B I) + vol23 G X (small23 G B I) + vol23 G X I = vol23 G X B :=
  pieces23 G B I sub (d23 G X)

private lemma crossing23 (G : Graph23) (B I : Bag23) (ht : G.CliqueFree 3) (sub : I ⊆ B)
    (hi : ind23 G I) :
    edges23 G B ≤ vol23 G B (small23 G B I) + vol23 G I (big23 G B I) := by
  let L := small23 G B I
  let Y := big23 G B I
  have H (X : Bag23) : vol23 G X Y + vol23 G X L + vol23 G X I = vol23 G B X :=
    (vols23 G B I X sub).trans (volSym23 ..)
  have a := H B; have b := H I; have c := H Y; have d := H L
  rw [sumdeg23] at a
  rw [volZero23 _ _ hi] at b
  rw [volZero23 _ _ (bigInd23 G ht B I), volSym23 G Y I, volSym23 G Y L] at c
  rw [volSym23 G L I] at d
  change edges23 G B ≤ vol23 G B L + vol23 G I Y
  omega

private lemma levelSums23 (G : Graph23) (B I : Bag23) (sub : I ⊆ B) (hi : ind23 G I) :
    let L := small23 G B I
    let Y := big23 G B I
    merit23 G B I + vol23 G I Y = vol23 G I L + Y.card * (I.card + 1) ∧
      vol23 G I L ≤ L.card * (I.card / 2) ∧
      Y.card * (I.card / 2 + 1) ≤ vol23 G I Y := by
  let L := small23 G B I
  let Y := big23 G B I
  let f := fun v => h23 I (row23 G B v)
  have hi₀ : (∑ v ∈ I, f v) = 0 := sum_eq_zero (zeroHit23 G B I hi)
  have hl (v : V23) (hv : v ∈ L) : 2 * d23 G I v ≤ I.card := (mem_filter.mp hv).2
  have hy (v : V23) (hv : v ∈ Y) : I.card < 2 * d23 G I v := (inBig23 G B I v hv).2
  have hf (v : V23) : f v = min (d23 G I v) (1 + I.card - d23 G I v) := scoreHit23 G B I sub v
  have ha : (∑ v ∈ L, f v) = vol23 G I L := by
    refine sum_congr rfl fun v hv => ?_; have := hl v hv; rw [hf]; omega
  have hb : (∑ v ∈ Y, f v) + vol23 G I Y = Y.card * (I.card + 1) := by
    have hh : (∑ v ∈ Y, (f v + d23 G I v)) = ∑ _v ∈ Y, (I.card + 1) := by
      refine sum_congr rfl fun v hv => ?_
      have := hy v hv; have hd : d23 G I v ≤ I.card := card_le_card (rowSub23 ..); rw [hf]; omega
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, vol23, Nat.mul_add] using hh
  have htot : (∑ v ∈ Y, f v) + (∑ v ∈ L, f v) + (∑ v ∈ I, f v) = merit23 G B I :=
    pieces23 G B I sub f
  dsimp only
  refine ⟨by change _ + vol23 G I Y = vol23 G I L + Y.card * _; omega, ?_, ?_⟩
  · calc _ ≤ ∑ _v ∈ L, I.card / 2 := sum_le_sum fun v hv => by have := hl v hv; omega
         _ = _ := by simp [L]
  · have H : (∑ _v ∈ Y, (I.card / 2 + 1)) ≤ vol23 G I Y :=
      sum_le_sum fun v hv => by have := hy v hv; omega
    simpa [Y] using H

private lemma largeNumerals23 (n k : ℕ) (hn : n ≤ 9) (hk : k ≤ n) :
    (22 - n) * ((n - k) * ((k + 1) / 2)) + 16 * n < 320 := by
  have h : ∀ u v : Fin 10, v.val ≤ u.val →
      (22 - u.val) * ((u.val - v.val) * ((v.val + 1) / 2)) + 16 * u.val < 320 := by decide +kernel
  exact h ⟨n, by omega⟩ ⟨k, by omega⟩ hk

private lemma tenOptions23 (k f : ℕ) (hk : k ≤ 10) (lo : 14 ≤ f)
    (hi : f ≤ (10 - k) * ((k + 1) / 2)) : (k = 3 ∧ f = 14) ∨ (k = 5 ∧ f ≤ 15) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma tenBound23 (G : Graph23) (B I : Bag23) (hc : B.card = 10) (ht : G.CliqueFree 3)
    (sub : I ⊆ B) (hi : ind23 G I) (he : 20 ≤ edges23 G B)
    (hd : ∀ v ∈ B, 2 * d23 G B v + 8 ≤ edges23 G B)
    (hm : 40 + 6 * edges23 G B + variance23 G B ≤ 12 * merit23 G B I) : False := by
  have hb := meritBound23 G B I sub hi
  rw [hc] at hb
  have hk := card_le_card sub
  let L := small23 G B I
  let Y := big23 G B I
  have sz : Y.card + L.card + I.card = 10 := by simpa [Y, L, hc] using pieces23 G B I sub (fun _ => 1)
  have ht' : edges23 G B ≤ vol23 G B L + vol23 G I Y := crossing23 G B I ht sub hi
  have hcap : 2 * vol23 G B L + L.card * 8 ≤ L.card * edges23 G B := by
    have H := sum_le_sum (s := L) fun v hv => hd v (sdiff_subset (smallSub23 G B I hv))
    simpa only [vol23, sum_add_distrib, scale23, sum_const, nsmul_eq_mul, Nat.cast_id] using H
  have hs := levelSums23 G B I sub hi
  have hvol : vol23 G I Y + vol23 G I L = vol23 G B I := by
    have H := vols23 G B I I sub
    rw [volZero23 G I hi, volSym23 G I B, add_zero] at H
    exact H
  have lv := lowV23 G B I sub
  rcases tenOptions23 I.card (merit23 G B I) (by omega) (by omega) hb with ⟨hk3, hm14⟩ | ⟨hk5, hm15⟩
  · rw [hk3] at hs sz lv
    change merit23 G B I + vol23 G I Y = vol23 G I L + Y.card * 4 ∧
      vol23 G I L ≤ L.card * 1 ∧ Y.card * 2 ≤ vol23 G I Y at hs
    have hL0 : L.card = 0 := by omega
    rw [hL0] at hcap
    omega
  · rw [hk5] at hs sz lv
    change merit23 G B I + vol23 G I Y = vol23 G I L + Y.card * 6 ∧
      vol23 G I L ≤ L.card * 2 ∧ Y.card * 3 ≤ vol23 G I Y at hs
    rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 ∨ L.card = 3 ∨ L.card = 4 ∨ L.card = 5 by omega)
      with hL | hL | hL | hL | hL | hL <;> rw [hL] at hcap sz hs <;> omega

private theorem degree_le_11_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool, 38 < ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then (1 : ℕ) else 0) :
    ∀ v : Fin 23, G.degree v ≤ 11 := by
  by_contra! hex
  obtain ⟨x, _, mx'⟩ := exists_max_image (univ : Finset V23) (fun v => G.degree v) univ_nonempty
  obtain ⟨v₀, hv₀⟩ := hex
  have hx : 12 ≤ G.degree x := le_trans hv₀ (mx' v₀ (mem_univ v₀))
  have mx : ∀ v : V23, G.degree v ≤ G.degree x := fun v => mx' v (mem_univ v)
  have bad : ∀ T : Bag23, 20 ≤ cost23 G x T := by
    intro T
    have hc := hbad (paint23 G x T)
    rw [exactCost23 G x ht T] at hc
    omega
  let B := R23 G x
  let A := S23 G x
  have ha : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have hc : B.card + A.card = 22 := by
    have h := sep23 G x (fun _ => 1)
    simp at h
    exact h
  have hApos : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, _, hp⟩ := exists_max_image A (fun s => merit23 G B (row23 G B s)) hApos
  let I := row23 G B i
  have sub : I ⊆ B := rowSub23 ..
  have indI : ind23 G I := indRow23 G ht B i
  have he : 20 ≤ edges23 G B := by simpa only [atEmpty23] using bad ∅
  let sq := ∑ v ∈ B, d23 G B v * d23 G B v
  have eq : variance23 G B + 16 * edges23 G B = sq + 16 * B.card := by
    have h := sum_congr (s₁ := B) rfl fun v _ => penId23 (d23 G B v)
    simp only [sum_add_distrib, scale23, sum_const, nsmul_eq_mul, Nat.cast_id] at h
    change variance23 G B + 8 * vol23 G B B = sq + B.card * 16 at h
    rw [sumdeg23] at h
    omega
  have failN (v : V23) (hv : v ∈ B) :
      20 + vol23 G B (row23 G B v) ≤ edges23 G B + ∑ s ∈ A, h23 (row23 G B s) (row23 G B v) := by
    have hh := independentCut23 G B (row23 G B v) (rowSub23 ..) (indRow23 G ht _ _)
    have hc' := bad (row23 G B v)
    unfold cost23 at hc'
    change inside23 G B (row23 G B v) + ∑ s ∈ A, h23 (row23 G B s) (row23 G B v) ≥ 20 at hc'
    omega
  have lower : B.card * 20 + sq ≤ B.card * edges23 G B + ∑ s ∈ A, merit23 G B (row23 G B s) := by
    have hh := sum_le_sum failN
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, squareSum23] at hh
    unfold merit23
    rw [sum_comm]
    exact hh
  have upper : (∑ s ∈ A, merit23 G B (row23 G B s)) ≤ A.card * merit23 G B I := by
    simpa [I] using sum_le_sum hp
  by_cases h₁ : B.card = 10
  · have h₂ : A.card = 12 := by omega
    rw [h₁] at lower eq
    rw [h₂] at upper
    refine tenBound23 G B I h₁ ht sub indI he ?_ (by omega)
    intro v hv
    have hh := bad {v}
    have h₃ : cost23 G x {v} + d23 G B v = edges23 G B + d23 G A v := atSingle23 G x v hv
    have h₄ : G.degree v = d23 G B v + d23 G A v + a23 G v x := totaldeg23 G x v
    have := mx v
    omega
  · have num := largeNumerals23 B.card I.card (by omega) (card_le_card sub)
    have prod := Nat.mul_le_mul_left A.card (meritBound23 G B I sub indI)
    have hh : 22 - B.card = A.card := by omega
    rw [hh] at num
    have hB9 : B.card ≤ 9 := by omega
    have e₁ : 320 + B.card * edges23 G B ≤ 16 * edges23 G B + B.card * 20 := by
      nlinarith only [hB9, he]
    omega

end HighDegreeSplit23


namespace LargeIndependent23

open SimpleGraph Finset
open scoped BigOperators Classical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem num_ten (e : ℕ) (he : 20 ≤ e) (hu : e ≤ 25) :
    ∀ (h : Fin 11) (K : Fin 26), K.val ≤ e → K.val ≤ h.val * (10 - h.val) →
      4 * (e - K.val) ≤ (10 - h.val) ^ 2 →
      10 * e + 13 * min K.val (h.val * (10 - h.val) - K.val) <
        200 + K.val ^ 2 / max 1 h.val + (2 * e - K.val) ^ 2 / max 1 (10 - h.val) := by
  interval_cases e <;> decide +kernel

private theorem turan_small10 : ∀ t : Fin 11,
    4 * ((t.val ^ 2 - (t.val % 2) ^ 2) * (2 - 1) / (2 * 2) + (t.val % 2).choose 2) ≤ t.val ^ 2 := by
  decide +kernel

private theorem independent_incidence_bound10 {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (tf : B.CliqueFree 3) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) (small : Iᶜ.card ≤ 10) :
    let K := ∑ i ∈ I, B.degree i
    K ≤ B.edgeFinset.card ∧ 4 * (B.edgeFinset.card - K) ≤ Iᶜ.card ^ 2 := by
  let H := B.between (I : Set V) (Iᶜ : Finset V)
  have disj : Disjoint (I : Set V) (Iᶜ : Finset V) := by
    rw [Finset.coe_compl]; exact disjoint_compl_right
  have hb : H.IsBipartiteWith I (Iᶜ : Finset V) := between_isBipartiteWith disj
  have hs : H ≤ B := between_le
  have same (x : V) (hx : x ∈ I) : H.degree x = B.degree x := by
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    congr 1; ext y; simp only [mem_neighborFinset]
    exact ⟨fun h => hs h, fun h => ⟨h, Or.inl ⟨hx, mem_compl.mpr fun hy => ind x hx y hy h⟩⟩⟩
  have kept : (∑ x ∈ I, B.degree x) = H.edgeFinset.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hb]
    exact sum_congr rfl fun x h => (same x h).symm
  let T := Iᶜ
  let D := B.induce (T : Set V)
  have omitted : B.edgeFinset \ H.edgeFinset ⊆
      D.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨xy, nh⟩ := mem_sdiff.mp he
      have adj : B.Adj x y := by simpa using xy
      have notBetween : ¬H.Adj x y := by simpa using nh
      have xt : x ∈ T := mem_compl.mpr fun xi =>
        notBetween ⟨adj, Or.inl ⟨xi, mem_compl.mpr fun yi => ind x xi y yi adj⟩⟩
      have yt : y ∈ T := mem_compl.mpr fun yi =>
        notBetween ⟨adj, Or.inr ⟨mem_compl.mpr fun xi => ind x xi y yi adj, yi⟩⟩
      refine mem_map.mpr ⟨s(⟨x, xt⟩, ⟨y, yt⟩), ?_, by simp⟩
      exact mem_edgeFinset.mpr (show D.Adj ⟨x, xt⟩ ⟨y, yt⟩ from adj)
  have dc : D.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have dt := dc.card_edgeFinset_le (r := 2)
  have cardT : Fintype.card ↑(↑T : Set V) = T.card := by simp
  dsimp only at dt
  rw [cardT] at dt
  have numer : 4 * ((T.card ^ 2 - (T.card % 2) ^ 2) * (2 - 1) / (2 * 2) + (T.card % 2).choose 2) ≤ T.card ^ 2 :=
    turan_small10 ⟨T.card, by change Iᶜ.card < 11; omega⟩
  have size := card_le_card omitted
  rw [card_map] at size
  have part : (B.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card = B.edgeFinset.card :=
    card_sdiff_add_card_eq_card (edgeFinset_mono hs)
  dsimp only
  rw [kept]
  refine ⟨card_le_card (edgeFinset_mono hs), ?_⟩
  have count : B.edgeFinset.card - H.edgeFinset.card ≤ D.edgeFinset.card := by omega
  exact (Nat.mul_le_mul_left 4 count).trans ((Nat.mul_le_mul_left 4 dt).trans numer)

private theorem independent_neighborhood_penalty10 {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (I : Finset V) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let K := ∑ x ∈ I, B.degree x
    let k (x : V) := (I.filter (B.Adj x)).card
    K ≤ I.card * Iᶜ.card ∧ (∑ x, min (k x) (I.card - k x)) ≤ min K (I.card * Iᶜ.card - K) := by
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  have total : (∑ x, k x) = K := by
    simp only [k, card_filter, K]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl fun x _ => by simp only [adj_comm]
  have zeroI (x : V) (hx : x ∈ I) : k x = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (ind x hx))
  have kt : (∑ x ∈ I', k x) = K := by
    have q := sum_add_sum_compl I k
    have z : (∑ x ∈ I, k x) = 0 := sum_eq_zero zeroI
    change _ + (∑ x ∈ I', k x) = _ at q
    omega
  have k_le (x : V) : k x ≤ I.card := card_filter_le _ _
  have capacity : K ≤ I.card * I'.card := by
    have q := sum_le_sum (s := I') fun x _ => k_le x
    simpa [kt, Nat.mul_comm] using q
  dsimp only
  change K ≤ I.card * I'.card ∧ (∑ x, min (k x) (I.card - k x)) ≤ min K (I.card * I'.card - K)
  refine ⟨capacity, ?_⟩
  have L := sum_le_sum (s := univ) fun x _ => min_le_left (k x) (I.card - k x)
  rw [total] at L
  apply le_min L
  have z : (∑ x ∈ I, min (k x) (I.card - k x)) = 0 :=
    sum_eq_zero fun x hx => by simp [zeroI x hx]
  have q := sum_add_sum_compl I fun x => min (k x) (I.card - k x)
  change _ + (∑ x ∈ I', _) = _ at q
  have R := sum_le_sum (s := I') fun x _ => min_le_right (k x) (I.card - k x)
  have ksum : (∑ x ∈ I', ((I.card - k x) + k x)) = I'.card * I.card := by
    calc _ = ∑ _x ∈ I', I.card := sum_congr rfl fun x _ => Nat.sub_add_cancel (k_le x)
         _ = _ := by simp
  rw [sum_add_distrib, kt, Nat.mul_comm] at ksum
  omega

private theorem ten_independent_bound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (order : Fintype.card V = 10) (tf : B.CliqueFree 3)
    (many : 20 ≤ B.edgeFinset.card) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let k (x : V) := (I.filter (B.Adj x)).card
    10 * B.edgeFinset.card + 13 * (∑ x, min (k x) (I.card - k x)) <
      200 + (∑ x, B.degree x ^ 2) := by
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  let e := B.edgeFinset.card
  let s₁ := ∑ i ∈ I, B.degree i ^ 2
  let s₂ := ∑ i ∈ I', B.degree i ^ 2
  have partI : I.card + I'.card = 10 := by
    have bound := card_le_univ I; rw [order] at bound; simp only [I', card_compl, order]; omega
  have cardT : I'.card ≤ 10 := by omega
  have Tdef : I'.card = 10 - I.card := by omega
  obtain ⟨Ke, em⟩ := independent_incidence_bound10 B tf I ind cardT
  change K ≤ e at Ke
  change 4 * (e - K) ≤ I'.card ^ 2 at em
  obtain ⟨capacity, total_min⟩ := independent_neighborhood_penalty10 B I ind
  change K ≤ I.card * I'.card at capacity
  change (∑ x, min (k x) (I.card - k x)) ≤ min K (I.card * I'.card - K) at total_min
  have ds := sum_add_sum_compl I fun x => B.degree x
  rw [B.sum_degrees_eq_twice_card_edges] at ds
  change K + (∑ x ∈ I', B.degree x) = 2 * e at ds
  have dT : (∑ x ∈ I', B.degree x) = 2 * e - K := by omega
  have sqs := sum_add_sum_compl I fun x => B.degree x ^ 2
  change s₁ + s₂ = _ at sqs
  have c₁ := sq_sum_le_card_mul_sum_sq (s := I) (f := fun x => B.degree x)
  have c₂ := sq_sum_le_card_mul_sum_sq (s := I') (f := fun x => B.degree x)
  rw [dT] at c₂
  change K ^ 2 ≤ I.card * s₁ at c₁
  change _ ≤ I'.card * s₂ at c₂
  have divide (z h s : ℕ) (p : z ≤ h * s) : z / max 1 h ≤ s := by
    calc _ ≤ (max 1 h * s) / max 1 h := Nat.div_le_div_right (p.trans (Nat.mul_le_mul_right s (le_max_right 1 h)))
         _ = s := Nat.mul_div_cancel_left s (by positivity)
  have b₁ := divide _ _ _ c₁
  have b₂ := divide _ _ _ c₂
  have emax : e ≤ 25 := by
    have bound := tf.card_edgeFinset_le (r := 2)
    change B.edgeFinset.card ≤ _
    norm_num [order] at bound
    exact bound
  have num := num_ten e many emax ⟨I.card, by omega⟩ ⟨K, by omega⟩ Ke (Tdef ▸ capacity) (Tdef ▸ em)
  dsimp only at num
  rw [← Tdef] at num
  change 10 * e + 13 * (∑ x, min (k x) (I.card - k x)) < _
  omega

private theorem ordered_edges10 {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] :
    (∑ x, ∑ y, if B.Adj x y then 1 else 0) = 2 * B.edgeFinset.card := by
  rw [← B.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  simp [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]

private theorem even_cost23 (G : SimpleGraph (Fin 23)) (f : Fin 23 → Bool) :
    2 ∣ ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0 := by
  let M : SimpleGraph (Fin 23) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  exact ⟨M.edgeFinset.card, ordered_edges10 M⟩

private theorem sum_neighborhood_cut_loss10 {V : Type*} [Fintype V] (B : SimpleGraph V) (tf : B.CliqueFree 3) :
    (∑ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1 : ℕ) else 0)) +
      2 * (∑ x, B.degree x ^ 2) = Fintype.card V * (2 * B.edgeFinset.card) := by
  let leg (r x y : V) : ℕ := if B.Adj x y ∧ B.Adj r x then 1 else 0
  have point (r x y : V) :
      (if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then 1 else 0) + leg r x y + leg r y x =
      (if B.Adj x y then 1 else 0) := by
    have no : ¬(B.Adj x y ∧ B.Adj r x ∧ B.Adj r y) := fun ⟨xy, rx, ry⟩ =>
      tf {r, x, y} (is3Clique_triple_iff.mpr ⟨rx, ry, xy⟩)
    by_cases xy : B.Adj x y <;> by_cases rx : B.Adj r x <;> by_cases ry : B.Adj r y <;>
      simp_all [leg, adj_comm]
  have once (r : V) : (∑ x, ∑ y, leg r x y) = ∑ x ∈ B.neighborFinset r, B.degree x := by
    rw [neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases rx : B.Adj r x
    · simp [leg, rx, ← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]
    · simp [leg, rx]
  have byRoot (r : V) :
      (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1 : ℕ) else 0) +
        2 * (∑ x ∈ B.neighborFinset r, B.degree x) = 2 * B.edgeFinset.card := by
    have e := ordered_edges10 B
    have sums := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ =>
      sum_congr (s₁ := (univ : Finset V)) rfl fun y _ => point r x y
    simp only [sum_add_distrib] at sums
    have swap : (∑ x, ∑ y, leg r y x) = ∑ x, ∑ y, leg r x y := sum_comm
    rw [swap, once] at sums
    change _ + _ + _ = _ at sums
    omega
  have transposed : (∑ r, ∑ x ∈ B.neighborFinset r, B.degree x) = ∑ x, B.degree x ^ 2 := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, sq]
    congr 1
    rw [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1; ext y; simp [adj_comm]
  have total := sum_congr (s₁ := (univ : Finset V)) rfl fun r _ => byRoot r
  simp only [sum_add_distrib, ← mul_sum, transposed, sum_const, card_univ, smul_eq_mul] at total
  rw [total]
  ring

private theorem indep_card_le_12_of_bad23 (G : SimpleGraph (Fin 23)) (tf : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool, 38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (S : Finset (Fin 23)) (ind : ∀ a ∈ S, ∀ a' ∈ S, ¬ G.Adj a a') :
    S.card ≤ 12 := by
  by_contra! size'
  have size : 13 ≤ S.card := by omega
  obtain ⟨A, sub, order⟩ := exists_subset_card_eq size
  let U := Aᶜ
  let B : SimpleGraph U := G.induce (U : Set (Fin 23))
  let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 23) (u : Fin 23)
  have aorder : Fintype.card A = 13 := by rwa [Fintype.card_coe]
  have uorder : Fintype.card U = 10 := by simp [U, order]
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI (a : A) (x : U) (hx : x ∈ I a) (y : U) (hy : y ∈ I a) : ¬ B.Adj x y :=
    fun xy => tf {(a : Fin 23), (x : Fin 23), (y : Fin 23)}
      (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2, xy⟩)
  have splitSum (w : Fin 23 → ℕ) : (∑ x, w x) = (∑ a : A, w a) + (∑ u : U, w u) := by
    rw [Finset.sum_coe_sort, Finset.sum_coe_sort]
    exact (sum_add_sum_compl A w).symm
  have extend (b : U → Bool)
      (bound : (∑ u : U, ∑ z : U, if B.Adj u z ∧ b u = b z then 1 else 0) +
        2 * (∑ a : A, min (((I a).filter fun u => b u = true).card)
          ((I a).card - ((I a).filter fun u => b u = true).card)) < 40) : False := by
    let k (a : A) := ((I a).filter fun u => b u = true).card
    let choice (a : A) := decide (k a ≤ (I a).card - k a)
    let col (x : Fin 23) := if ha : x ∈ A then choice ⟨x, ha⟩ else b ⟨x, mem_compl.mpr ha⟩
    let f (x y : Fin 23) : ℕ := if G.Adj x y ∧ col x = col y then 1 else 0
    have ca (a : A) : col a = choice a := by simp [col, a.property]
    have cu (u : U) : col u = b u := by simp [col, mem_compl.mp u.property]
    have sym (x y : Fin 23) : f x y = f y x := by simp [f, adj_comm, eq_comm]
    have uu (u z : U) : f u z = (if B.Adj u z ∧ b u = b z then 1 else 0) := by simp [f, cu, B]
    have aa (a a' : A) : f a a' = 0 := by simp [f, ind a (sub a.property) a' (sub a'.property)]
    have red (a : A) : (∑ u : U, if G.Adj (a : Fin 23) (u : Fin 23) ∧ b u = true then 1 else 0) = k a := by
      rw [← card_filter]; congr 1; ext u; simp [I]
    have blue (a : A) : (∑ u : U, if G.Adj (a : Fin 23) (u : Fin 23) ∧ b u = false then 1 else 0) =
        (I a).card - k a := by
      have q := Finset.card_filter_add_card_filter_not (fun u : U => b u = true) (s := I a)
      have q' : (∑ u : U, if G.Adj (a : Fin 23) (u : Fin 23) ∧ b u = false then 1 else 0) =
          ((I a).filter fun u => ¬b u = true).card := by
        rw [← card_filter]; congr 1; ext u; simp [I]
      change k a + _ = _ at q
      omega
    have towards (a : A) : (∑ u : U, f a u) = min (k a) ((I a).card - k a) := by
      by_cases pick : k a ≤ (I a).card - k a
      · have colA : choice a = true := by simp [choice, pick]
        simpa [f, ca, cu, colA, eq_comm (a := true), min_eq_left pick] using red a
      · have colA : choice a = false := by simp [choice, pick]
        simpa [f, ca, cu, colA, eq_comm (a := false), min_eq_right (by omega : (I a).card - k a ≤ k a)]
          using blue a
    have atA (a : A) : (∑ x, f a x) = ∑ u : U, f a u := by rw [splitSum]; simp [aa]
    have atU (u : U) : (∑ x, f u x) = (∑ a : A, f a u) + ∑ z : U, f u z := by
      rw [splitSum]
      exact congrArg (fun t : ℕ => t + ∑ z : U, f u z) (sum_congr rfl fun a _ => sym u a)
    have ev := even_cost23 G col
    change 2 ∣ ∑ x, ∑ y, f x y at ev
    have hb := hbad col
    change 38 < ∑ x, ∑ y, f x y at hb
    suffices h : (∑ x, ∑ y, f x y) < 40 by omega
    rw [splitSum fun x => ∑ y, f x y]
    simp_rw [atA, atU]
    rw [sum_add_distrib, show (∑ u : U, ∑ a : A, f a u) = ∑ a : A, ∑ u : U, f a u from sum_comm]
    simp_rw [towards, uu]
    change _ + 2 * (∑ a : A, min (k a) ((I a).card - k a)) < 40 at bound
    omega
  by_cases many : 20 ≤ B.edgeFinset.card
  · let k (a : A) (r : U) := ((I a).filter (B.Adj r)).card
    let loss (a : A) (r : U) := min (k a r) ((I a).card - k a r)
    have single (a : A) : 10 * B.edgeFinset.card + 13 * (∑ r, loss a r) < 200 + (∑ x, B.degree x ^ 2) :=
      ten_independent_bound (V := U) B uorder tfB many (I a) (indI a)
    have total := sum_le_sum (s := (univ : Finset A)) fun a _ =>
      show (10 * B.edgeFinset.card + 13 * (∑ r, loss a r)) + 1 ≤ _ from single a
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, aorder, smul_eq_mul] at total
    have core : (∑ r : U, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1 : ℕ) else 0)) +
        2 * (∑ x : U, B.degree x ^ 2) = 10 * (2 * B.edgeFinset.card) := by
      have q := sum_neighborhood_cut_loss10 (V := U) B tfB
      rw [uorder] at q
      exact q
    have someRoot : ∃ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1 : ℕ) else 0) +
        2 * (∑ a, loss a r) < 40 := by
      by_contra! bad
      have no := sum_le_sum (s := (univ : Finset U)) fun r _ => bad r
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, uorder, smul_eq_mul] at no
      rw [show (∑ r, ∑ a, loss a r) = ∑ a, ∑ r, loss a r from sum_comm] at no
      omega
    obtain ⟨r, hr⟩ := someRoot
    apply extend fun u => decide (B.Adj r u)
    convert! hr using 1
    simp only [loss, k, decide_eq_decide, decide_eq_true_eq]
  · apply extend fun _ => true
    simp only [and_true, filter_true, Nat.sub_self, Nat.min_zero, sum_const_zero, mul_zero, add_zero]
    calc _ = 2 * B.edgeFinset.card := ordered_edges10 (V := U) B
         _ < 40 := by omega

end LargeIndependent23


namespace Erdos23FiniteLocal

open Finset
open scoped BigOperators

private def sampledColor {V : Type*} (fixed : V → Option Bool) (coins : V → Bool) (i : V) : Bool :=
  (fixed i).getD (coins i)

private def doubledExpectedWeight {V : Type*} (fixed : V → Option Bool) (w : V → V → ℤ) (i j : V) : ℤ :=
  match fixed i, fixed j with
  | .some x, .some y => if x = y then 2 * w i j else 0
  | _, _ => w i j

private def flipped {V : Type*} [DecidableEq V] (i : V) (c : V → Bool) (j : V) : Bool :=
  if j = i then !(c j) else c j

private theorem flipped_flipped {V : Type*} [DecidableEq V] (i : V) (c : V → Bool) :
    flipped i (flipped i c) = c := by
  funext j
  by_cases hj : j = i <;> simp [flipped, hj]

private def flipCoin {V : Type*} [DecidableEq V] (i : V) : (V → Bool) ≃ (V → Bool) where
  toFun := flipped i
  invFun := flipped i
  left_inv := flipped_flipped i
  right_inv := flipped_flipped i

private theorem flipCoin_eq {V : Type*} [DecidableEq V] (i : V) (c : V → Bool) :
    (flipCoin i c) i = !(c i) := by
  simp [flipCoin, flipped]

private theorem flipCoin_ne {V : Type*} [DecidableEq V] (i j : V) (c : V → Bool) (h : j ≠ i) :
    (flipCoin i c) j = c j := by
  simp [flipCoin, flipped, h]

private theorem coin_sum_of_free {V : Type*} [DecidableEq V] [Fintype V]
    (fixed : V → Option Bool) (z : ℤ) (i j : V)
    (hne : i ≠ j) (hi : fixed i = none) :
    2 * (∑ c : V → Bool, if sampledColor fixed c i = sampledColor fixed c j then z else 0) =
      (Fintype.card (V → Bool) : ℤ) * z := by
  classical
  let score (c : V → Bool) := if sampledColor fixed c i = sampledColor fixed c j then z else 0
  have hterm (c : V → Bool) : score c + score (flipCoin i c) = z := by
    unfold score
    simp only [sampledColor, hi, Option.getD_none, flipCoin_eq, flipCoin_ne i j c hne.symm]
    cases c i <;> cases (fixed j).getD (c j) <;> simp
  change 2 * (∑ c, score c) = _
  calc
    _ = (∑ c, score c) + ∑ c, score (flipCoin i c) := by rw [(flipCoin i).sum_comp, two_mul]
    _ = _ := by rw [← sum_add_distrib]; simp [hterm]

private theorem sum_coin_edge {V : Type*} [DecidableEq V] [Fintype V]
    (fixed : V → Option Bool) (w : V → V → ℤ)
    (hdiag : ∀ i, w i i = 0) (i j : V) :
    2 * (∑ c : V → Bool, if sampledColor fixed c i = sampledColor fixed c j then w i j else 0) =
      (Fintype.card (V → Bool) : ℤ) * doubledExpectedWeight fixed w i j := by
  classical
  by_cases hij : i = j
  · subst j; simp [hdiag, doubledExpectedWeight]; split <;> simp
  cases hi : fixed i with
  | none => simpa [doubledExpectedWeight, hi] using coin_sum_of_free fixed (w i j) i j hij hi
  | some a =>
    cases hj : fixed j with
    | none =>
      simpa [doubledExpectedWeight, hi, hj, eq_comm (a := sampledColor fixed _ j)] using
        coin_sum_of_free fixed (w i j) j i (Ne.symm hij) hj
    | some b =>
      by_cases hab : a = b
      · simp [doubledExpectedWeight, sampledColor, hi, hj, hab]; ring
      · simp [doubledExpectedWeight, sampledColor, hi, hj, hab]

private theorem doubledExpectedWeight_bound {V : Type*} [DecidableEq V] [Fintype V]
    (fixed : V → Option Bool) (w : V → V → ℤ)
    (hdiag : ∀ i, w i i = 0) (threshold : ℤ)
    (hcut : ∀ c : V → Bool, threshold ≤ ∑ i, ∑ j, if c i = c j then w i j else 0) :
    2 * threshold ≤ ∑ i, ∑ j, doubledExpectedWeight fixed w i j := by
  classical
  let M : ℤ := Fintype.card (V → Bool)
  have hM : 0 < M := Int.natCast_pos.2 (Fintype.card_pos (α := V → Bool))
  have low := sum_le_sum (s := (univ : Finset (V → Bool)))
    fun (c : V → Bool) _ => hcut (sampledColor fixed c)
  simp only [sum_const, card_univ, nsmul_eq_mul] at low
  have eqavg : 2 * (∑ c : V → Bool, ∑ i, ∑ j,
      if sampledColor fixed c i = sampledColor fixed c j then w i j else 0) =
      M * ∑ i, ∑ j, doubledExpectedWeight fixed w i j := by
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (V → Bool)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := (univ : Finset (V → Bool)))]
    refine sum_congr rfl fun j _ => ?_
    simpa only [M, mul_sum] using sum_coin_edge fixed w hdiag i j
  have hh := mul_le_mul_of_nonneg_left low (by decide : (0 : ℤ) ≤ 2)
  rw [eqavg, show 2 * (M * threshold) = M * (2 * threshold) by ring] at hh
  exact (mul_le_mul_iff_right₀ hM).1 hh

end Erdos23FiniteLocal

section SparseCapSection
open Finset SimpleGraph
open scoped BigOperators Classical

/-!
Degree restrictions for a potential low-minimum-degree obstruction on twenty-three vertices.
-/

open Finset SimpleGraph
open scoped BigOperators Classical


private noncomputable def edgeWeight {V : Type*} (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

private theorem edgeWeight_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (∑ y, edgeWeight G x y) = G.degree x := by
  unfold edgeWeight
  rw [sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rfl

private theorem sum_neighbor_degrees_le_of_bad_cut (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (v : Fin 23) : 20 + (∑ x ∈ G.neighborFinset v, G.degree x) ≤ G.edgeFinset.card := by
  let c (x : Fin 23) := decide (G.Adj v x)
  let mono (x y : Fin 23) : ℕ := if G.Adj x y ∧ c x = c y then 1 else 0
  let row (x y : Fin 23) : ℕ := if G.Adj v x then edgeWeight G x y else 0
  have hpoint (x y : Fin 23) : mono x y + row x y + row y x = edgeWeight G x y := by
    by_cases hxy : G.Adj x y
    · by_cases hx : G.Adj v x
      · have hy : ¬G.Adj v y := fun hy =>
          G.isIndepSet_neighborSet_of_triangleFree ht v hx hy hxy.ne hxy
        simp [mono, row, c, hx, hy, edgeWeight, hxy]
      · by_cases hy : G.Adj v y <;> simp [mono, row, c, hx, hy, hxy, hxy.symm, edgeWeight]
    · simp [mono, row, hxy, edgeWeight, show ¬G.Adj y x from fun h => hxy h.symm]
  have hs := sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun y _ => hpoint x y
  have hrow : (∑ x, ∑ y, row x y) = ∑ x ∈ G.neighborFinset v, G.degree x := by
    simp only [row, ← ite_sum_zero, edgeWeight_degree, ← sum_filter, ← G.neighborFinset_eq_filter]
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun x y => row y x), hrow] at hs
  simp only [edgeWeight_degree, G.sum_degrees_eq_twice_card_edges] at hs
  have hlose := hbad c
  change 38 < ∑ x, ∑ y, mono x y at hlose
  omega

private theorem sum_neighbor_degrees (G : SimpleGraph (Fin 23)) :
    (∑ v, ∑ x ∈ G.neighborFinset v, G.degree x) = ∑ x, G.degree x ^ 2 := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    (∑ v, if G.Adj v x then G.degree x else 0) =
        ∑ v, if G.Adj x v then G.degree x else 0 := by
      exact sum_congr rfl fun v _ => by rw [G.adj_comm v x]
    _ = G.degree x ^ 2 := by
      rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, Nat.nsmul_eq_mul,
        G.card_neighborFinset_eq_degree, pow_two]

private theorem degree_square_lower (d : ℕ) : 19 * d ≤ d ^ 2 + 90 := by
  have hz : 0 ≤ ((d : ℤ) - 9) * ((d : ℤ) - 10) := by
    by_cases hd : d ≤ 9
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact_mod_cast (show (19 : ℤ) * d ≤ (d : ℤ) ^ 2 + 90 by nlinarith)

private theorem degree_square_lower_small (d : ℕ) (hd : d ≤ 7) : 19 * d + 6 ≤ d ^ 2 + 90 := by
  have hz : (2 : ℤ) * 3 ≤ (9 - (d : ℤ)) * (10 - (d : ℤ)) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  exact_mod_cast (show (19 : ℤ) * d + 6 ≤ (d : ℤ) ^ 2 + 90 by nlinarith)

/-- A triangle-free graph on twenty-three vertices with a vertex of degree at
most seven and no cut losing at most nineteen edges has at most 106 edges. -/
private theorem edges_le_106_of_sparse23_low_obstruction (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3) (v : Fin 23) (hd : G.degree v ≤ 7)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) :
    G.edgeFinset.card ≤ 106 := by
  have hupper := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_neighbor_degrees_le_of_bad_cut G ht hbad x
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
    sum_neighbor_degrees] at hupper
  have hpoint (x : Fin 23) :
      19 * G.degree x + (if x = v then 6 else 0) ≤ G.degree x ^ 2 + 90 := by
    by_cases h : x = v
    · subst x
      simpa using degree_square_lower_small (G.degree v) hd
    · simpa [h] using degree_square_lower (G.degree x)
  have hlower := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ => hpoint x
  simp only [sum_add_distrib, ← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_ite_eq',
    mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hlower
  rw [← Nat.mul_assoc] at hlower
  omega

private theorem mono_count_even (G : SimpleGraph (Fin 23)) (c : Fin 23 → Bool) :
    2 ∣ (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) := by
  let H : SimpleGraph (Fin 23) := {
    Adj := fun x y => G.Adj x y ∧ c x = c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [H.two_mul_card_edgeFinset, card_filter, ← sum_product']
  rfl

private theorem weight_sum_in_neighborhood_union (G : SimpleGraph (Fin 23))
    {u v : Fin 23} (huv : G.Adj u v) :
    let S := G.neighborFinset u ∪ G.neighborFinset v
    2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2 := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let R := (S.erase u).erase v
  have hu : u ∈ S := mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm)
  have hv : v ∈ S.erase u :=
    mem_erase.mpr ⟨huv.ne.symm, mem_union_left _ ((G.mem_neighborFinset u v).mpr huv)⟩
  have hS : insert u (insert v R) = S := by rw [insert_erase hv, insert_erase hu]
  have hn0 : u ∉ insert v R := by rw [insert_erase hv]; exact notMem_erase _ _
  have hn1 : v ∉ R := notMem_erase _ _
  have hsym (x y : Fin 23) : edgeWeight G x y = edgeWeight G y x := by
    simp [edgeWeight, G.adj_comm x y]
  have hdiag (x : Fin 23) : edgeWeight G x x = 0 := by simp [edgeWeight]
  have hrow (x : Fin 23) (hx : G.neighborFinset x ⊆ S) :
      (∑ y ∈ S, edgeWeight G x y) = G.degree x := by
    unfold edgeWeight
    rw [sum_boole, ← G.card_neighborFinset_eq_degree]
    simp only [Nat.cast_id]
    congr 1
    ext y
    exact ⟨fun h => (G.mem_neighborFinset x y).mpr (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨hx h, (G.mem_neighborFinset x y).mp h⟩⟩
  have hdu := hrow u subset_union_left
  have hdv := hrow v subset_union_right
  have huve : edgeWeight G u v = 1 := by simp [edgeWeight, huv]
  have hvue : edgeWeight G v u = 1 := by rw [hsym]; exact huve
  rw [← hS, sum_insert hn0, sum_insert hn1, hdiag, huve, zero_add] at hdu
  rw [← hS, sum_insert hn0, sum_insert hn1, hdiag, hvue, zero_add] at hdv
  change 2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2
  rw [← hS]
  simp only [sum_insert hn0, sum_insert hn1, hdiag, huve, hvue, zero_add, sum_add_distrib]
  have hru : (∑ i ∈ R, edgeWeight G i u) = ∑ i ∈ R, edgeWeight G u i :=
    sum_congr rfl fun i _ => hsym i u
  have hrv : (∑ i ∈ R, edgeWeight G i v) = ∑ i ∈ R, edgeWeight G v i :=
    sum_congr rfl fun i _ => hsym i v
  omega

private theorem edge_degree_sum_le_of_bad_cut (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v + 39 ≤ G.edgeFinset.card := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let b (x : Fin 23) := decide (G.Adj u x)
  let fixed (x : Fin 23) := if x ∈ S then some (b x) else none
  let w (x y : Fin 23) : ℤ := edgeWeight G x y
  have hdiag (x) : w x x = 0 := by simp [w, edgeWeight]
  have hcut (c : Fin 23 → Bool) : (40 : ℤ) ≤ ∑ x, ∑ y, if c x = c y then w x y else 0 := by
    have hb := hbad c
    obtain ⟨d, he⟩ := mono_count_even G c
    have hmono :
        (∑ x, ∑ y, if c x = c y then w x y else 0) =
          ((∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      simp only [Nat.cast_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y <;> by_cases h : c x = c y <;> simp [w, edgeWeight, hxy, h]
    rw [hmono]
    exact_mod_cast (show 40 ≤ ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 by omega)
  have hproper (x y : Fin 23) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
      b x ≠ b y := by
    intro h
    by_cases hux : G.Adj u x
    · have huy : G.Adj u y := by simpa [b, hux] using h.symm
      exact G.isIndepSet_neighborSet_of_triangleFree ht u hux huy hxy.ne hxy
    · have huy : ¬G.Adj u y := by simpa [b, hux] using h.symm
      have hvx : G.Adj v x := (mem_union.mp hx).resolve_left
        (fun h => hux ((G.mem_neighborFinset u x).mp h)) |> (G.mem_neighborFinset v x).mp
      have hvy : G.Adj v y := (mem_union.mp hy).resolve_left
        (fun h => huy ((G.mem_neighborFinset u y).mp h)) |> (G.mem_neighborFinset v y).mp
      exact G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvy hxy.ne hxy
  have havg := Erdos23FiniteLocal.doubledExpectedWeight_bound fixed w hdiag 40 hcut
  let E := Erdos23FiniteLocal.doubledExpectedWeight fixed w
  have hpoint (x y : Fin 23) :
      E x y + (if x ∈ S then if y ∈ S then w x y else 0 else 0) = w x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · by_cases hxy : G.Adj x y
      · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, hx, hy, hproper x y hx hy hxy]
      · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, hx, hy, w, edgeWeight, hxy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, hx, hy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, hx, hy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, hx, hy]
  have hs := sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun y _ => hpoint x y
  simp only [sum_add_distrib] at hs
  simp_rw [← ite_sum_zero, ← sum_filter] at hs
  have hf : (univ.filter fun x => x ∈ S) = S := by simp
  rw [hf] at hs
  have hglobal : (∑ x, ∑ y, w x y) = (2 * G.edgeFinset.card : ℤ) := by
    simp [w, ← Nat.cast_sum, edgeWeight_degree, G.sum_degrees_eq_twice_card_edges]
  have hlocal := weight_sum_in_neighborhood_union G huv
  change 2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2 at hlocal
  change 80 ≤ ∑ x, ∑ y, E x y at havg
  rw [hglobal] at hs
  simp only [w, ← Nat.cast_sum] at hs
  omega

/-- Fixing the two neighborhoods of an edge on opposite sides leaves only
the degree sum of their complement in the doubled expectation. -/
private theorem two_neighborhood_bound23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (budget cap : ℕ) (hcap : ∀ x, G.degree x ≤ cap)
    (hbad : ∀ c : Fin 23 → Bool, 2 * budget <
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    2 * (budget + 1) ≤ cap * (23 - (G.degree u + G.degree v)) := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let W := univ \ S
  let b (x : Fin 23) := decide (G.Adj u x)
  let fixed (x : Fin 23) := if x ∈ S then some (b x) else none
  let w (x y : Fin 23) : ℤ := edgeWeight G x y
  let E := Erdos23FiniteLocal.doubledExpectedWeight fixed w
  have hcut (c : Fin 23 → Bool) : (2 * (budget + 1) : ℤ) ≤
      ∑ x, ∑ y, if c x = c y then w x y else 0 := by
    have hb := hbad c
    obtain ⟨d, he⟩ := mono_count_even G c
    have hmono : (∑ x, ∑ y, if c x = c y then w x y else 0) =
        ((∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      simp only [Nat.cast_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y <;> by_cases h : c x = c y <;> simp [w, edgeWeight, hxy, h]
    rw [hmono]
    exact_mod_cast (show 2 * (budget + 1) ≤
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 by omega)
  have hproper (x y : Fin 23) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
      b x ≠ b y := by
    intro h
    by_cases hux : G.Adj u x
    · have huy : G.Adj u y := by simpa [b, hux] using h.symm
      exact G.isIndepSet_neighborSet_of_triangleFree ht u hux huy hxy.ne hxy
    · have huy : ¬G.Adj u y := by simpa [b, hux] using h.symm
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp <|
        (mem_union.mp hx).resolve_left fun hu => hux ((G.mem_neighborFinset u x).mp hu)
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp <|
        (mem_union.mp hy).resolve_left fun hu => huy ((G.mem_neighborFinset u y).mp hu)
      exact G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvy hxy.ne hxy
  have hpoint (x y : Fin 23) :
      E x y ≤ (if x ∈ W then w x y else 0) + (if y ∈ W then w x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · by_cases hxy : G.Adj x y
      · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, W, hx, hy, hproper x y hx hy hxy]
      · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, W, hx, hy, w, edgeWeight, hxy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, W, hx, hy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, W, hx, hy]
    · simp [E, fixed, Erdos23FiniteLocal.doubledExpectedWeight, W, hx, hy, w]
  have hsum := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin 23))) fun y _ => hpoint x y
  have hsymm (x y : Fin 23) : w x y = w y x := by simp [w, edgeWeight, G.adj_comm]
  have hsum₁ :
      (∑ x, ∑ y, if x ∈ W then w x y else 0) = ∑ x ∈ W, ∑ y, w x y := by
    simp only [← ite_sum_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsum₂ :
      (∑ x, ∑ y, if y ∈ W then w x y else 0) = ∑ x ∈ W, ∑ y, w x y := by
    rw [sum_comm]
    simpa only [hsymm] using hsum₁
  have hc (x : Fin 23) : (∑ y, w x y) = G.degree x := by
    simp only [w, ← Nat.cast_sum, edgeWeight_degree]
  simp only [sum_add_distrib, hsum₁, hsum₂, hc] at hsum
  have havg := Erdos23FiniteLocal.doubledExpectedWeight_bound fixed w
    (by intro x; simp [w, edgeWeight]) (2 * (budget + 1)) hcut
  have hdisjoint : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro x hx hy
    have hux := (G.mem_neighborFinset u x).mp hx
    have hvx := (G.mem_neighborFinset v x).mp hy
    exact G.isIndepSet_neighborSet_of_triangleFree ht x hux.symm hvx.symm huv.ne huv
  have hcard : W.card = 23 - (G.degree u + G.degree v) := by
    rw [show W = univ \ S by rfl, card_sdiff_of_subset (subset_univ _)]
    simp [S, card_union_of_disjoint hdisjoint]
  have hdegrees : (∑ x ∈ W, (G.degree x : ℤ)) ≤ (cap * W.card : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ W, (cap : ℤ) := sum_le_sum fun x _ => Int.ofNat_le.mpr (hcap x)
      _ = _ := by simp [mul_comm]
  change 2 * (2 * (budget + 1) : ℤ) ≤ ∑ x, ∑ y, E x y at havg
  rw [hcard] at hdegrees
  exact_mod_cast (show (2 * (budget + 1) : ℤ) ≤
    (cap : ℤ) * ((23 - (G.degree u + G.degree v) : ℕ) : ℤ) by omega)

private theorem edge_degree_sum_le_19_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hcap : ∀ x, G.degree x ≤ 10)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 19 := by
  have h := two_neighborhood_bound23 G ht 19 10 hcap hbad huv
  omega

private theorem edge_degree_sum_le_18_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hcap : ∀ x, G.degree x ≤ 10)
    (hbad : ∀ c : Fin 23 → Bool,
      40 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 18 := by
  have h := two_neighborhood_bound23 G ht 20 10 hcap hbad huv
  omega
end SparseCapSection


section TransferSection

open Finset SimpleGraph
open scoped BigOperators Classical

private lemma not_adj_of_cliqueFree_three23 {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w :=
  fun hvw => G.isIndepSet_neighborSet_of_triangleFree htf u huv huw hvw.ne hvw

private lemma add_edge_cliqueFree_three25 {V : Type*} {K : SimpleGraph V}
    (htf : K.CliqueFree 3) {u₀ v₀ : V}
    (hno : ∀ w : V, ¬ (K.Adj u₀ w ∧ K.Adj v₀ w))
    {H : SimpleGraph V}
    (hH : ∀ a b, H.Adj a b ↔ K.Adj a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)) :
    H.CliqueFree 3 := by
  intro s hs
  rw [isNClique_iff, Finset.card_eq_three] at hs
  obtain ⟨hcl, a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := hs
  have hab := (hH a b).mp (hcl (by simp) (by simp) hab_ne)
  have hac := (hH a c).mp (hcl (by simp) (by simp) hac_ne)
  have hbc := (hH b c).mp (hcl (by simp) (by simp) hbc_ne)
  rcases hab with habK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hac with hacK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbc with hbcK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_adj_of_cliqueFree_three23 htf habK hacK hbcK
      · exact hno a ⟨habK.symm, hacK.symm⟩
      · exact hno a ⟨hacK.symm, habK.symm⟩
    · rcases hbc with hbcK | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hno b ⟨habK, hbcK.symm⟩
      · exact hab_ne h1.symm
      · exact hbc_ne h2
    · rcases hbc with hbcK | ⟨h2, _⟩ | ⟨h1, _⟩
      · exact hno b ⟨hbcK.symm, habK⟩
      · exact hbc_ne h2
      · exact hab_ne h1.symm
  · have hacK : K.Adj a c := by
      rcases hac with h | ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · exact h
      · exact (hbc_ne rfl).elim
      · exact (hab_ne h1).elim
    have hbcK : K.Adj b c := by
      rcases hbc with h | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact h
      · exact (hab_ne h1.symm).elim
      · exact (hac_ne rfl).elim
    exact hno c ⟨hacK, hbcK⟩
  · have hacK : K.Adj a c := by
      rcases hac with h | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact h
      · exact (hab_ne h1).elim
      · exact (hbc_ne rfl).elim
    have hbcK : K.Adj b c := by
      rcases hbc with h | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact h
      · exact (hac_ne rfl).elim
      · exact (hab_ne h1.symm).elim
    exact hno c ⟨hbcK, hacK⟩

private lemma maximal_of_saturated23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hsat : ∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z) :
    Maximal (fun H : SimpleGraph (Fin 23) => H.CliqueFree 3) G := by
  refine ⟨ht, ?_⟩
  intro H hH hGH x y hxy
  by_contra hnot
  obtain ⟨z, hxz, hyz⟩ := hsat x y hxy.ne hnot
  exact H.isIndepSet_neighborSet_of_triangleFree hH z (hGH hxz.symm) (hGH hyz.symm) hxy.ne hxy

private lemma second_low_vertex_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool, 38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (v : Fin 23) (hv : G.degree v ≤ 7) :
    ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0 := by
  by_contra! hall
  obtain ⟨c, hc⟩ := sparse23_of_delete_to_minDegree_eight G ht v hv fun y => by
    let w : Fin 23 := y.1
    have hw_ne : w ≠ v := (Finset.mem_erase.mp y.2).1
    have hlo := hall w hw_ne
    let U := (univ : Finset (Fin 23)).erase v
    let K := G.induce (U : Set (Fin 23))
    have hdegK : K.degree y + (if G.Adj v w then 1 else 0) = G.degree w := by
      have hK : K.degree y = ∑ z ∈ U, if G.Adj w z then 1 else 0 := by
        rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, Finset.card_filter]
        rw [← Finset.sum_coe_sort U]
        refine sum_congr rfl fun z _ => ?_
        rfl
      have hG : G.degree w = ∑ z : Fin 23, if G.Adj w z then 1 else 0 := by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
      rw [hK, hG, ← Finset.insert_erase (mem_univ v), Finset.sum_insert (notMem_erase v univ)]
      change (∑ z ∈ U, if G.Adj w z then 1 else 0) + (if G.Adj v w then 1 else 0) =
        (if G.Adj w v then 1 else 0) + ∑ z ∈ U, if G.Adj w z then 1 else 0
      rw [G.adj_comm w v]
      omega
    change 8 ≤ K.degree y
    omega
  exact (hbad c).not_ge hc

private lemma edges_ge_of_max_deg23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hmin : ∀ x : Fin 23, 6 ≤ G.degree x)
    (hbad : ∀ c : Fin 23 → Bool, 38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (u : Fin 23) :
    20 + 6 * G.degree u ≤ G.edgeFinset.card := by
  have h1 := sum_neighbor_degrees_le_of_bad_cut G ht hbad u
  have h2 : 6 * G.degree u ≤ ∑ y ∈ G.neighborFinset u, G.degree y := by
    calc 6 * G.degree u = ∑ _y ∈ G.neighborFinset u, (6 : ℕ) := by
           simp [G.card_neighborFinset_eq_degree, mul_comm]
         _ ≤ ∑ y ∈ G.neighborFinset u, G.degree y := sum_le_sum fun y _ => hmin y
  omega

private lemma edges_bounds_deg9_min7 (G : SimpleGraph (Fin 23))
    (hmin : ∀ x : Fin 23, 7 ≤ G.degree x) (hmax : ∀ x : Fin 23, G.degree x ≤ 9)
    (v : Fin 23) (hv : G.degree v = 7) :
    81 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 102 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hlo : 23 * 7 ≤ ∑ x : Fin 23, G.degree x := by
    simpa using sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ => hmin x
  have hhi : (∑ x : Fin 23, G.degree x) ≤ 7 + 22 * 9 := by
    rw [← Finset.insert_erase (mem_univ v), Finset.sum_insert (notMem_erase v univ), hv]
    have hrest : (∑ x ∈ univ.erase v, G.degree x) ≤ ∑ _x ∈ univ.erase v, 9 :=
      sum_le_sum fun x _ => hmax x
    simp only [sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hrest
    omega
  omega

private lemma edges_bounds_deg9_min6 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hmin : ∀ x : Fin 23, 6 ≤ G.degree x) (hmax : ∀ x : Fin 23, G.degree x ≤ 9)
    (hbad : ∀ c : Fin 23 → Bool, 38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (v : Fin 23) (hv : G.degree v = 6) :
    69 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 101 := by
  obtain ⟨w, hw_ne, hw_deg⟩ := second_low_vertex_of_bad23 G ht hbad v (by omega)
  have hw8 : G.degree w ≤ 8 := by split_ifs at hw_deg <;> omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hlo : 23 * 6 ≤ ∑ x : Fin 23, G.degree x := by
    simpa using sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ => hmin x
  have hhi : (∑ x : Fin 23, G.degree x) ≤ 6 + 8 + 21 * 9 := by
    let U1 := (univ : Finset (Fin 23)).erase v
    let U2 := U1.erase w
    have hwU1 : w ∈ U1 := mem_erase.mpr ⟨hw_ne, mem_univ w⟩
    have hsplit1 : (∑ x : Fin 23, G.degree x) = G.degree v + ∑ x ∈ U1, G.degree x := by
      rw [← insert_erase (mem_univ v), sum_insert (notMem_erase v univ)]
    have hsplit2 : (∑ x ∈ U1, G.degree x) = G.degree w + ∑ x ∈ U2, G.degree x := by
      rw [← insert_erase hwU1, sum_insert (notMem_erase w U1)]
    have hrest : (∑ x ∈ U2, G.degree x) ≤ ∑ _x ∈ U2, 9 := sum_le_sum fun x _ => hmax x
    have hcU2 : U2.card = 21 := by
      simp [U2, U1, card_erase_of_mem hwU1]
    simp only [sum_const, hcU2, nsmul_eq_mul, Nat.cast_id] at hrest
    omega
  omega

end TransferSection

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Degree-11 case on Fin 23 with induced hexagon and opposite-pair witnesses. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 23)),
  G.CliqueFree 3 →
  (∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z) →
  (∀ x : Fin 23, 6 ≤ G.degree x) →
  (∃ v : Fin 23, G.degree v ≤ 7) →
  (∀ v : Fin 23, G.degree v ≤ 7 → ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0) →
  (∀ x : Fin 23, G.degree x ≤ 11) →
  (∃ u : Fin 23, G.degree u = 11) →
  86 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 106 →
  (∀ S : Finset (Fin 23), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 12) →
  (∀ x : Fin 23, 20 + (∑ y ∈ G.neighborFinset x, G.degree y) ≤ G.edgeFinset.card) →
  (∀ u v : Fin 23, G.Adj u v → G.degree u + G.degree v ≤ 19 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card) →
  (∃ hex : Fin 6 ↪ Fin 23, (∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i) ∧
    ∃ opp : Fin 3 ↪ Fin 23, (∀ i : Fin 3, ∀ j : Fin 6, opp i ≠ hex j) ∧
      ∀ i : Fin 3, ∀ j : Fin 6, G.Adj (opp i) (hex j) ↔ j.val = i.val ∨ j.val = i.val + 3) →
  ∃ c : Fin 23 → Bool, (∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ (38 : ℕ)

/-- Degree-10 case on Fin 23 with induced hexagon and opposite-pair witnesses. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 23)),
  G.CliqueFree 3 →
  (∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z) →
  (∀ x : Fin 23, 6 ≤ G.degree x) →
  (∃ v : Fin 23, G.degree v ≤ 7) →
  (∀ v : Fin 23, G.degree v ≤ 7 → ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0) →
  (∀ x : Fin 23, G.degree x ≤ 10) →
  (∃ u : Fin 23, G.degree u = 10) →
  80 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 106 →
  (∀ S : Finset (Fin 23), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 12) →
  (∀ x : Fin 23, 20 + (∑ y ∈ G.neighborFinset x, G.degree y) ≤ G.edgeFinset.card) →
  (∀ u v : Fin 23, G.Adj u v → G.degree u + G.degree v ≤ 19 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card) →
  (∃ hex : Fin 6 ↪ Fin 23, (∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i) ∧
    ∃ opp : Fin 3 ↪ Fin 23, (∀ i : Fin 3, ∀ j : Fin 6, opp i ≠ hex j) ∧
      ∀ i : Fin 3, ∀ j : Fin 6, G.Adj (opp i) (hex j) ↔ j.val = i.val ∨ j.val = i.val + 3) →
  ∃ c : Fin 23 → Bool, (∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ (38 : ℕ)

/-- Maximum-degree-at-most-9, minimum-degree-7 case on Fin 23. -/
def H3 : Prop := ∀ (G : SimpleGraph (Fin 23)),
  G.CliqueFree 3 →
  (∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z) →
  (∀ x : Fin 23, 7 ≤ G.degree x) →
  (∃ v : Fin 23, G.degree v = 7) →
  (∀ v : Fin 23, G.degree v ≤ 7 → ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0) →
  (∀ x : Fin 23, G.degree x ≤ 9) →
  81 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 102 →
  (∀ S : Finset (Fin 23), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 12) →
  (∀ x : Fin 23, 20 + (∑ y ∈ G.neighborFinset x, G.degree y) ≤ G.edgeFinset.card) →
  (∀ u v : Fin 23, G.Adj u v → G.degree u + G.degree v ≤ 18 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card) →
  (∃ hex : Fin 6 ↪ Fin 23, (∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i) ∧
    ∃ opp : Fin 3 ↪ Fin 23, (∀ i : Fin 3, ∀ j : Fin 6, opp i ≠ hex j) ∧
      ∀ i : Fin 3, ∀ j : Fin 6, G.Adj (opp i) (hex j) ↔ j.val = i.val ∨ j.val = i.val + 3) →
  ∃ c : Fin 23 → Bool, (∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ (38 : ℕ)

/-- Maximum-degree-at-most-9, minimum-degree-6 case on Fin 23. -/
def H4 : Prop := ∀ (G : SimpleGraph (Fin 23)),
  G.CliqueFree 3 →
  (∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z) →
  (∀ x : Fin 23, 6 ≤ G.degree x) →
  (∃ v : Fin 23, G.degree v = 6) →
  (∀ v : Fin 23, G.degree v ≤ 7 → ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0) →
  (∀ x : Fin 23, G.degree x ≤ 9) →
  69 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 101 →
  (∀ S : Finset (Fin 23), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 12) →
  (∀ x : Fin 23, 20 + (∑ y ∈ G.neighborFinset x, G.degree y) ≤ G.edgeFinset.card) →
  (∀ u v : Fin 23, G.Adj u v → G.degree u + G.degree v ≤ 18 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card) →
  (∃ hex : Fin 6 ↪ Fin 23, (∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i) ∧
    ∃ opp : Fin 3 ↪ Fin 23, (∀ i : Fin 3, ∀ j : Fin 6, opp i ≠ hex j) ∧
      ∀ i : Fin 3, ∀ j : Fin 6, G.Adj (opp i) (hex j) ↔ j.val = i.val ∨ j.val = i.val + 3) →
  ∃ c : Fin 23 → Bool, (∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ (38 : ℕ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 W hW K hfree hsupport hmax hmin slow hbad
  have hcardW : Fintype.card ↥W = 23 := by simp [hW]
  let e : Fin 23 ≃ ↥W := (Fintype.equivFinOfCardEq hcardW).symm
  let G : SimpleGraph (Fin 23) :=
    { Adj := fun x y => K.Adj (e x).1 (e y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => K.loopless.irrefl _ h⟩ }
  have ht : G.CliqueFree 3 := by
    intro s hs
    rw [isNClique_iff, Finset.card_eq_three] at hs
    obtain ⟨hcl, a, b, c, hab, hac, hbc, rfl⟩ := hs
    exact not_adj_of_cliqueFree_three23 hfree (hcl (by simp) (by simp) hab)
      (hcl (by simp) (by simp) hac) (hcl (by simp) (by simp) hbc)
  have hdeg_eq (x : Fin 23) : G.degree x = (W.filter (K.Adj (e x).1)).card := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
    change (∑ y : Fin 23, if K.Adj (e x).1 (e y).1 then 1 else 0) = _
    rw [Equiv.sum_comp e (fun w : ↥W => if K.Adj (e x).1 w.1 then 1 else 0)]
    rw [Finset.sum_coe_sort W (fun u => if K.Adj (e x).1 u then 1 else 0), Finset.card_filter]
  have hminG (x : Fin 23) : 6 ≤ G.degree x := by
    rw [hdeg_eq]; exact hmin (e x).1 (e x).2
  obtain ⟨vW, hvW_mem, hvW_deg⟩ := slow
  let v₀ : Fin 23 := e.symm ⟨vW, hvW_mem⟩
  have hv₀ : G.degree v₀ ≤ 7 := by
    rw [hdeg_eq]
    have hev : (e v₀).1 = vW := by simp [v₀]
    rw [hev]
    exact hvW_deg
  have hsat : ∀ x y : Fin 23, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 23, G.Adj x z ∧ G.Adj y z := by
    intro x y hxy hnadj
    by_contra hno
    push Not at hno
    let u₁ : Fin 25 := (e x).1
    let u₂ : Fin 25 := (e y).1
    have huv_ne : u₁ ≠ u₂ := fun h => hxy (e.injective (Subtype.ext h))
    have hnoK : ∀ w : Fin 25, ¬ (K.Adj u₁ w ∧ K.Adj u₂ w) := by
      rintro w ⟨huw, hvw⟩
      have hw : w ∈ W := (hsupport u₁ w huw).2
      let z : Fin 23 := e.symm ⟨w, hw⟩
      have hez : (e z).1 = w := by simp [z]
      have h1 : G.Adj x z := by change K.Adj u₁ (e z).1; rwa [hez]
      have h2 : G.Adj y z := by change K.Adj u₂ (e z).1; rwa [hez]
      exact hno z h1 h2
    let H : SimpleGraph (Fin 25) :=
      { Adj := fun a b => K.Adj a b ∨ (a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact K.loopless.irrefl _ h
          · exact huv_ne h2
          · exact huv_ne h2.symm⟩ }
    have hKH : K ≤ H := fun _ _ h => Or.inl h
    have hH_tf : H.CliqueFree 3 := add_edge_cliqueFree_three25 hfree hnoK (fun _ _ => Iff.rfl)
    have hH_supp : ∀ a b, H.Adj a b → a ∈ W ∧ b ∈ W := by
      intro a b h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsupport a b h
      · exact ⟨(e x).2, (e y).2⟩
      · exact ⟨(e y).2, (e x).2⟩
    have hHK : H = K := hmax H hKH hH_tf hH_supp
    have hadjH : H.Adj u₁ u₂ := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [hHK] at hadjH
    exact hnadj hadjH
  have hbadG : ∀ c : Fin 23 → Bool,
      38 < ∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
    intro c
    let c25 : Fin 25 → Bool := fun u => if hu : u ∈ W then c (e.symm ⟨u, hu⟩) else false
    have h25 := hbad c25
    have heq : (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c25 i = c25 j then (1 : ℕ) else 0) =
        ∑ x : Fin 23, ∑ y : Fin 23, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
      rw [← Finset.sum_coe_sort W]
      rw [← Equiv.sum_comp e]
      refine sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort W, ← Equiv.sum_comp e]
      refine sum_congr rfl fun y _ => ?_
      have hx : c25 (e x).1 = c x := by simp [c25, (e x).2]
      have hy : c25 (e y).1 = c y := by simp [c25, (e y).2]
      change (if G.Adj x y ∧ c25 (e x).1 = c25 (e y).1 then 1 else 0) = _
      rw [hx, hy]
    rwa [heq] at h25
  have liftC5 : (∃ g : Fin 23 → Fin 5, ∀ x y, G.Adj x y → g x + 1 = g y ∨ g y + 1 = g x) →
      ∃ f : Fin 25 → Fin 5, ∀ i j, K.Adj i j → f i + 1 = f j ∨ f j + 1 = f i := by
    rintro ⟨g, hg⟩
    refine ⟨fun u => if hu : u ∈ W then g (e.symm ⟨u, hu⟩) else 0, ?_⟩
    intro i j hij
    obtain ⟨hi, hj⟩ := hsupport i j hij
    simp only [hi, hj, dite_true]
    let x := e.symm ⟨i, hi⟩
    let y := e.symm ⟨j, hj⟩
    have hxy : G.Adj x y := by
      change K.Adj (e x).1 (e y).1
      have hx : (e x).1 = i := by simp [x]
      have hy : (e y).1 = j := by simp [y]
      rwa [hx, hy]
    exact hg x y hxy
  by_cases hnoHex : AndrasfaiStructure.NoHexagon G
  · obtain ⟨k, f, hf, he_iff⟩ :=
      AndrasfaiStructure.andrasfai_blowup_of_no_hexagon G ht hnoHex hsat ⟨0, 1, by decide⟩
    by_cases hk0 : k = 0
    · subst k
      obtain ⟨c, hc⟩ := cut_of_bipartite_template G f fun x y hxy => (he_iff x y).mp hxy
      exact ((hbadG c).not_ge (by omega)).elim
    by_cases hk1 : k = 1
    · subst k
      exact liftC5 ⟨cycleLabel ∘ f, fun x y hxy => cycleLabel_adj _ _ ((he_iff x y).mp hxy)⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
    let g := translate t ∘ f
    have hg : Function.Surjective g := (translate t).surjective.comp hf
    have hsize : andOrder t ≤ 23 := by simpa using Fintype.card_le_of_surjective g hg
    let j : Fin 6 := ⟨t, by unfold andOrder at hsize; omega⟩
    obtain ⟨c, hc⟩ := exists_cut_of_andrasfai_map_of_weighted_cut j G 19 g hg
      (fun x y hxy => (translate_adj t _ _).2 ((he_iff x y).mp hxy))
      (fun w hw hp => weightedCut23 j w (by simpa using hw) hp)
    exact ((hbadG c).not_ge hc).elim
  · exfalso
    have hmaxG := maximal_of_saturated23 G ht hsat
    obtain ⟨hex, hhex⟩ := AndrasfaiStructure.exists_induced_hexagon G ht hnoHex
    obtain ⟨opp, hopp_ne, hopp_adj⟩ := exists_hexagon_opposite_witnesses G hmaxG hex hhex
    have hpin : ∃ hex : Fin 6 ↪ Fin 23, (∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i) ∧
        ∃ opp : Fin 3 ↪ Fin 23, (∀ i : Fin 3, ∀ j : Fin 6, opp i ≠ hex j) ∧
          ∀ i : Fin 3, ∀ j : Fin 6, G.Adj (opp i) (hex j) ↔ j.val = i.val ∨ j.val = i.val + 3 :=
      ⟨hex, hhex, opp, hopp_ne, hopp_adj⟩
    have hcap11 : ∀ x : Fin 23, G.degree x ≤ 11 := HighDegreeSplit23.degree_le_11_of_bad23 G ht hbadG
    have hind12 : ∀ S : Finset (Fin 23), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 12 :=
      LargeIndependent23.indep_card_le_12_of_bad23 G ht hbadG
    have hsumN : ∀ x : Fin 23, 20 + (∑ y ∈ G.neighborFinset x, G.degree y) ≤ G.edgeFinset.card :=
      sum_neighbor_degrees_le_of_bad_cut G ht hbadG
    have he106 : G.edgeFinset.card ≤ 106 :=
      edges_le_106_of_sparse23_low_obstruction G ht v₀ hv₀ hbadG
    have hsec : ∀ v : Fin 23, G.degree v ≤ 7 →
        ∃ w : Fin 23, w ≠ v ∧ G.degree w ≤ 7 + if G.Adj v w then 1 else 0 :=
      second_low_vertex_of_bad23 G ht hbadG
    have hedge19 : ∀ u v : Fin 23, G.Adj u v →
        G.degree u + G.degree v ≤ 19 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card := by
      intro u v huv
      have h2 := two_neighborhood_bound23 G ht 19 11 hcap11 hbadG huv
      exact ⟨by omega, edge_degree_sum_le_of_bad_cut G ht hbadG huv⟩
    by_cases h11 : ∃ u : Fin 23, G.degree u = 11
    · obtain ⟨u, hu⟩ := h11
      have h86 : 86 ≤ G.edgeFinset.card := by
        have h := edges_ge_of_max_deg23 G ht hminG hbadG u; omega
      obtain ⟨c, hc⟩ := hH1 G ht hsat hminG ⟨v₀, hv₀⟩ hsec hcap11 ⟨u, hu⟩ h86 he106 hind12 hsumN hedge19 hpin
      exact (hbadG c).not_ge hc
    have hcap10 : ∀ x : Fin 23, G.degree x ≤ 10 := by
      intro x; have := hcap11 x; by_contra! h; exact h11 ⟨x, by omega⟩
    by_cases h10 : ∃ u : Fin 23, G.degree u = 10
    · obtain ⟨u, hu⟩ := h10
      have h80 : 80 ≤ G.edgeFinset.card := by
        have h := edges_ge_of_max_deg23 G ht hminG hbadG u; omega
      obtain ⟨c, hc⟩ := hH2 G ht hsat hminG ⟨v₀, hv₀⟩ hsec hcap10 ⟨u, hu⟩ h80 he106 hind12 hsumN hedge19 hpin
      exact (hbadG c).not_ge hc
    have hcap9 : ∀ x : Fin 23, G.degree x ≤ 9 := by
      intro x; have := hcap10 x; by_contra! h; exact h10 ⟨x, by omega⟩
    have hedge18 : ∀ u v : Fin 23, G.Adj u v →
        G.degree u + G.degree v ≤ 18 ∧ G.degree u + G.degree v + 39 ≤ G.edgeFinset.card := by
      intro u v huv
      have h2 := two_neighborhood_bound23 G ht 19 9 hcap9 hbadG huv
      exact ⟨by omega, edge_degree_sum_le_of_bad_cut G ht hbadG huv⟩
    by_cases h6 : ∃ v : Fin 23, G.degree v = 6
    · obtain ⟨v₆, hv₆⟩ := h6
      obtain ⟨h69, h101⟩ := edges_bounds_deg9_min6 G ht hminG hcap9 hbadG v₆ hv₆
      obtain ⟨c, hc⟩ := hH4 G ht hsat hminG ⟨v₆, hv₆⟩ hsec hcap9 h69 h101 hind12 hsumN hedge18 hpin
      exact (hbadG c).not_ge hc
    have hmin7 : ∀ x : Fin 23, 7 ≤ G.degree x := by
      intro x; have := hminG x; by_contra! h; exact h6 ⟨x, by omega⟩
    have hv₀7 : G.degree v₀ = 7 := by have := hmin7 v₀; omega
    obtain ⟨h81, h102⟩ := edges_bounds_deg9_min7 G hmin7 hcap9 v₀ hv₀7
    obtain ⟨c, hc⟩ := hH3 G ht hsat hmin7 ⟨v₀, hv₀7⟩ hsec hcap9 h81 h102 hind12 hsumN hedge18 hpin
    exact (hbadG c).not_ge hc

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1
