import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1
import Mathlib

-- Step the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2.R1.H1: hypothesis H1 of reduction the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2.R1
-- Credit: @Pampasgras

/-!
A vertex of degree 11 in a graph on 36 vertices without a 4-clique and without an independent 6-set.
Its 11 neighbours span at most 27 edges, so the step says that its 24 non-neighbours span at least
105. They contain no 4-clique and no independent 5-set. B. D. McKay and S. P. Radziszowski, Subgraph
Counting Identities and Ramsey Numbers, J. Combin. Theory Ser. B 69 (1997) 193-209, Section 5, get
109 for such graphs from two counting identities and computer data on smaller graphs. This proof uses
the same two identities, but no list of graphs.

* `vertex_identity` and `sum_tri_far` count the edges and the triangles among the non-neighbours of a
  vertex, summed over all vertices of a set.
* `mem_seqs` lists the possible degree sums, and sums of squared degrees, of triangle-free sets
  without an independent 4-set or 5-set. It needs only the range of the degrees and the bounds on
  the number of edges in `table`, which `arcs_ge` proves by edge counting.
* `four_four` applies both identities to sets of 10 to 17 vertices without a 4-clique and without an
  independent 4-set, with the multipliers in `mult`.
* `arcs_twentyfour` applies them to the 24 vertices, with the multipliers 138, 15 and -1.

`arcs` counts every edge twice and `tri` counts every triangle six times.
-/

namespace OMA.RamseyCount

open Finset

/-- The pairs `(s, t)` that the recursion visits. -/
def pairs : List (ℕ × ℕ) :=
  [(2, 1), (2, 2), (3, 1), (2, 3), (3, 2), (4, 1), (2, 4), (3, 3), (4, 2), (5, 1), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (3, 5), (4, 4), (5, 3), (6, 2), (4, 5), (6, 3)]

/-- Entry `n` of `table s t` is `(T, c, l, m)`: `T` bounds the arcs from below, `(c, l, m)` proves it. -/
def table : ℕ → ℕ → List (ℤ × ℤ × ℤ × ℤ)
  | 2, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (1000000, 1, 0, 1)]
  | 4, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 1000000, 1000000),
    (10, 1, 500000, 1000000), (1000000, 1, 0, 1)]
  | 4, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (1000000, 1, 0, 1)]
  | 5, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
    (6, 1, 10, 10), (12, 1, 7, 12), (20, 1, 4, 10), (1000000, 1, 0, 1)]
  | 4, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 500000, 1000000), (21, 3, 1000001, 3000000), (32, 2, 500001, 2000000),
    (1000000, 1, 0, 1)]
  | 5, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (1000000, 1, 0, 1)]
  | 6, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 3, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
    (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 12, 12), (14, 1, 9, 14), (20, 1, 12, 24), (30, 1, 9, 24),
    (40, 1, 6, 20), (52, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 4, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
    (6, 1, 8, 8), (10, 1, 7, 10), (14, 1, 8, 14), (18, 1, 14, 28), (27, 1, 11, 29),
    (36, 1, 10, 32), (46, 1, 13, 49), (58, 1, 10, 44), (70, 1, 200000, 1000000),
    (90, 3, 500002, 3000000), (112, 7, 1000003, 7000000), (136, 1, 125000, 1000000),
    (1000000, 1, 0, 1)]
  | 5, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 8, 16), (18, 1, 7, 18), (24, 3, 1000000, 3000000), (36, 2, 500001, 2000000),
    (50, 5, 1000004, 5000000), (66, 3, 500003, 3000000), (84, 7, 1000004, 7000000),
    (104, 1, 125000, 1000000), (1000000, 1, 0, 1)]
  | 6, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 4, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
    (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 10, 10), (12, 1, 9, 12), (16, 1, 10, 16),
    (20, 1, 11, 20), (24, 1, 17, 34), (33, 1, 14, 35), (42, 1, 15, 44), (51, 1, 14, 47),
    (60, 1, 16, 60), (71, 1, 13, 54), (84, 1, 16, 74), (97, 1, 15, 76), (110, 1, 16, 88),
    (125, 1, 25, 148), (144, 1, 22, 144), (165, 1, 21, 150), (186, 1, 24, 186),
    (212, 1, 17, 144), (242, 1, 14, 130), (275, 1, 11, 112), (315, 1, 8, 90), (372, 1, 5, 64),
    (1000000, 1, 0, 1)]
  | 6, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 8, 16), (18, 1, 7, 18), (24, 1, 10, 30), (32, 1, 9, 32), (40, 1, 250000, 1000000),
    (55, 5, 1000003, 5000000), (72, 3, 500003, 3000000), (91, 7, 1000009, 7000000),
    (112, 2, 250003, 2000000), (135, 3, 333337, 3000000), (160, 1, 100001, 1000000),
    (187, 11, 1000005, 11000000), (216, 3, 250000, 3000000), (1000000, 1, 0, 1)]
  | _, _ => []

variable {V : Type} [DecidableEq V]

open Classical in
/-- 1 if `x` and `y` are adjacent, else 0. -/
noncomputable def adj (G : SimpleGraph V) (x y : V) : ℤ := if G.Adj x y then 1 else 0

/-- The number of ordered adjacent pairs from `A` to `B`; for `A = B` twice the number of edges. -/
noncomputable def arcs (G : SimpleGraph V) (A B : Finset V) : ℤ := ∑ x ∈ A, ∑ y ∈ B, adj G x y

open Classical in
/-- The neighbours of `v` in `S`. -/
noncomputable def near (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

open Classical in
/-- The vertices of `S` other than `v` that are not adjacent to `v`. -/
noncomputable def far (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  (S.filter fun x => ¬ G.Adj v x).erase v

/-- `S` contains no clique of size `s` and no independent set of size `t`. -/
def Good (G : SimpleGraph V) (s t : ℕ) (S : Finset V) : Prop :=
  (∀ I ⊆ S, ¬ G.IsNClique s I) ∧ ∀ I ⊆ S, ¬ Gᶜ.IsNClique t I

open Classical in
theorem adj_comm (G : SimpleGraph V) (x y : V) : adj G x y = adj G y x :=
  if_congr (G.adj_comm x y) rfl rfl

theorem adj_self (G : SimpleGraph V) (x : V) : adj G x x = 0 := by simp [adj]

theorem mem_near {G : SimpleGraph V} {S : Finset V} {v x : V} :
    x ∈ near G S v ↔ x ∈ S ∧ G.Adj v x := by simp [near]

theorem mem_far {G : SimpleGraph V} {S : Finset V} {v x : V} :
    x ∈ far G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬ G.Adj v x := by simp [far]

theorem arcs_comm (G : SimpleGraph V) (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => adj_comm G _ _

theorem arcs_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ arcs G A B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by unfold adj; split <;> norm_num

/-- `S` consists of the neighbours of `v`, of `v` itself, and of the other vertices. -/
theorem split_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) (h : V → ℤ) :
    ∑ y ∈ S, h y = ∑ y ∈ near G S v, h y + (h v + ∑ y ∈ far G S v, h y) := by
  classical
  have h1 : h v + ∑ y ∈ far G S v, h y = ∑ y ∈ S.filter (fun x => ¬ G.Adj v x), h y := by
    unfold far
    convert add_sum_erase (S.filter fun x => ¬ G.Adj v x) h (mem_filter.mpr ⟨hv, G.irrefl⟩)
  rw [h1]
  unfold near
  convert (sum_filter_add_sum_filter_not S (G.Adj v) h).symm

theorem adj_near {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ near G S v) :
    adj G v x = 1 := by simp [adj, (mem_near.mp hx).2]

theorem adj_far {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ far G S v) :
    adj G v x = 0 := by simp [adj, (mem_far.mp hx).2.2]

theorem row_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    ∑ y ∈ S, adj G v y = #(near G S v) := by
  rw [split_sum G hv, sum_congr rfl fun x hx => adj_near hx, adj_self,
    sum_congr rfl fun x hx => adj_far hx]
  simp

theorem card_split (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    #(far G S v) = #S - 1 - #(near G S v) ∧ #(near G S v) < #S := by
  have h := split_sum G hv fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  omega

/-- Edges inside the non-neighbours of `v`, counted through the degrees of the neighbours. -/
theorem vertex_identity (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S =
      arcs G S S + arcs G (near G S v) (near G S v) := by
  have h1 : arcs G S S = arcs G (near G S v) S + (∑ y ∈ S, adj G v y + arcs G (far G S v) S) :=
    split_sum G hv fun x => ∑ y ∈ S, adj G x y
  have h2 (A : Finset V) : arcs G A S =
      arcs G A (near G S v) + (∑ x ∈ A, adj G x v + arcs G A (far G S v)) := by
    unfold arcs
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => split_sum G hv _
  have h3 : ∑ x ∈ near G S v, adj G x v = #(near G S v) := by
    rw [sum_congr rfl fun x hx => (adj_comm G x v).trans (adj_near hx)]
    simp
  have h4 : ∑ x ∈ far G S v, adj G x v = 0 :=
    sum_eq_zero fun x hx => (adj_comm G x v).trans (adj_far hx)
  have h5 := arcs_comm G (far G S v) (near G S v)
  have h6 := h2 (near G S v)
  have h7 := h2 (far G S v)
  have h8 := row_sum G hv
  linarith

theorem sum_near (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, arcs G (near G S v) S = ∑ x ∈ S, (#(near G S x) : ℤ) ^ 2 := by
  classical
  have h (v : V) : arcs G (near G S v) S = ∑ x ∈ S, adj G v x * ∑ y ∈ S, adj G x y := by
    unfold arcs near
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj v x <;> simp [adj, h]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, sum_congr rfl fun v _ => adj_comm G v x, row_sum G hx, sq]

theorem arcs_compl (G : SimpleGraph V) (S : Finset V) :
    arcs Gᶜ S S + arcs G S S = #S * (#S - 1 : ℤ) := by
  unfold arcs
  rw [← sum_add_distrib]
  have h : ∀ x ∈ S, ∑ y ∈ S, adj Gᶜ x y + ∑ y ∈ S, adj G x y = (#S - 1 : ℤ) := by
    intro x hx
    rw [← sum_add_distrib]
    have e (y : V) : adj Gᶜ x y + adj G x y = 1 - if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy; simp [adj]
      · by_cases ha : G.Adj x y <;> simp [adj, ha, hxy]
    simp_rw [e]
    rw [sum_sub_distrib]
    simp [hx]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

theorem good_far {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G s (t + 1) S)
    (hv : v ∈ S) : Good G s t (far G S v) := by
  have hsub : far G S v ⊆ S := fun x hx => (mem_far.mp hx).2.1
  refine ⟨fun I hI => h.1 I (hI.trans hsub), fun I hI hc => ?_⟩
  refine h.2 (insert v I) (insert_subset hv (hI.trans hsub)) (hc.insert fun b hb => ?_)
  have hb' := mem_far.mp (hI hb)
  exact (G.compl_adj v b).mpr ⟨hb'.1.symm, hb'.2.2⟩

theorem good_near {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G (s + 1) t S)
    (hv : v ∈ S) : Good Gᶜ t s (near G S v) := by
  have hsub : near G S v ⊆ S := fun x hx => (mem_near.mp hx).1
  refine ⟨fun I hI => h.2 I (hI.trans hsub), fun I hI hc => ?_⟩
  rw [compl_compl] at hc
  exact h.1 (insert v I) (insert_subset hv (hI.trans hsub))
    (hc.insert fun b hb => (mem_near.mp (hI hb)).2)

theorem good_one {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good G s t S)
    (hst : s = 1 ∨ t = 1) : S = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases hst with rfl | rfl
  · exact h.1 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])
  · exact h.2 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])

/-- Table values from this size on mean that no such set exists. -/
def inf : ℤ := 1000000

/-- `T s t n`: a lower bound for `arcs` on `n` vertices without `s`-clique and independent `t`-set. -/
def T (s t n : ℕ) : ℤ := ((table s t).getD n (inf, 0, 0, 0)).1

/-- One table entry `(T, c, l, m)` follows from the entries for smaller sets. -/
def Entry (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Prop :=
  e.1 ≤ 0 ∨ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 * (e.1 - 1) < e.2.2.2 * n ∧ ∀ d < n,
    e.2.1 * (n * d - d * d - d - T s (t - 1) (n - 1 - d) - T t (s - 1) d) ≤ e.2.2.1 * d - e.2.2.2

instance (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Decidable (Entry s t n e) := by
  unfold Entry; infer_instance

/-- The table is closed under the recursion and every entry is justified. -/
theorem table_ok : ∀ p ∈ pairs, T p.1 p.2 0 = 0 ∧ (p.1 = 1 ∨ p.2 = 1 ∨
    2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1, p.2 - 1) ∈ pairs ∧ (p.2, p.1 - 1) ∈ pairs ∧
    2 ≤ (table p.1 p.2).length ∧ (table p.1 p.2).length ≤ 100 ∧
    T p.1 p.2 ((table p.1 p.2).length - 1) = inf ∧
    ∀ n < (table p.1 p.2).length, 0 < n →
      Entry p.1 p.2 n ((table p.1 p.2).getD n (inf, 0, 0, 0))) := by
  decide +kernel

/-- One step of the recursion: the entry for `n = #S` from the bounds for all smaller sets. -/
theorem step (G : SimpleGraph V) {s t : ℕ} {S : Finset V} (h : Good G (s + 1) (t + 1) S)
    (far_bound : ∀ F, Good G (s + 1) t F → T (s + 1) t #F ≤ arcs G F F)
    (near_bound : ∀ N, Good Gᶜ (t + 1) s N → T (t + 1) s #N ≤ arcs Gᶜ N N)
    (e : ℤ × ℤ × ℤ × ℤ) (he : Entry (s + 1) (t + 1) #S e) : e.1 ≤ arcs G S S := by
  rcases he with he | ⟨hc, hl, hr, hd⟩
  · exact he.trans (arcs_nonneg G S S)
  have hD : arcs G S S = ∑ v ∈ S, (#(near G S v) : ℤ) := sum_congr rfl fun v hv => row_sum G hv
  have hid : ∑ v ∈ S, (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
      + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) = 0 := by
    have h1 : ∑ v ∈ S, (arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S) =
        ∑ v ∈ S, (arcs G S S + arcs G (near G S v) (near G S v)) :=
      sum_congr rfl fun v hv => vertex_identity G hv
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_near, sum_const, nsmul_eq_mul]
      at h1 ⊢
    rw [← hD]
    linarith
  have hw : ∀ v ∈ S, e.2.1 * (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
      + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) ≥ e.2.2.2 - e.2.2.1 * #(near G S v) := by
    intro v hv
    obtain ⟨hF, hN⟩ := card_split G hv
    have h1 := far_bound _ (good_far h hv)
    have h2 := near_bound _ (good_near h hv)
    have h3 := arcs_compl G (near G S v)
    have h4 := hd _ hN
    rw [hF] at h1
    simp only [Nat.add_sub_cancel] at h4
    nlinarith
  have h5 := sum_le_sum hw
  rw [← mul_sum, hid, sum_sub_distrib, ← mul_sum, ← hD] at h5
  simp only [sum_const, nsmul_eq_mul, mul_zero] at h5
  by_contra hlt
  have h6 : arcs G S S ≤ e.1 - 1 := by omega
  have h7 := mul_le_mul_of_nonneg_left h6 hl
  linarith

/-- Every table value is a true lower bound. -/
theorem arcs_ge : ∀ k s t : ℕ, s + t ≤ k → (s, t) ∈ pairs → ∀ (G : SimpleGraph V) (S : Finset V),
    Good G s t S → T s t #S ≤ arcs G S S := by
  intro k
  induction k with
  | zero =>
    intro s t hk hp G S h
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    have := table_ok _ hp
    simp at this
  | succ k ih =>
    intro s t hk hp G S h
    obtain ⟨h0, h1⟩ := table_ok _ hp
    dsimp only at h0 h1
    by_cases hst : s = 1 ∨ t = 1
    · rw [good_one h hst, card_empty, h0]
      exact arcs_nonneg G _ _
    obtain ⟨hs, ht, hp1, hp2, hlen, hlen', hlast, hentry⟩ :=
      (h1.resolve_left fun e => hst (Or.inl e)).resolve_left fun e => hst (Or.inr e)
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp1 hp2
    have small (S : Finset V) (h : Good G (s + 1) (t + 1) S)
        (hn : #S < (table (s + 1) (t + 1)).length) : T (s + 1) (t + 1) #S ≤ arcs G S S := by
      rcases Nat.eq_zero_or_pos #S with h0' | hpos
      · rw [h0', h0]; exact arcs_nonneg G _ _
      · exact step G h (fun F hF => ih _ _ (by omega) hp1 G F hF)
          (fun N hN => ih _ _ (by omega) hp2 Gᶜ N hN) _ (hentry _ hn hpos)
    by_cases hn : #S < (table (s + 1) (t + 1)).length
    · exact small S h hn
    · obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq
        (show (table (s + 1) (t + 1)).length - 1 ≤ #S by omega)
      have h2 := small S' ⟨fun I hI => h.1 I (hI.trans hS'), fun I hI => h.2 I (hI.trans hS')⟩
        (by omega)
      rw [hcard, hlast] at h2
      have h3 := arcs_compl G S'
      have h4 := arcs_nonneg Gᶜ S' S'
      have h5 : (#S' : ℤ) ≤ 99 := by omega
      have h6 : (0 : ℤ) ≤ #S' := by positivity
      unfold inf at h2
      nlinarith

/-- `arcs` counts every edge of the induced subgraph twice. -/
theorem two_mul_ncard (G : SimpleGraph V) (X : Set V) (F : Finset V) (hF : ∀ x, x ∈ F ↔ x ∈ X) :
    2 * ((G.induce X).edgeSet.ncard : ℤ) = arcs G F F := by
  classical
  have : Fintype X := Fintype.ofFinset F hF
  have h1 := (G.induce X).sum_degrees_eq_twice_card_edges
  have h2 : (G.induce X).edgeSet.ncard = #(G.induce X).edgeFinset := by
    rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
  rw [h2]
  have h3 : arcs G F F = ∑ x : X, ((G.induce X).degree x : ℤ) := by
    unfold arcs
    rw [sum_subtype F hF]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun y _ => by simp [adj]
  rw [h3]
  exact_mod_cast h1.symm

/-- Six times the number of triangles in `S`: the pairs of adjacent neighbours, summed over `S`. -/
noncomputable def tri (G : SimpleGraph V) (S : Finset V) : ℤ :=
  ∑ w ∈ S, arcs G (near G S w) (near G S w)

/-- The sum of the squared degrees inside `S`. -/
noncomputable def sq (G : SimpleGraph V) (S : Finset V) : ℤ := ∑ w ∈ S, (#(near G S w) : ℤ) ^ 2

theorem adj_sq (G : SimpleGraph V) (x y : V) : adj G x y * adj G x y = adj G x y := by
  unfold adj; split <;> norm_num

theorem near_sum (G : SimpleGraph V) (S : Finset V) (w : V) (h : V → ℤ) :
    ∑ x ∈ near G S w, h x = ∑ x ∈ S, adj G w x * h x := by
  unfold near
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : G.Adj w x <;> simp [adj, hx]

theorem card_near (G : SimpleGraph V) (S : Finset V) (w : V) :
    (#(near G S w) : ℤ) = ∑ x ∈ S, adj G w x := by
  have h := near_sum G S w fun _ => 1
  simpa using h

theorem far_sum (G : SimpleGraph V) {S : Finset V} {w : V} (hw : w ∈ S) (h : V → ℤ) :
    ∑ x ∈ far G S w, h x = ∑ x ∈ S, (1 - adj G w x - if w = x then 1 else 0) * h x := by
  have h1 := split_sum G hw h
  rw [near_sum] at h1
  simp only [sub_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, hw, if_true]
  linarith

theorem tri_eq (G : SimpleGraph V) (S : Finset V) :
    tri G S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, adj G x y * (adj G x z * adj G y z) := by
  unfold tri arcs
  refine sum_congr rfl fun x _ => ?_
  rw [near_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [near_sum, mul_sum]

/-- The triangles among the non-neighbours of `w` are those that contain no neighbour of `w`. -/
theorem tri_far (G : SimpleGraph V) {S : Finset V} {w : V} (hw : w ∈ S) :
    tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
      (1 - adj G w x) * (1 - adj G w y) * (1 - adj G w z) *
        (adj G x y * (adj G x z * adj G y z)) := by
  rw [tri_eq, far_sum G hw]
  refine sum_congr rfl fun x _ => ?_
  rw [far_sum G hw, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [far_sum G hw, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e1 := adj_sq G x y
  have e2 := adj_sq G x z
  have e3 := adj_sq G y z
  by_cases hx : w = x
  · subst hx
    have h0 := adj_self G w
    simp only [h0, if_true]
    linear_combination ((1 - adj G w z) * adj G w z * adj G y z) * e1
  by_cases hy : w = y
  · subst hy
    have h0 := adj_self G w
    have hs := adj_comm G x w
    simp only [h0, if_true, hx, if_false, hs]
    rw [hs] at e1
    linear_combination ((1 - adj G w z) * adj G x z * adj G w z) * e1
  by_cases hz : w = z
  · subst hz
    have h0 := adj_self G w
    have hs := adj_comm G x w
    simp only [h0, if_true, hx, hy, if_false, hs]
    rw [hs] at e2
    linear_combination ((1 - adj G w y) * adj G x y * adj G y w) * e2
  simp only [hx, hy, hz, if_false]
  ring

theorem sum_in (S : Finset V) (g : V → V → V → V → ℤ) :
    ∑ w ∈ S, ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g w x y z =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S, g w x y z := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

theorem swap_xy (S : Finset V) (g : V → V → V → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x y z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g y x z := sum_comm

theorem swap_yz (S : Finset V) (g : V → V → V → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x y z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, g x z y :=
  sum_congr rfl fun _ _ => sum_comm

/-- Triangles among the non-neighbours, summed over all vertices. -/
theorem sum_tri_far (G : SimpleGraph V) (S : Finset V) :
    ∑ w ∈ S, tri G (far G S w) = ∑ w ∈ S, ((#S - 3 * #(near G S w)) *
      arcs G (near G S w) (near G S w) - tri G (near G S w) + 3 * sq G (near G S w)) := by
  classical
  let a := adj G
  let t : V → V → V → ℤ := fun x y z => a x y * (a x z * a y z)
  let d : V → ℤ := fun x => ∑ w ∈ S, a x w
  let c : V → V → ℤ := fun x y => ∑ w ∈ S, a x w * a y w
  have sa (x y : V) : a x y = a y x := adj_comm G x y
  have t1 (x y z : V) : t x y z = t y x z := by simp only [t]; rw [sa y x]; ring
  have t2 (x y z : V) : t x y z = t x z y := by simp only [t]; rw [sa z y]; ring
  have c1 (x y : V) : c x y = c y x := sum_congr rfl fun w _ => mul_comm _ _
  have hA (w : V) : arcs G (near G S w) (near G S w) = ∑ y ∈ S, ∑ z ∈ S, t w y z := by
    unfold arcs
    rw [near_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [near_sum, mul_sum]
  have hd (w : V) : (#(near G S w) : ℤ) = d w := card_near G S w
  have hT (w : V) : tri G (near G S w) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, a w x * (a w y * (a w z * t x y z)) := by
    rw [tri_eq, near_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [near_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [near_sum, mul_sum, mul_sum]
  have hQ (w : V) : sq G (near G S w) = ∑ y ∈ S, ∑ z ∈ S, t w y z * c w y := by
    unfold sq
    rw [near_sum]
    refine sum_congr rfl fun y _ => ?_
    have : (#(near G (near G S w) y) : ℤ) = c w y := by
      rw [card_near, near_sum]
    rw [this, ← sum_mul]
    have : ∑ z ∈ S, t w y z = a w y * c w y := by simp only [t, c, mul_sum]
    rw [this]
    ring
  -- the left side, with the sum over `w` innermost
  have left : ∑ w ∈ S, tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
      (t x y z * (#S - d x - d y - d z + c x y + c x z + c y z)) -
      ∑ w ∈ S, tri G (near G S w) := by
    have l1 : ∑ w ∈ S, tri G (far G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S,
        (1 - a w x) * (1 - a w y) * (1 - a w z) * t x y z := by
      rw [sum_congr rfl fun w hw => tri_far G hw, sum_in]
    have l2 : ∑ w ∈ S, tri G (near G S w) = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S,
        a w x * (a w y * (a w z * t x y z)) := by
      rw [sum_congr rfl fun w _ => hT w, sum_in]
    rw [l1, l2]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have hn : (#S : ℤ) = ∑ w ∈ S, 1 := by simp
    simp only [d, c, hn, mul_add, mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [sa w x, sa w y, sa w z]
    ring
  have s1 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d y = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
    rw [swap_xy]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t1]
  have s2 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d z = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
    rw [swap_yz, ← s1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t2]
  have s3 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x z =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
    rw [swap_yz]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t2]
  have s4 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c y z =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
    rw [swap_xy, ← s3]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [t1]
  have right : ∑ w ∈ S, ((#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
      tri G (near G S w) + 3 * sq G (near G S w)) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (t x y z * (#S - 3 * d x + 3 * c x y)) -
      ∑ w ∈ S, tri G (near G S w) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [hA, hd, hQ]
    have : ∑ y ∈ S, ∑ z ∈ S, t w y z * (#S - 3 * d w + 3 * c w y) =
        (#S - 3 * d w) * ∑ y ∈ S, ∑ z ∈ S, t w y z + 3 * ∑ y ∈ S, ∑ z ∈ S, t w y z * c w y := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rw [this]
    ring
  rw [left, right]
  congr 1
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at s1 s2 s3 s4 ⊢
  have k1 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * (3 * d x) =
      3 * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * d x := by
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have k2 : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * (3 * c x y) =
      3 * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, t x y z * c x y := by
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [k1, k2]
  linarith

theorem triple_subset {S : Finset V} {w x y : V} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    ({w, x, y} : Finset V) ⊆ S := by
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- Without triangles the neighbours of a vertex span no edge. -/
theorem near_indep {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) {w : V}
    (hw : w ∈ S) : arcs G (near G S w) (near G S w) = 0 := by
  unfold arcs
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  have hx' := mem_near.mp hx
  have hy' := mem_near.mp hy
  unfold adj
  refine if_neg fun hxy => h.1 {w, x, y} (triple_subset hw hx'.1 hy'.1) ?_
  exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2, hy'.2, hxy⟩

theorem tri_zero {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) : tri G S = 0 :=
  sum_eq_zero fun _ hw => near_indep h hw

theorem deg_lt {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 t S) {w : V}
    (hw : w ∈ S) : #(near G S w) < t := by
  by_contra! hge
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hge
  refine h.2 I (hI.trans fun x hx => (mem_near.mp hx).1) ⟨?_, hc⟩
  intro x hx y hy hxy
  have hx' := mem_near.mp (hI hx)
  have hy' := mem_near.mp (hI hy)
  refine (G.compl_adj x y).mpr ⟨hxy, fun ha => ?_⟩
  exact h.1 {w, x, y} (triple_subset hw hx'.1 hy'.1)
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2, hy'.2, ha⟩)

theorem good_swap {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good Gᶜ t s S) :
    Good G s t S := ⟨fun I hI => by simpa using h.2 I hI, h.1⟩

theorem good_compl {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good G s t S) :
    Good Gᶜ t s S := ⟨h.2, fun I hI => by simpa using h.1 I hI⟩

theorem size_ok {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (hp : (s, t) ∈ pairs)
    (h : Good G s t S) (hS : #S ≤ 99) : T s t #S < inf := by
  have h1 := arcs_ge _ s t le_rfl hp G S h
  have h2 := arcs_compl G S
  have h3 := arcs_nonneg Gᶜ S S
  have h4 : (#S : ℤ) ≤ 99 := by exact_mod_cast hS
  have h5 : (0 : ℤ) ≤ #S := by positivity
  unfold inf
  nlinarith

theorem arcs_even (G : SimpleGraph V) (S : Finset V) : arcs G S S % 2 = 0 := by
  have h := two_mul_ncard G (S : Set V) S fun x => by simp
  omega

/-- A vertex of degree `k` is possible in a triangle-free set of `n` vertices without an independent
`t`-set. -/
def degOk (t n k : ℕ) : Prop := k < t ∧ T 3 (t - 1) (n - 1 - k) < inf

instance (t n k : ℕ) : Decidable (degOk t n k) := by unfold degOk; infer_instance

/-- All candidates for the sum of the degrees and the sum of their squares in such a set, listed by
the numbers `a, b, c, e` of vertices of degree 1, 2, 3 and 4. -/
def seqs (t n : ℕ) : List (ℤ × ℤ) :=
  (List.range (n + 1)).flatMap fun a => (List.range (n + 1 - a)).flatMap fun b =>
    (List.range (n + 1 - a - b)).flatMap fun c => (List.range (n + 1 - a - b - c)).flatMap fun e =>
      if (n - a - b - c - e = 0 ∨ degOk t n 0) ∧ (a = 0 ∨ degOk t n 1) ∧ (b = 0 ∨ degOk t n 2) ∧
        (c = 0 ∨ degOk t n 3) ∧ (e = 0 ∨ degOk t n 4) ∧ ((a : ℤ) + 2 * b + 3 * c + 4 * e) % 2 = 0 ∧
        T 3 t n ≤ (a : ℤ) + 2 * b + 3 * c + 4 * e ∧
        (a : ℤ) + 2 * b + 3 * c + 4 * e ≤ n * (n - 1) - T t 3 n
      then [((a : ℤ) + 2 * b + 3 * c + 4 * e, (a : ℤ) + 4 * b + 9 * c + 16 * e)] else []

theorem mem_seqs {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G 3 (t + 1) S)
    (ht : t + 1 ≤ 5) (hp1 : (3, t + 1) ∈ pairs) (hp2 : (t + 1, 3) ∈ pairs) (hp3 : (3, t) ∈ pairs)
    (hn : #S ≤ 99) : (arcs G S S, sq G S) ∈ seqs (t + 1) #S := by
  classical
  let c : ℕ → ℕ := fun j => #(S.filter fun x => #(near G S x) = j)
  have fiber (g : ℕ → ℤ) : ∑ x ∈ S, g #(near G S x) =
      c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3 + c 4 * g 4 := by
    have maps : ∀ x ∈ S, #(near G S x) ∈ range 5 := fun x hx =>
      mem_range.mpr ((deg_lt h hx).trans_le ht)
    rw [← sum_fiberwise_of_maps_to maps]
    have e (j : ℕ) : ∑ x ∈ S.filter (fun x => #(near G S x) = j), g #(near G S x) = c j * g j := by
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
    simp only [e, sum_range_succ, sum_range_zero, zero_add]
  have hD : arcs G S S = c 1 + 2 * c 2 + 3 * c 3 + 4 * c 4 := by
    have e : arcs G S S = ∑ x ∈ S, (#(near G S x) : ℤ) := sum_congr rfl fun x hx => row_sum G hx
    rw [e, fiber fun k => (k : ℤ)]
    push_cast
    ring
  have hQ : sq G S = c 1 + 4 * c 2 + 9 * c 3 + 16 * c 4 := by
    unfold sq
    rw [fiber fun k => (k : ℤ) ^ 2]
    push_cast
    ring
  have hN : #S = c 0 + c 1 + c 2 + c 3 + c 4 := by
    have e := fiber fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at e
    exact_mod_cast e
  have ok (j : ℕ) : c j = 0 ∨ degOk (t + 1) #S j := by
    rcases Nat.eq_zero_or_pos (c j) with h0 | hpos
    · exact Or.inl h0
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    obtain ⟨hx, hj⟩ := mem_filter.mp hx
    have h1 := deg_lt h hx
    have h2 := card_split G hx
    have h3 := size_ok hp3 (good_far h hx) (by omega)
    rw [h2.1, hj] at h3
    exact Or.inr ⟨hj ▸ h1, h3⟩
  have low := arcs_ge _ 3 (t + 1) le_rfl hp1 G S h
  have high := arcs_ge _ (t + 1) 3 le_rfl hp2 Gᶜ S (good_compl h)
  have total := arcs_compl G S
  have even := arcs_even G S
  unfold seqs
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨c 1, by omega, c 2, by omega, c 3, by omega, c 4, by omega, ?_⟩
  have h0 : #S - c 1 - c 2 - c 3 - c 4 = c 0 := by omega
  rw [h0, ← hD, ← hQ, if_pos ⟨ok 0, ok 1, ok 2, ok 3, ok 4, even, low, by linarith⟩]
  simp

/-- Triangles of `G` and of its complement together, through the degrees in the complement. -/
theorem tri_compl (G : SimpleGraph V) (S : Finset V) : tri G S + tri Gᶜ S =
    #S * (#S - 1) * (#S - 2) - 3 * (#S - 1) * arcs Gᶜ S S + 3 * sq Gᶜ S := by
  have e (x : V) (hx : x ∈ S) : arcs G (near G S x) (near G S x) =
      (#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x)) -
      (arcs Gᶜ S S + arcs Gᶜ (near Gᶜ S x) (near Gᶜ S x) - 2 * arcs Gᶜ (near Gᶜ S x) S) := by
    have h1 : near G S x = far Gᶜ S x := by
      ext y
      rw [mem_near, mem_far, G.compl_adj]
      constructor
      · rintro ⟨hy, ha⟩
        exact ⟨ha.ne', hy, fun hn => hn.2 ha⟩
      · rintro ⟨hne, hy, hn⟩
        exact ⟨hy, by_contra fun ha => hn ⟨hne.symm, ha⟩⟩
    have h2 := vertex_identity Gᶜ hx
    have h3 := arcs_compl G (far Gᶜ S x)
    have h4 := card_split Gᶜ hx
    have h5 : (#(far Gᶜ S x) : ℤ) = #S - 1 - #(near Gᶜ S x) := by omega
    rw [h1]
    rw [h5] at h3
    linarith
  have hD : arcs Gᶜ S S = ∑ x ∈ S, (#(near Gᶜ S x) : ℤ) :=
    sum_congr rfl fun x hx => row_sum Gᶜ hx
  have h1 : tri G S = ∑ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x)) -
      (arcs Gᶜ S S + arcs Gᶜ (near Gᶜ S x) (near Gᶜ S x) - 2 * arcs Gᶜ (near Gᶜ S x) S)) :=
    sum_congr rfl e
  have h2 : ∑ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x))) =
      #S * ((#S - 1) * (#S - 2)) - (2 * #S - 3) * arcs Gᶜ S S + sq Gᶜ S := by
    have : ∀ x ∈ S, ((#S - 1 - #(near Gᶜ S x) : ℤ) * (#S - 2 - #(near Gᶜ S x))) =
        (#S - 1) * (#S - 2) - (2 * #S - 3) * #(near Gᶜ S x) + (#(near Gᶜ S x) : ℤ) ^ 2 :=
      fun x _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← hD]
    rfl
  rw [h1, sum_sub_distrib, h2, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_near, sum_const,
    nsmul_eq_mul]
  unfold tri sq
  ring

/-- Both identities with multipliers `p` and `r`, for a set without 4-clique. -/
theorem level {G : SimpleGraph V} {t : ℕ} {S : Finset V} (h : Good G (3 + 1) t S)
    (a b p r K : ℤ) (hK : ∀ w ∈ S, K ≤ a * #(near G S w) -
      b * arcs G (near G S w) (near G S w) +
      p * (arcs G (far G S w) (far G S w) - arcs G (near G S w) (near G S w) +
        2 * (#(near G S w) : ℤ) ^ 2 - #S * #(near G S w)) +
      r * (tri G (far G S w) - (#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
        3 * sq G (near G S w))) : #S * K ≤ a * arcs G S S - b * tri G S := by
  have hD : arcs G S S = ∑ w ∈ S, (#(near G S w) : ℤ) := sum_congr rfl fun w hw => row_sum G hw
  have i2 : ∑ w ∈ S, (arcs G (far G S w) (far G S w) - arcs G (near G S w) (near G S w) +
      2 * (#(near G S w) : ℤ) ^ 2 - #S * #(near G S w)) = 0 := by
    have h1 : ∑ v ∈ S, (arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S) =
        ∑ v ∈ S, (arcs G S S + arcs G (near G S v) (near G S v)) :=
      sum_congr rfl fun v hv => vertex_identity G hv
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_near, sum_const, nsmul_eq_mul]
      at h1 ⊢
    rw [← hD]
    linarith
  have i3 : ∑ w ∈ S, (tri G (far G S w) - (#S - 3 * #(near G S w)) *
      arcs G (near G S w) (near G S w) - 3 * sq G (near G S w)) = 0 := by
    have h1 := sum_tri_far G S
    have h2 : ∀ w ∈ S, tri G (near G S w) = 0 := fun w hw =>
      tri_zero (good_swap (good_near h hw))
    have h3 : ∑ w ∈ S, ((#S - 3 * #(near G S w)) * arcs G (near G S w) (near G S w) -
        tri G (near G S w) + 3 * sq G (near G S w)) = ∑ w ∈ S, ((#S - 3 * #(near G S w)) *
        arcs G (near G S w) (near G S w) + 3 * sq G (near G S w)) :=
      sum_congr rfl fun w hw => by rw [h2 w hw, sub_zero]
    rw [h3] at h1
    simp only [sum_add_distrib, sum_sub_distrib] at h1 ⊢
    linarith
  have h1 := sum_le_sum hK
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum (a := p), i2,
    ← mul_sum (a := r), i3, sum_sub_distrib, ← mul_sum (a := a), ← mul_sum (a := b), ← hD] at h1
  unfold tri
  linarith

/-- `(L, c, p, r, K)` for sets of `m` vertices without 4-clique and independent 4-set: `L` bounds
`15 * arcs - tri` from below, and the multipliers `c, p, r` give at least `K` per vertex. -/
def mult : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 10 => (375, 4, 6, -1, 150)
  | 11 => (510, 7, 12, -2, 324)
  | 12 => (660, 3, 6, -1, 165)
  | 13 => (824, 3, 7, -1, 190)
  | 14 => (1008, 2, 6, -1, 144)
  | 15 => (1200, 3, 9, -1, 240)
  | 16 => (1432, 12, 38, -5, 1074)
  | 17 => (1632, 1, 0, 0, 96)
  | _ => (0, 1, 0, 0, 0)

/-- The part of the inequality that belongs to the neighbours of a vertex of degree `d`. -/
def nearPart (m d c p r : ℤ) (x : ℤ × ℤ) : ℤ :=
  15 * c * d - c * x.1 + p * (2 * d ^ 2 - m * d - x.1) - r * ((m - 3 * d) * x.1 + 3 * x.2)

/-- The part that belongs to its `f` non-neighbours, through the degrees in the complement. -/
def farPart (f p r : ℤ) (y : ℤ × ℤ) : ℤ :=
  p * (f * (f - 1) - y.1) + r * (f * (f - 1) * (f - 2) - 3 * (f - 1) * y.1 + 3 * y.2)

/-- The multipliers for `m` vertices work for a vertex of degree `d`. -/
def MultOk (m d : ℕ) : Prop := T 3 4 d < inf → T 3 4 (m - 1 - d) < inf →
  ∀ x ∈ seqs 4 d, ∀ y ∈ seqs 4 (m - 1 - d), (mult m).2.2.2.2 ≤
    nearPart m d (mult m).2.1 (mult m).2.2.1 (mult m).2.2.2.1 x +
    farPart (m - 1 - d : ℕ) (mult m).2.2.1 (mult m).2.2.2.1 y

instance (m d : ℕ) : Decidable (MultOk m d) := by unfold MultOk; infer_instance

theorem mult_ok : ∀ m < 18, 10 ≤ m →
    ((mult m).2.1 * ((mult m).1 - 1) < m * (mult m).2.2.2.2 ∧ 0 < (mult m).2.1) ∧
    ∀ d < m, MultOk m d := by
  decide +kernel

/-- `15 * arcs - tri` on 10 to 17 vertices without a 4-clique and without an independent 4-set. -/
theorem four_four {G : SimpleGraph V} {X : Finset V} (h : Good G 4 4 X) (h1 : 10 ≤ #X)
    (h2 : #X < 18) : (mult #X).1 ≤ 15 * arcs G X X - tri G X := by
  obtain ⟨⟨hround, hc⟩, hloc⟩ := mult_ok #X h2 h1
  have key := level (t := 4) h (15 * (mult #X).2.1) (mult #X).2.1 (mult #X).2.2.1 (mult #X).2.2.2.1
    (mult #X).2.2.2.2 fun w hw => by
    have gn : Good G 3 4 (near G X w) := good_swap (good_near h hw)
    have gf : Good Gᶜ 3 4 (far G X w) := good_compl (good_far (t := 3) h hw)
    obtain ⟨cf, cn⟩ := card_split G hw
    have x := mem_seqs gn (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have y := mem_seqs gf (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have sx := size_ok (by decide) gn (by omega)
    have sy := size_ok (by decide) gf (by omega)
    rw [cf] at y sy
    have loc := hloc _ cn sx sy _ x _ y
    have t1 := tri_compl G (far G X w)
    have t2 := tri_zero gf
    have t3 := arcs_compl G (far G X w)
    rw [cf] at t1 t3
    unfold nearPart farPart at loc
    dsimp only at loc
    have t4 : arcs G (far G X w) (far G X w) =
        ((#X - 1 - #(near G X w) : ℕ) : ℤ) * (((#X - 1 - #(near G X w) : ℕ) : ℤ) - 1) -
        arcs Gᶜ (far G X w) (far G X w) := by linarith
    have t5 : tri G (far G X w) = ((#X - 1 - #(near G X w) : ℕ) : ℤ) *
        (((#X - 1 - #(near G X w) : ℕ) : ℤ) - 1) * (((#X - 1 - #(near G X w) : ℕ) : ℤ) - 2) -
        3 * (((#X - 1 - #(near G X w) : ℕ) : ℤ) - 1) * arcs Gᶜ (far G X w) (far G X w) +
        3 * sq Gᶜ (far G X w) := by linarith
    rw [t4, t5]
    linarith
  by_contra! hlt
  have h3 : 15 * arcs G X X - tri G X ≤ (mult #X).1 - 1 := by omega
  have h4 := mul_le_mul_of_nonneg_left h3 hc.le
  linarith

theorem top_ok : ∀ d < 24, T 3 5 d < inf → T 4 4 (23 - d) < inf → 10 ≤ 23 - d ∧ 23 - d < 18 ∧
    ∀ x ∈ seqs 5 d, (1200 : ℤ) ≤ 138 * d + (mult (23 - d)).1 + 15 * (2 * (d : ℤ) ^ 2 - 24 * d - x.1) +
      ((24 - 3 * d) * x.1 + 3 * x.2) := by
  decide +kernel

/-- A set of 24 vertices without 4-clique and without independent 5-set spans at least 105 edges. -/
theorem arcs_twentyfour {G : SimpleGraph V} {J : Finset V} (h : Good G 4 5 J) (hJ : #J = 24) :
    209 ≤ arcs G J J := by
  have key := level (t := 5) h 138 0 15 (-1) 1200 fun w hw => by
    have gn : Good G 3 5 (near G J w) := good_swap (good_near h hw)
    have gf : Good G 4 4 (far G J w) := good_far (t := 4) h hw
    obtain ⟨cf, cn⟩ := card_split G hw
    rw [hJ] at cf cn
    have x := mem_seqs gn (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have sx := size_ok (by decide) gn (by omega)
    have sy := size_ok (by decide) gf (by omega)
    have e : 24 - 1 - #(near G J w) = 23 - #(near G J w) := by omega
    rw [cf, e] at sy
    obtain ⟨l1, l2, loc⟩ := top_ok _ cn sx sy
    have ff := four_four gf (by omega) (by omega)
    rw [cf, e] at ff
    have loc := loc _ x
    dsimp only at loc
    rw [hJ]
    push_cast
    linarith
  rw [hJ] at key
  push_cast at key
  omega

end OMA.RamseyCount

open OMA.RamseyCount in
theorem OMA.solution : OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1.H1 := by
  intro G hG hGc v hd
  have good : Good G (3 + 1) (5 + 1) Finset.univ := ⟨fun I _ => hG I, fun I _ => hGc I⟩
  have near_eq : G.neighborSet v = near G Finset.univ v := by ext x; simp [mem_near]
  have far_edges := two_mul_ncard G {x | x ≠ v ∧ ¬ G.Adj v x} (far G Finset.univ v)
    fun x => by simp [mem_far]
  have near_edges := two_mul_ncard G {x | G.Adj v x} (near G Finset.univ v)
    fun x => by simp [mem_near]
  have far_card := (card_split G (Finset.mem_univ v)).1
  rw [near_eq, Set.ncard_coe_finset] at hd ⊢
  rw [Finset.card_univ, Fintype.card_fin, hd] at far_card
  -- the 11 neighbours span at most 27 edges
  have near_bound := arcs_ge _ 6 3 le_rfl (by decide) Gᶜ _ (good_near good (Finset.mem_univ v))
  have pairs := arcs_compl G (near G Finset.univ v)
  have value : T 6 3 11 = 55 := by decide +kernel
  rw [hd, value] at near_bound
  rw [hd] at pairs ⊢
  -- the 24 non-neighbours span at least 105
  have far_bound := arcs_twentyfour (good_far good (Finset.mem_univ v)) far_card
  push_cast at pairs
  omega
