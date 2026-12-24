import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_3_10_p_0057_R1
import Mathlib

-- Step the-exact-value-of-the-ramsey-number-r-3-10-p-0057.R1.H4: hypothesis H4 of reduction the-exact-value-of-the-ramsey-number-r-3-10-p-0057.R1
-- Credit: @Pampasgras

/-!
Edge counting for graphs without an `s`-clique and without an independent `t`-set.

For a set `S` of `n` vertices and `v` in `S`, the neighbours of `v` in `S` contain no `(s - 1)`-clique,
and the other vertices contain no independent `(t - 1)`-set. Counting edges through every `v` and
adding up gives one linear inequality for the degrees (`step`), so lower bounds for smaller sets give
lower bounds for `S`. `table` holds these bounds together with the multipliers that prove them,
`table_ok` checks it, and `arcs_ge` is the resulting theorem. The step needs its value for
triangle-free graphs on `39 - d` vertices without an independent 9-set, `d ≤ 7`.
The method goes back to Graver and Yackel (J. Combin. Theory 4 (1968) 125-175).
-/

namespace OMA.RamseyCount

open Finset

/-- The pairs `(s, t)` that the recursion visits. -/
def pairs : List (ℕ × ℕ) :=
  [(2, 1), (2, 2), (3, 1), (2, 3), (3, 2), (4, 1), (2, 4), (3, 3), (4, 2), (5, 1), (2, 5), (3, 4), (5, 2), (6, 1), (2, 6), (3, 5), (6, 2), (7, 1), (2, 7), (3, 6), (7, 2), (8, 1), (2, 8), (3, 7), (8, 2), (9, 1), (3, 8), (9, 2), (3, 9)]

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
  | 5, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (1000000, 1, 0, 1)]
  | 6, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 6 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (1000000, 1, 0, 1)]
  | 3, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
    (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 12, 12), (14, 1, 9, 14), (20, 1, 12, 24), (30, 1, 9, 24),
    (40, 1, 6, 20), (52, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 6, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 7, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 7 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 6 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (2, 1, 6, 2), (4, 1, 7, 4), (6, 1, 8, 6), (8, 1, 9, 8), (10, 1, 14, 14), (16, 1, 11, 16),
    (22, 1, 12, 22), (29, 1, 9, 20), (38, 1, 14, 38), (50, 1, 11, 36), (62, 1, 12, 46),
    (76, 1, 9, 40), (90, 1, 12, 60), (1000000, 1, 0, 1)]
  | 7, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (30, 1, 200000, 1000000),
    (1000000, 1, 0, 1)]
  | 8, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 8 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 7 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (2, 1, 7, 2), (4, 1, 8, 4), (6, 1, 9, 6), (8, 1, 10, 8), (10, 1, 11, 10),
    (12, 1, 16, 16), (18, 1, 13, 18), (24, 1, 14, 24), (30, 1, 16, 32), (39, 1, 13, 31),
    (47, 1, 16, 44), (57, 1, 13, 41), (70, 1, 17, 62), (83, 1, 14, 58), (98, 1, 15, 70),
    (114, 1, 12, 62), (132, 1, 15, 86), (1000000, 1, 0, 1)]
  | 8, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (30, 1, 200000, 1000000),
    (42, 3, 500000, 3000000), (1000000, 1, 0, 1)]
  | 9, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 3, 8 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 8, 2), (4, 1, 9, 4), (6, 1, 10, 6), (8, 1, 11, 8),
    (10, 1, 12, 10), (12, 1, 13, 12), (14, 1, 18, 18), (20, 1, 15, 20), (26, 1, 16, 26),
    (32, 1, 17, 32), (39, 1, 14, 30), (48, 1, 18, 45), (57, 1, 18, 51), (66, 1, 15, 47),
    (77, 1, 18, 63), (89, 1, 22, 85), (104, 1, 19, 82), (119, 1, 20, 95), (135, 1, 17, 88),
    (153, 1, 20, 113), (172, 1, 17, 104), (193, 1, 19, 126), (1000000, 1, 0, 1)]
  | 9, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (30, 1, 200000, 1000000),
    (42, 3, 500000, 3000000), (56, 7, 1000000, 7000000), (1000000, 1, 0, 1)]
  | 3, 9 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 9, 2), (4, 1, 10, 4), (6, 1, 11, 6),
    (8, 1, 12, 8), (10, 1, 13, 10), (12, 1, 14, 12), (14, 1, 15, 14), (16, 1, 20, 20),
    (22, 1, 17, 22), (28, 1, 18, 28), (34, 1, 19, 34), (40, 1, 21, 42), (48, 1, 18, 41),
    (57, 1, 21, 54), (66, 1, 22, 63), (76, 1, 19, 60), (87, 1, 20, 69), (98, 1, 23, 86),
    (110, 1, 20, 81), (124, 1, 22, 97), (139, 1, 26, 124), (156, 1, 23, 119), (174, 1, 24, 134),
    (191, 1, 26, 155), (211, 1, 23, 147), (232, 1, 26, 177), (255, 1, 23, 167),
    (278, 1, 25, 193), (1000000, 1, 0, 1)]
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

/-- The table value for `39 - d` vertices beats `d * (20 - d)` edges for every `d ≤ 7`. -/
theorem table_small : ∀ d : ℕ, d < 8 → 2 * ((d : ℤ) * (20 - d)) < T 3 9 (39 - d) := by decide +kernel

end OMA.RamseyCount

open OMA.RamseyCount in
theorem OMA.solution : OMA.R_the_exact_value_of_the_ramsey_number_r_3_10_p_0057_R1.H4 := by
  intro G hG hGc v hd
  have good : Good G 3 (9 + 1) Finset.univ := ⟨fun I _ => hG I, fun I _ => hGc I⟩
  have bound := arcs_ge 12 3 9 (by decide) (by decide) G _ (good_far good (Finset.mem_univ v))
  have near_eq : G.neighborSet v = near G Finset.univ v := by ext x; simp [mem_near]
  have edges := two_mul_ncard G {x | x ≠ v ∧ ¬ G.Adj v x} (far G Finset.univ v)
    fun x => by simp [mem_far]
  rw [near_eq, Set.ncard_coe_finset] at hd ⊢
  rw [(card_split G (Finset.mem_univ v)).1, Finset.card_univ, Fintype.card_fin, ← edges] at bound
  generalize (near G Finset.univ v).card = d at *
  have small := table_small d (by omega)
  have cast : ((d * (20 - d) : ℕ) : ℤ) = d * (20 - d) := by
    push_cast [Nat.cast_sub (by omega : d ≤ 20)]
    ring
  have : 40 - 1 - d = 39 - d := by omega
  rw [this] at bound
  zify
  rw [← Nat.cast_mul, cast]
  linarith
