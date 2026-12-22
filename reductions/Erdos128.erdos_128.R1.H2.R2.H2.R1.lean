import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2

/-!
# Erdős 128, small-second-moment middle range: structural eliminations and neighborhood-union split

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2.H2` asks for a sparse half (a set `V'` with
`2 * V'.ncard + 1 ≥ n` and `50 * e(G[V']) ≤ n ^ 2`) in every triangle-free graph `G` on `n`
vertices with `2 n ^ 2 < 25 e`, `5 e < n ^ 2`, and `11240 D + 931 n ^ 3 < 14163 n e`, where
`D = ∑ v, d(v) ^ 2`.

In `main` below, we unconditionally prove sparse halves and eliminate the following families,
while also proving exact structural and analytic consequences passed into `H1` and `H2`:

1. **Exact finite-`n` zero-loss fractional equivalence** (`fractional_sparse_half`): any
   fractional weighting `x : V → ℝ` with `0 ≤ x v ≤ 1`, `∑ v, x v ≥ ⌊n / 2⌋`, and
   `25 * ∑ u, ∑ v, (if G.Adj u v then x u * x v else 0) ≤ n ^ 2` rounds without loss (via
   concave pairwise mass transfer) to an integral sparse half `V'`. Exposed as a public lemma
   for downstream solvers.
2. **Small graphs (`n < 12`)** (`small_n_sparse_half`): every triangle-free graph on fewer than
   12 vertices has a sparse half (via elementary Ramsey bounds `R(3, 3) = 6`, `R(3, 4) ≤ 10`,
   and neighborhood-or-complement dichotomies).
3. **Cauchy-Schwarz density floor (`934 n ^ 2 < 10000 e`)** (`density_floor_of_moment`): from
   `4 e ^ 2 ≤ n D` and `11240 D + 931 n ^ 3 < 14163 n e`, we deduce `934 n ^ 2 < 10000 e`.
4. **Large independent set (`α(G) ≥ 5 n / 12`)** (`indep_ge_five_twelfths`): eliminated for all
   triangle-free graphs with `5 e < n ^ 2` via exact two-candidate averaging on `I ∪ Y_1` and
   `X_+ ∪ Y_2`, hence also eliminating `Δ(G) ≥ 5 n / 12`.
5. **`C_5`-homomorphic and bipartite graphs** (`hom_C5_sparse_half`): eliminated for all `n`.
6. **`And(3)`-homomorphic graphs** (`and3_hom_sparse_half`): every graph homomorphic to the
   8-vertex Andrásfai graph `And(3)` has a sparse half for every `n` (both even and odd).
7. **Jin / Häggkvist minimum-degree theorem (`δ(G) > 3 n / 8`)** (`jin_min_deg_le_three_eighths`):
   every triangle-free graph with `δ(G) > 3 n / 8` is homomorphic to `C_5` and hence eliminated,
   leaving `∃ v, 8 d(v) ≤ 3 n`.

The remaining tightened core is then split into two deep structural regimes:

* `H1` (**Case A: neighborhood-union covering regime**): there exist distinct non-adjacent
  vertices `u, w` with `2 * |N(u) ∪ N(w)| ≥ n`. We further eliminate every covering pair whose
  asymmetric cut bound `50 * |N(u) \ N(w)| * (⌊n / 2⌋ - d(u))` (or symmetrically for `w`) is at
  most `n ^ 2`, which in particular forces `50 * |N(u) ∩ N(w)| < 11 n`.
* `H2` (**Case B: sub-half neighborhood-union regime**): every non-adjacent pair `u, w`
  (including `u = w`) satisfies `2 * |N(u) ∪ N(w)| < n`. Summing `2 * (d(u) + d(w) - |N(u) ∩ N(w)|) < n`
  over all non-adjacent ordered pairs and using triangle-freeness to count 2-walks proves the exact
  walk-counting degree-moment inequality
  `0 < ∑ v, (3 d(v) - n) * (2 d(v) - n)` (equivalently `6 D + n ^ 3 > 10 n e`),
  and deduces `∃ v, 3 d(v) < n` (`δ(G) < n / 3`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1

open Finset OMA.R_Erdos128_erdos_128_R1

/-- Case A (neighborhood-union covering regime): some distinct non-adjacent pair covers at least
half the vertices, with both asymmetric cut bounds exceeding the sparse-half threshold and fewer
than `11 n / 50` common neighbors. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard) ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet w \ G.neighborSet u).ncard *
          (Fintype.card V / 2 - (G.neighborSet w).ncard) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Case B (sub-half neighborhood-union regime): every non-adjacent pair covers fewer than half the
vertices, forcing the exact walk-counting degree-moment inequality and `δ(G) < n / 3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    (0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) →
    (∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/- ## Section 1: Common graph and averaging helpers -/

lemma sparse_of_finset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : S.card = Fintype.card V / 2)
    (hD : 25 * ∑ u ∈ S, (S.filter (G.Adj u)).card ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hS]; omega, ?_⟩
  have := two_mul_induce G S
  omega

private lemma D_indep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w) :
    ∑ u ∈ S, (S.filter (G.Adj u)).card = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw; exact hS u hu w hw

private lemma sparse_of_indep_ge_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hcard : Fintype.card V / 2 ≤ I.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hSI, hS⟩ := Finset.exists_subset_card_eq hcard
  refine sparse_of_finset G S hS ?_
  rw [D_indep G S fun u hu w hw => hI u (hSI hu) w (hSI hw)]
  simp

private lemma D_union {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I Y : Finset V) (hdisj : Disjoint I Y)
    (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) :
    ∑ u ∈ I ∪ Y, ((I ∪ Y).filter (G.Adj u)).card =
      ∑ u ∈ Y, (Y.filter (G.Adj u)).card + 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card := by
  have hsplit : ∀ u, ((I ∪ Y).filter (G.Adj u)).card =
      (I.filter (G.Adj u)).card + (Y.filter (G.Adj u)).card := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
  simp_rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, (I.filter (G.Adj u)).card = 0 := D_indep G I hI
  have hswap : ∑ u ∈ I, (Y.filter (G.Adj u)).card = ∑ u ∈ Y, (I.filter (G.Adj u)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [G.adj_comm]
  rw [hII, hswap]
  ring

private lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = ((univ : Finset V).filter (G.Adj v)).card := by
  have : G.neighborSet v = (((univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

private lemma induce_edge_card_le_prod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A B : Finset V)
    (hcover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ A.card * B.card := by
  classical
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hinj : Function.Injective (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  have hsub : Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
      (G.induce (S : Set V)).edgeSet ⊆ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      rcases hcover u.1 u.2 v.1 v.2 hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(u.1, v.1), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(v.1, u.1), Finset.mem_product.mpr ⟨hv, hu⟩, by simp [g, Sym2.eq_swap]⟩)
  calc
    (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V) ''
        (G.induce (S : Set V)).edgeSet).ncard
      ≤ (((A ×ˢ B).image g : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((A ×ˢ B).image g).card := Set.ncard_coe_finset _
    _ ≤ (A ×ˢ B).card := Finset.card_image_le
    _ = A.card * B.card := Finset.card_product A B

private lemma sum_sum_erase {V : Type} [DecidableEq V] (S : Finset V) (c : V → ℕ) :
    ∑ v ∈ S, ∑ u ∈ S.erase v, c u + ∑ u ∈ S, c u = S.card * ∑ u ∈ S, c u := by
  calc ∑ v ∈ S, ∑ u ∈ S.erase v, c u + ∑ u ∈ S, c u
      = ∑ v ∈ S, (∑ u ∈ S.erase v, c u + c v) := by rw [Finset.sum_add_distrib]
    _ = ∑ _v ∈ S, ∑ u ∈ S, c u := Finset.sum_congr rfl fun v hv => Finset.sum_erase_add S c hv
    _ = S.card * ∑ u ∈ S, c u := by rw [Finset.sum_const, smul_eq_mul]

private lemma avg_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z Y : Finset V) (y m : ℕ) (hY : Y.card = m + 2) :
    ∃ v ∈ Y, (m + 2) * (2 * y * m * ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card) ≤
      m * (2 * y * (m + 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) := by
  have hne : Y.Nonempty := by rw [← Finset.card_pos, hY]; omega
  apply Finset.exists_le_of_sum_le hne
  have ha := sum_sum_erase Y (fun u => (Z.filter (G.Adj u)).card)
  have hD := deg_sum_erase_total G Y
  rw [hY] at ha hD
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, hY, smul_eq_mul]
  generalize ∑ v ∈ Y, ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card = A at ha ⊢
  generalize ∑ u ∈ Y, (Z.filter (G.Adj u)).card = a at ha ⊢
  generalize ∑ v ∈ Y, ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card = B at hD ⊢
  generalize ∑ u ∈ Y, (Y.filter (G.Adj u)).card = D at hD ⊢
  have hA : A = (m + 1) * a := by nlinarith
  have hB : B = m * D := by nlinarith
  subst hA hB
  apply le_of_eq
  ring

private lemma avg_descend {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Z : Finset V) (y : ℕ) (hy : 1 ≤ y) : ∀ d, d + y ≤ X.card →
    ∃ Y ⊆ X, Y.card = X.card - d ∧
      (2 * y * (X.card - d - 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)) ≤
      (X.card - d) * (X.card - d - 1) * (2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
        y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨X, subset_refl _, by simp, ?_⟩
    simp only [Nat.sub_zero]
    exact le_of_eq (by ring)
  | succ d ih =>
    intro hd
    obtain ⟨Y, hYX, hY, hb⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, X.card - d = m + 2 := ⟨X.card - d - 2, by omega⟩
    obtain ⟨v, hv, hstep⟩ := avg_step G Z Y y m (by rw [hY, hm])
    refine ⟨Y.erase v, (Finset.erase_subset v Y).trans hYX, by
      rw [Finset.card_erase_of_mem hv, hY]; omega, ?_⟩
    have e1 : X.card - d - 1 = m + 1 := by omega
    have e2 : X.card - (d + 1) = m + 1 := by omega
    have e3 : X.card - (d + 1) - 1 = m := by omega
    rw [e1, hm] at hb
    rw [e3, e2]
    set P' := 2 * y * m * ∑ u ∈ Y.erase v, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ Y.erase v, ((Y.erase v).filter (G.Adj u)).card
    set P := 2 * y * (m + 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card
    set Q := 2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
      y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card
    set N := X.card * (X.card - 1)
    have hmul : (m + 2) * (P' * N) ≤ (m + 2) * ((m + 1) * m * Q) := by
      calc (m + 2) * (P' * N) = ((m + 2) * P') * N := by ring
        _ ≤ (m * P) * N := Nat.mul_le_mul_right _ hstep
        _ = m * (P * N) := by ring
        _ ≤ m * ((m + 2) * (m + 1) * Q) := Nat.mul_le_mul_left _ hb
        _ = (m + 2) * ((m + 1) * m * Q) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma avg_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Z : Finset V) (y : ℕ) (hy : 1 ≤ y) (hyx : y ≤ X.card) :
    ∃ Y ⊆ X, Y.card = y ∧
      (2 * ∑ u ∈ Y, (Z.filter (G.Adj u)).card + ∑ u ∈ Y, (Y.filter (G.Adj u)).card) *
          (X.card * (X.card - 1)) ≤
        2 * y * (X.card - 1) * ∑ u ∈ X, (Z.filter (G.Adj u)).card +
          y * (y - 1) * ∑ u ∈ X, (X.filter (G.Adj u)).card := by
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · have hy1 : y = 1 := by omega
    subst hy1
    have hne : X.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨u, hu, hle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun u => X.card * (Z.filter (G.Adj u)).card)
      (g := fun _ => ∑ w ∈ X, (Z.filter (G.Adj w)).card)
      (by rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul])
    refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, by simp, ?_⟩
    simp only [Finset.sum_singleton, Nat.sub_self, mul_zero, zero_mul, add_zero]
    have h0 : (({u} : Finset V).filter (G.Adj u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [Finset.mem_singleton] at hw; subst hw; exact G.loopless.irrefl _
    rw [h0, add_zero]
    calc 2 * (Z.filter (G.Adj u)).card * (X.card * (X.card - 1))
        = 2 * (X.card - 1) * (X.card * (Z.filter (G.Adj u)).card) := by ring
      _ ≤ 2 * (X.card - 1) * ∑ w ∈ X, (Z.filter (G.Adj w)).card := Nat.mul_le_mul_left _ hle
      _ = 2 * 1 * (X.card - 1) * ∑ w ∈ X, (Z.filter (G.Adj w)).card := by ring
  · obtain ⟨Y, hYX, hY, hb⟩ := avg_descend G X Z y hy (X.card - y) (by omega)
    have e1 : X.card - (X.card - y) = y := by omega
    rw [e1] at hY hb
    refine ⟨Y, hYX, hY, ?_⟩
    have hyy : 0 < y * (y - 1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hyy
    calc y * (y - 1) * ((2 * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
          ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)))
        = (2 * y * (y - 1) * ∑ u ∈ Y, (Z.filter (G.Adj u)).card +
          y * (y - 1) * ∑ u ∈ Y, (Y.filter (G.Adj u)).card) * (X.card * (X.card - 1)) := by ring
      _ ≤ _ := hb

private lemma two_fifths_prod (n k s : ℕ) (hk : 2 * k ≤ n) (hsk : s ≤ k) (h5 : 2 * n ≤ 5 * s) :
    25 * ((k - s) * s) ≤ n ^ 2 := by
  have h1 : (2 : ℤ) * (k : ℤ) ≤ n := by exact_mod_cast hk
  have h2 : (s : ℤ) ≤ k := by exact_mod_cast hsk
  have h3 : 2 * (n : ℤ) ≤ 5 * s := by exact_mod_cast h5
  have h4 : 0 ≤ (5 * (s : ℤ) - 2 * n) * (10 * s - n) :=
    mul_nonneg (by linarith) (by linarith)
  have h5' : 25 * (((k : ℤ) - s) * s) ≤ (n : ℤ) ^ 2 := by nlinarith
  have : ((25 * ((k - s) * s) : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hsk]; exact h5'
  exact_mod_cast this

/- ## Section 2: Exact finite-`n` zero-loss fractional equivalence -/

private lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) (u w : V) (huw : u ≠ w) (t : ℝ)
    (ht_sign : t * ((∑ v : V, if G.Adj u v then y v else 0) -
      (∑ v : V, if G.Adj w v then y v else 0)) ≤ 0) :
    (∑ a : V, ∑ b : V, if G.Adj a b then
        (if a = u then y u + t else if a = w then y w - t else y a) *
        (if b = u then y u + t else if b = w then y w - t else y b) else 0) ≤
      ∑ a : V, ∑ b : V, if G.Adj a b then y a * y b else 0 := by
  let δ : V → ℝ := fun v => if v = u then t else if v = w then -t else 0
  have hy' : ∀ v, (if v = u then y u + t else if v = w then y w - t else y v) = y v + δ v := by
    intro v
    by_cases h1 : v = u
    · subst h1; simp [δ]
    · by_cases h2 : v = w
      · subst h2; simp [δ, h1, sub_eq_add_neg]
      · simp [δ, h1, h2]
  simp_rw [hy']
  have hexp : ∀ a b : V, (if G.Adj a b then (y a + δ a) * (y b + δ b) else 0) =
      (if G.Adj a b then y a * y b else 0) +
      (if G.Adj a b then δ a * y b else 0) +
      (if G.Adj a b then y a * δ b else 0) +
      (if G.Adj a b then δ a * δ b else 0) := by
    intro a b
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hlin1 : (∑ a : V, ∑ b : V, if G.Adj a b then δ a * y b else 0) =
      t * ((∑ v : V, if G.Adj u v then y v else 0) -
        (∑ v : V, if G.Adj w v then y v else 0)) := by
    have hstep : ∀ a : V, (∑ b : V, if G.Adj a b then δ a * y b else 0) =
        δ a * ∑ b : V, if G.Adj a b then y b else 0 := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    simp_rw [hstep]
    have hsplit : ∑ a : V, δ a * (∑ b : V, if G.Adj a b then y b else 0) =
        t * (∑ b : V, if G.Adj u b then y b else 0) +
        (-t) * (∑ b : V, if G.Adj w b then y b else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hw_mem : w ∈ (univ : Finset V).erase u :=
        Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
      rw [← Finset.add_sum_erase _ _ hw_mem]
      have hrest : ∑ x ∈ ((univ : Finset V).erase u).erase w,
          δ x * (∑ b : V, if G.Adj x b then y b else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        simp [δ, hxu, hxw]
      rw [hrest, add_zero]
      simp [δ, huw.symm]
    rw [hsplit]; ring
  have hlin2 : (∑ a : V, ∑ b : V, if G.Adj a b then y a * δ b else 0) =
      ∑ a : V, ∑ b : V, if G.Adj a b then δ a * y b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [G.adj_comm, mul_comm]
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then δ a * δ b else 0) ≤ 0 := by
    have hinner : ∀ a : V, (∑ b : V, if G.Adj a b then δ a * δ b else 0) =
        (if G.Adj a u then δ a * t else 0) + (if G.Adj a w then δ a * (-t) else 0) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hw_mem : w ∈ (univ : Finset V).erase u :=
        Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
      rw [← Finset.add_sum_erase _ _ hw_mem]
      have hrest : ∑ b ∈ ((univ : Finset V).erase u).erase w,
          (if G.Adj a b then δ a * δ b else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
        have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
        simp [δ, hbu, hbw]
      rw [hrest, add_zero]
      simp [δ, huw.symm]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hw_mem : w ∈ (univ : Finset V).erase u :=
      Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
    rw [← Finset.add_sum_erase _ _ hw_mem]
    have hrest : ∑ a ∈ ((univ : Finset V).erase u).erase w,
        ((if G.Adj a u then δ a * t else 0) + (if G.Adj a w then δ a * (-t) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have haw : a ≠ w := (Finset.mem_erase.mp ha).1
      have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
      simp [δ, hau, haw]
    rw [hrest, add_zero]
    have hnuu : ¬ G.Adj u u := G.loopless.irrefl u
    have hnww : ¬ G.Adj w w := G.loopless.irrefl w
    simp only [hnuu, hnww, ↓reduceIte, zero_add, add_zero, δ, huw.symm, G.adj_comm w u]
    split_ifs <;> nlinarith [sq_nonneg t]
  linarith [hlin1, hlin2, hquad, ht_sign]

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ m : ℕ, ∀ y : V → ℝ,
      ((univ : Finset V).filter (fun v => 0 < y v ∧ y v < 1)).card ≤ m →
      (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
      (∑ v : V, y v = (k : ℝ)) →
      ∃ S : Finset V, S.card = k ∧
        ((∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℝ) ≤
          ∑ a : V, ∑ b : V, if G.Adj a b then y a * y b else 0 := by
  intro m
  induction m with
  | zero =>
    intro y hm hy hsum
    have hempty : (univ : Finset V).filter (fun v => 0 < y v ∧ y v < 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    have h01 : ∀ v : V, y v = 0 ∨ y v = 1 := by
      intro v
      have hnot : ¬ (0 < y v ∧ y v < 1) := by
        intro hv
        have : v ∈ (univ : Finset V).filter (fun v => 0 < y v ∧ y v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hempty] at this
        exact Finset.notMem_empty v this
      obtain ⟨h0, h1⟩ := hy v
      rcases eq_or_lt_of_le h0 with h0' | h0'
      · exact Or.inl h0'.symm
      · rcases eq_or_lt_of_le h1 with h1' | h1'
        · exact Or.inr h1'
        · exact False.elim (hnot ⟨h0', h1'⟩)
    let S : Finset V := (univ : Finset V).filter (fun v => y v = 1)
    have hScard : (S.card : ℝ) = ∑ v : V, y v := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases h01 v with hv | hv <;> simp [hv]
    have hSk : S.card = k := by
      have : (S.card : ℝ) = (k : ℝ) := hScard.trans hsum
      exact_mod_cast this
    refine ⟨S, hSk, le_of_eq ?_⟩
    have hcast : ((∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℝ) =
        ∑ a : V, ∑ b : V, if G.Adj a b then y a * y b else 0 := by
      rw [Nat.cast_sum]
      have hleft : (∑ u ∈ S, ((S.filter (G.Adj u)).card : ℝ)) =
          ∑ a : V, if y a = 1 then ∑ b : V, if G.Adj a b ∧ y b = 1 then (1 : ℝ) else 0 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h1 : y b = 1 <;> by_cases h2 : G.Adj a b <;> simp [h1, h2]
      rw [hleft]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases h01 a with ha0 | ha1
      · simp [ha0]
      · simp only [ha1, ↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases h01 b with hb | hb <;> by_cases hab : G.Adj a b <;> simp [hb, hab]
    exact hcast
  | succ m ih =>
    intro y hm hy hsum
    let F : Finset V := (univ : Finset V).filter (fun v => 0 < y v ∧ y v < 1)
    by_cases hFle : F.card ≤ m
    · exact ih y hFle hy hsum
    · have hFpos : 0 < F.card := by omega
      obtain ⟨u, huF⟩ := Finset.card_pos.mp hFpos
      have hu : 0 < y u ∧ y u < 1 := (Finset.mem_filter.mp huF).2
      have hsecond : ∃ w ∈ F, w ≠ u := by
        by_contra hno
        push Not at hno
        have hrest01 : ∀ v ∈ (univ : Finset V).erase u, y v = 0 ∨ y v = 1 := by
          intro v hv
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          have hvF : v ∉ F := fun h => hvu (hno v h)
          have hnot : ¬ (0 < y v ∧ y v < 1) := fun h =>
            hvF (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          obtain ⟨h0, h1⟩ := hy v
          rcases eq_or_lt_of_le h0 with h0' | h0'
          · exact Or.inl h0'.symm
          · rcases eq_or_lt_of_le h1 with h1' | h1'
            · exact Or.inr h1'
            · exact False.elim (hnot ⟨h0', h1'⟩)
        let r : ℕ := (((univ : Finset V).erase u).filter (fun v => y v = 1)).card
        have hr_eq : (r : ℝ) = ∑ v ∈ (univ : Finset V).erase u, y v := by
          dsimp only [r]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rcases hrest01 v hv with hv' | hv' <;> simp [hv']
        have hsum_split : y u + (r : ℝ) = (k : ℝ) := by
          rw [hr_eq, Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          exact hsum
        have hrk : r < k := by
          have : (r : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast this
        have hge1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show r + 1 ≤ k by omega)
        linarith
      obtain ⟨w, hwF, hwu⟩ := hsecond
      have huw : u ≠ w := hwu.symm
      have hw : 0 < y w ∧ y w < 1 := (Finset.mem_filter.mp hwF).2
      let du : ℝ := ∑ v : V, if G.Adj u v then y v else 0
      let dw : ℝ := ∑ v : V, if G.Adj w v then y v else 0
      let t : ℝ := if du ≤ dw then min (1 - y u) (y w) else max (-y u) (y w - 1)
      let y' : V → ℝ := fun v => if v = u then y u + t else if v = w then y w - t else y v
      have ht_sign : t * (du - dw) ≤ 0 := by
        dsimp only [t]
        split_ifs with hduw
        · have htpos : 0 ≤ min (1 - y u) (y w) := le_min (by linarith) (by linarith)
          nlinarith
        · have htneg : max (-y u) (y w - 1) ≤ 0 := max_le (by linarith) (by linarith)
          nlinarith
      have hy'_bounds : ∀ v, 0 ≤ y' v ∧ y' v ≤ 1 := by
        intro v
        dsimp only [y']
        by_cases h1 : v = u
        · rw [if_pos h1]
          dsimp only [t]
          split_ifs
          · constructor
            · have : 0 ≤ min (1 - y u) (y w) := le_min (by linarith) (by linarith)
              linarith
            · have : min (1 - y u) (y w) ≤ 1 - y u := min_le_left _ _
              linarith
          · constructor
            · have : -y u ≤ max (-y u) (y w - 1) := le_max_left _ _
              linarith
            · have : max (-y u) (y w - 1) ≤ 0 := max_le (by linarith) (by linarith)
              linarith
        · by_cases h2 : v = w
          · rw [if_neg h1, if_pos h2]
            dsimp only [t]
            split_ifs
            · constructor
              · have : min (1 - y u) (y w) ≤ y w := min_le_right _ _
                linarith
              · have : 0 ≤ min (1 - y u) (y w) := le_min (by linarith) (by linarith)
                linarith
            · constructor
              · have : max (-y u) (y w - 1) ≤ 0 := max_le (by linarith) (by linarith)
                linarith
              · have : y w - 1 ≤ max (-y u) (y w - 1) := le_max_right _ _
                linarith
          · rw [if_neg h1, if_neg h2]
            exact hy v
      have hy'_sum : ∑ v : V, y' v = (k : ℝ) := by
        have hdiff : ∑ v : V, y' v = ∑ v : V, y v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ y (Finset.mem_univ u)]
          have hw_mem : w ∈ (univ : Finset V).erase u :=
            Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
          rw [← Finset.add_sum_erase _ _ hw_mem, ← Finset.add_sum_erase _ y hw_mem]
          have hrest : ∑ v ∈ ((univ : Finset V).erase u).erase w, y' v =
              ∑ v ∈ ((univ : Finset V).erase u).erase w, y v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
            have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
            simp [y', hvu, hvw]
          rw [hrest]
          simp only [y', ↓reduceIte, huw.symm]
          ring
        exact hdiff.trans hsum
      have hF'_ssub : (univ : Finset V).filter (fun v => 0 < y' v ∧ y' v < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases h1 : v = u
          · subst h1; exact huF
          · by_cases h2 : v = w
            · subst h2; exact hwF
            · simp only [y', h1, h2, ↓reduceIte] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        · intro heq
          have hu' : 0 < y' u ∧ y' u < 1 := by
            have : u ∈ (univ : Finset V).filter (fun v => 0 < y' v ∧ y' v < 1) := by
              rw [heq]; exact huF
            exact (Finset.mem_filter.mp this).2
          have hw' : 0 < y' w ∧ y' w < 1 := by
            have : w ∈ (univ : Finset V).filter (fun v => 0 < y' v ∧ y' v < 1) := by
              rw [heq]; exact hwF
            exact (Finset.mem_filter.mp this).2
          simp only [y', ↓reduceIte, huw.symm] at hu' hw'
          dsimp only [t] at hu' hw'
          split_ifs at hu' hw'
          · rcases min_cases (1 - y u) (y w) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
          · rcases max_cases (-y u) (y w - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
      have hF'_card : ((univ : Finset V).filter (fun v => 0 < y' v ∧ y' v < 1)).card ≤ m := by
        have hlt := Finset.card_lt_card hF'_ssub
        change F.card ≤ m + 1 at hm
        omega
      obtain ⟨S, hSk, hSQ⟩ := ih y' hF'_card hy'_bounds hy'_sum
      have hQle := quad_shift_le G y u w huw t ht_sign
      exact ⟨S, hSk, hSQ.trans hQle⟩

/-- Exact finite-`n` zero-loss fractional equivalence: any fractional weighting `x : V → ℝ` with
`0 ≤ x v ≤ 1`, total mass at least `⌊n / 2⌋`, and quadratic form `25 * ∑_{u ~ v} x u * x v ≤ n ^ 2`
rounds without loss to an integral sparse half `V'`. -/
lemma fractional_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∀ v, x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v : V, x v)
    (hquad : 25 * ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  set k := Fintype.card V / 2 with hk_def
  by_cases hk0 : k = 0
  · refine sparse_of_finset G ∅ (by simp; omega) (by simp)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : 0 < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / ∑ v : V, x v
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_bounds : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v
      exact ⟨mul_nonneg hc_pos.le (hx0 v),
        (mul_le_mul_of_nonneg_left (hx1 v) hc_pos.le).trans (by linarith)⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp only [y]
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hS_pos.ne'
    have hQy_le : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      have hfactor : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) =
          c ^ 2 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [y]
        split_ifs <;> ring
      rw [hfactor]
      have hQnn : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          split_ifs
          · exact mul_nonneg (hx0 u) (hx0 v)
          · exact le_rfl
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      nlinarith
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k (Fintype.card V) y
      (Finset.card_le_univ _) hy_bounds hy_sum
    refine sparse_of_finset G S hSk ?_
    have hR : ((25 * ∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℝ) ≤
        ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      linarith [hSQ, hQy_le, hquad]
    exact_mod_cast hR

/- ## Section 3: Small graphs (`n < 12`) -/

private lemma exists_indep_two_of_ge_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra h
  push Not at h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  have hcl : G.IsNClique 3 T := by
    refine ⟨?_, hTcard⟩
    intro a ha b hb hab
    exact h a (hTS ha) b (hTS hb) hab
  exact hcf T hcl

private lemma exists_indep_three_of_ge_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (S : Finset V) (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hcard : N.card + M.card = S.card - 1 := by
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
    have hunion : N ∪ M = S.erase v := by
      ext u
      simp only [N, M, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
  rcases le_or_gt 3 N.card with hN3 | hN3
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hIcard, ?_⟩
    intro u hu w hw huw
    have hvu := (Finset.mem_filter.mp (hIN hu)).2
    have hvw := (Finset.mem_filter.mp (hIN hw)).2
    exact hcf {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩)
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨a, haM, b, hbM, hab, hnab⟩ := exists_indep_two_of_ge_three G hcf M hM3
    have ha_er := (Finset.mem_filter.mp haM).1
    have hb_er := (Finset.mem_filter.mp hbM).1
    have hna : ¬ G.Adj v a := (Finset.mem_filter.mp haM).2
    have hnb : ¬ G.Adj v b := (Finset.mem_filter.mp hbM).2
    have hva : v ≠ a := (Finset.mem_erase.mp ha_er).1.symm
    have hvb : v ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    refine ⟨{v, a, b}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv
      · exact Finset.mem_of_mem_erase ha_er
      · exact Finset.mem_of_mem_erase hb_er
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab]
      · simp [hva, hvb]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact hna hxy
      · exact hnb hxy
      · exact hna hxy.symm
      · exact G.loopless.irrefl _ hxy
      · exact hnab hxy
      · exact hnb hxy.symm
      · exact hnab hxy.symm
      · exact G.loopless.irrefl _ hxy

private lemma exists_indep_four_of_ge_ten {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hn : 10 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 4 ∧ ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
  obtain ⟨v, -⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; omega : 0 < (univ : Finset V).card)
  let N := ((univ : Finset V).erase v).filter (G.Adj v)
  let M := ((univ : Finset V).erase v).filter (fun u => ¬ G.Adj v u)
  have hcard : N.card + M.card = Fintype.card V - 1 := by
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
    have hunion : N ∪ M = (univ : Finset V).erase v := by
      ext u
      simp only [N, M, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rcases le_or_gt 4 N.card with hN4 | hN4
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIcard, ?_⟩
    intro u hu w hw huw
    have hvu := (Finset.mem_filter.mp (hIN hu)).2
    have hvw := (Finset.mem_filter.mp (hIN hw)).2
    exact hcf {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩)
  · have hM6 : 6 ≤ M.card := by omega
    obtain ⟨I0, hI0M, hI0card, hI0ind⟩ := exists_indep_three_of_ge_six G hcf M hM6
    have hv_not : v ∉ I0 := fun hvI => (Finset.mem_erase.mp (Finset.mem_filter.mp (hI0M hvI)).1).1 rfl
    refine ⟨insert v I0, by rw [Finset.card_insert_of_notMem hv_not, hI0card], ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx0 <;> rcases Finset.mem_insert.mp hy with rfl | hy0
    · exact G.loopless.irrefl _ hxy
    · exact (Finset.mem_filter.mp (hI0M hy0)).2 hxy
    · exact (Finset.mem_filter.mp (hI0M hx0)).2 hxy.symm
    · exact hI0ind x hx0 y hy0 hxy

private lemma sparse_of_indep_plus_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (I : Finset V) (s : ℕ)
    (hs3 : 3 ≤ s) (hIcard : I.card = s) (hIind : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hk : s + 1 = Fintype.card V / 2)
    (h50 : 50 * (s - 2) ≤ Fintype.card V ^ 2)
    (hcomp : Fintype.card V / 2 ≤ Fintype.card V - s) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let X := (univ : Finset V) \ I
  by_cases hex : ∃ x ∈ X, (I.filter (G.Adj x)).card ≤ s - 2
  · obtain ⟨x, hxX, hxd⟩ := hex
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hxX).2
    have hdisj : Disjoint I {x} := Finset.disjoint_singleton_right.mpr hxI
    have hcard : (I ∪ {x}).card = Fintype.card V / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hIcard, Finset.card_singleton]; omega
    refine sparse_of_finset G (I ∪ {x}) hcard ?_
    rw [D_union G I {x} hdisj hIind]
    have h0 : (({x} : Finset V).filter (G.Adj x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [Finset.mem_singleton] at hw; subst hw; exact G.loopless.irrefl _
    simp only [Finset.sum_singleton, h0, zero_add]
    omega
  · push Not at hex
    have hXind : ∀ u ∈ X, ∀ w ∈ X, ¬ G.Adj u w := by
      intro u hu w hw huw
      have hdu : s - 1 ≤ (I.filter (G.Adj u)).card := by have := hex u hu; omega
      have hdw : s - 1 ≤ (I.filter (G.Adj w)).card := by have := hex w hw; omega
      have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj w)) := by
        rw [Finset.disjoint_left]
        intro t htu htw
        exact hcf {u, w, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huw, (Finset.mem_filter.mp htu).2, (Finset.mem_filter.mp htw).2⟩)
      have hsub : I.filter (G.Adj u) ∪ I.filter (G.Adj w) ⊆ I :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hIcard] at hc
      omega
    have hXcard : Fintype.card V / 2 ≤ X.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hIcard]
      exact hcomp
    exact sparse_of_indep_ge_half G X hXind hXcard

lemma small_n_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : Fintype.card V < 12) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h1 : Fintype.card V ≤ 1
  · exact sparse_of_finset G ∅ (by simp; omega) (by simp)
  · by_cases h3 : Fintype.card V ≤ 3
    · obtain ⟨v, -⟩ := Finset.card_pos.mp
        (by rw [Finset.card_univ]; omega : 0 < (univ : Finset V).card)
      refine sparse_of_indep_ge_half G {v} ?_ (by simp; omega)
      intro u hu w hw huv
      rw [Finset.mem_singleton] at hu hw; subst hu hw
      exact G.loopless.irrefl _ huv
    · by_cases h5 : Fintype.card V ≤ 5
      · obtain ⟨a, -, b, -, hab, hnab⟩ := exists_indep_two_of_ge_three G hcf univ
          (by rw [Finset.card_univ]; omega)
        refine sparse_of_indep_ge_half G {a, b} ?_ ?_
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact G.loopless.irrefl _ hxy
          · exact hnab hxy
          · exact hnab hxy.symm
          · exact G.loopless.irrefl _ hxy
        · rw [Finset.card_pair hab]; omega
      · by_cases h7 : Fintype.card V ≤ 7
        · obtain ⟨I, -, hIcard, hIind⟩ := exists_indep_three_of_ge_six G hcf univ
            (by rw [Finset.card_univ]; omega)
          exact sparse_of_indep_ge_half G I hIind (by omega)
        · by_cases h9 : Fintype.card V ≤ 9
          · obtain ⟨I, -, hIcard, hIind⟩ := exists_indep_three_of_ge_six G hcf univ
              (by rw [Finset.card_univ]; omega)
            exact sparse_of_indep_plus_one G hcf I 3 (by omega) hIcard hIind (by omega)
              (by nlinarith) (by omega)
          · obtain ⟨I, hIcard, hIind⟩ := exists_indep_four_of_ge_ten G hcf (by omega)
            exact sparse_of_indep_plus_one G hcf I 4 (by omega) hIcard hIind (by omega)
              (by nlinarith) (by omega)

/- ## Section 4: Cauchy-Schwarz density floor (`934 n ^ 2 < 10000 e`) -/

lemma density_floor_of_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard) :
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard := by
  set n := Fintype.card V with hn_def
  set e := G.edgeSet.ncard with he_def
  set D := ∑ v : V, (G.neighborSet v).ncard ^ 2 with hD_def
  have hsum_deg : ∑ v : V, (G.neighborSet v).ncard = 2 * e := by
    have h1 := deg_sum_univ G
    have h2 : ∑ v : V, (G.neighborSet v).ncard =
        ∑ v ∈ (univ : Finset V), ((univ : Finset V).filter (G.Adj v)).card :=
      Finset.sum_congr rfl fun v _ => ncard_neighborSet_eq_card_filter G v
    rw [h2, h1]
  have hcs_int : 4 * (e : ℤ) ^ 2 ≤ (n : ℤ) * (D : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ ∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hexp : (∑ u : V, ∑ v : V,
        (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
        2 * (n : ℤ) * (D : ℤ) - 2 * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) ^ 2 := by
      have hinner : ∀ u : V,
          (∑ v : V, (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
          (n : ℤ) * ((G.neighborSet u).ncard : ℤ) ^ 2 -
            2 * ((G.neighborSet u).ncard : ℤ) * (∑ v : V, ((G.neighborSet v).ncard : ℤ)) +
            (D : ℤ) := by
        intro u
        have hsub : ∀ v : V,
            (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 =
            ((G.neighborSet u).ncard : ℤ) ^ 2 -
              2 * ((G.neighborSet u).ncard : ℤ) * ((G.neighborSet v).ncard : ℤ) +
              ((G.neighborSet v).ncard : ℤ) ^ 2 := fun v => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.mul_sum]
        have hDcast : (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) = (D : ℤ) := by
          dsimp only [D]; push_cast; rfl
        rw [hDcast, nsmul_eq_mul]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ← Finset.mul_sum, ← Finset.sum_mul]
      have hDcast : (∑ u : V, ((G.neighborSet u).ncard : ℤ) ^ 2) = (D : ℤ) := by
        dsimp only [D]; push_cast; rfl
      rw [hDcast, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [n]
      ring
    have hScast : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (e : ℤ) := by
      exact_mod_cast hsum_deg
    rw [hexp, hScast] at hnonneg
    linarith
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0] at hmom
    simp at hmom
  have hquad_int : 44960 * (e : ℤ) ^ 2 + 931 * (n : ℤ) ^ 4 < 14163 * (n : ℤ) ^ 2 * (e : ℤ) := by
    have hmom_int : 11240 * (D : ℤ) + 931 * (n : ℤ) ^ 3 < 14163 * (n : ℤ) * (e : ℤ) := by
      exact_mod_cast hmom
    have hmul := mul_lt_mul_of_pos_left hmom_int (by exact_mod_cast hn_pos : (0 : ℤ) < n)
    nlinarith [hcs_int, hmul]
  by_contra hle
  push Not at hle
  have hle_int : 10000 * (e : ℤ) ≤ 934 * (n : ℤ) ^ 2 := by exact_mod_cast hle
  have hid : 100000000 * (44960 * (e : ℤ) ^ 2 + 931 * (n : ℤ) ^ 4 - 14163 * (n : ℤ) ^ 2 * (e : ℤ)) =
      (934 * (n : ℤ) ^ 2 - 10000 * (e : ℤ)) *
        (141630000 * (n : ℤ) ^ 2 - 44960 * (934 * (n : ℤ) ^ 2 + 10000 * (e : ℤ))) +
      38705760 * (n : ℤ) ^ 4 := by ring
  have hfac1 : 0 ≤ 934 * (n : ℤ) ^ 2 - 10000 * (e : ℤ) := by linarith
  have hfac2 : 0 ≤ 141630000 * (n : ℤ) ^ 2 - 44960 * (934 * (n : ℤ) ^ 2 + 10000 * (e : ℤ)) := by
    nlinarith [sq_nonneg (n : ℤ)]
  have hprod := mul_nonneg hfac1 hfac2
  have hn4 : 0 ≤ (n : ℤ) ^ 4 := by positivity
  linarith

/- ## Section 5: Large independent set (`α(G) ≥ 5 n / 12`) -/

private lemma hys_bound_int (n y s : ℤ) (hs0 : 0 ≤ s) (h12 : 5 * n ≤ 12 * s)
    (h2ys : 2 * (y + s) ≤ n) :
    144 * y * s ≤ 5 * n ^ 2 := by
  have hA : 0 ≤ 12 * s - 5 * n := by linarith
  have hB : 0 ≤ 12 * s - n := by linarith
  have hprod : 0 ≤ (12 * s - 5 * n) * (12 * s - n) := mul_nonneg hA hB
  have hys2 : 2 * y * s ≤ (n - 2 * s) * s := by nlinarith
  nlinarith

private lemma five_twelfths_int (n y z s p m e aIP D1 D2 : ℤ)
    (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hm0 : 0 < m)
    (hn12 : 12 ≤ n) (hy12 : 12 * y ≤ n) (h12 : 5 * n ≤ 12 * s)
    (h2ys : 2 * (y + s) ≤ n) (h2pz : n ≤ 2 * p + 2 * z + 1) (hyzm : y + z ≤ m)
    (he : 5 * e ≤ n ^ 2) (haIP : p * (s + 1) ≤ 2 * aIP)
    (hD1 : D1 * m ≤ y * m * s + y ^ 3)
    (hcombo : (z * D1 + y * D2) * m + y * z * (2 * aIP) ≤ y * z * (2 * e))
    (h1 : n ^ 2 < 25 * D1) (h2 : n ^ 2 < 25 * D2) : False := by
  have hcand1_fail : (n ^ 2 - 25 * y * s) * m < 25 * y ^ 3 := by
    have hm1 : n ^ 2 * m < 25 * D1 * m := mul_lt_mul_of_pos_right h1 hm0
    have hid : (n ^ 2 - 25 * y * s) * m = n ^ 2 * m - 25 * (y * m * s) := by ring
    have hassoc : 25 * D1 * m = 25 * (D1 * m) := by ring
    linarith only [hm1, hid, hassoc, hD1]
  have hys : 144 * y * s ≤ 5 * n ^ 2 := hys_bound_int n y s hs0 h12 h2ys
  have hgap : 19 * n ^ 2 ≤ 144 * (n ^ 2 - 25 * y * s) := by linarith only [hys]
  have hzy : 19 * z < 6 * y := by
    have hmy : (n ^ 2 - 25 * y * s) * (m - y) < y * (25 * y * (y + s) - n ^ 2) := by
      have hid : (n ^ 2 - 25 * y * s) * (m - y) - y * (25 * y * (y + s) - n ^ 2) =
          (n ^ 2 - 25 * y * s) * m - 25 * y ^ 3 := by ring
      linarith only [hcand1_fail, hid]
    have hnonneg : 0 ≤ n ^ 2 - 25 * y * s := by linarith only [hgap, sq_nonneg n]
    have hstep1 : (n ^ 2 - 25 * y * s) * z < y * (25 * y * (y + s) - n ^ 2) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hyzm]) hnonneg) hmy
    have hstep2 : 24 * (25 * y * (y + s) - n ^ 2) ≤ n ^ 2 := by
      have hmul : (12 * y) * (2 * (y + s)) ≤ n * n :=
        mul_le_mul hy12 h2ys (by linarith only [hy1, hs0]) (by linarith only [hn12])
      have hid1 : (12 * y) * (2 * (y + s)) = 24 * (y * (y + s)) := by ring
      have hid2 : n * n = n ^ 2 := by ring
      linarith only [hmul, hid1, hid2]
    have hstep3 : n ^ 2 * (19 * z) < n ^ 2 * (6 * y) := by
      have hL : 19 * n ^ 2 * z ≤ 144 * (n ^ 2 - 25 * y * s) * z :=
        mul_le_mul_of_nonneg_right hgap (by linarith only [hz1])
      have hM : 144 * ((n ^ 2 - 25 * y * s) * z) < 144 * (y * (25 * y * (y + s) - n ^ 2)) :=
        mul_lt_mul_of_pos_left hstep1 (by norm_num)
      have hR : 24 * (y * (25 * y * (y + s) - n ^ 2)) ≤ y * n ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hstep2 (by linarith only [hy1])
        have hid : 24 * (y * (25 * y * (y + s) - n ^ 2)) =
            y * (24 * (25 * y * (y + s) - n ^ 2)) := by ring
        linarith only [h, hid]
      have hidL : 144 * (n ^ 2 - 25 * y * s) * z = 144 * ((n ^ 2 - 25 * y * s) * z) := by ring
      have hid1 : n ^ 2 * (19 * z) = 19 * n ^ 2 * z := by ring
      have hid2 : n ^ 2 * (6 * y) = 6 * (y * n ^ 2) := by ring
      linarith only [hL, hM, hR, hidL, hid1, hid2]
    exact lt_of_mul_lt_mul_left hstep3 (sq_nonneg n)
  have haIP_lb : 15 * n ^ 2 ≤ 76 * (2 * aIP) := by
    have h2p : 18 * n - 19 ≤ 19 * (2 * p) := by linarith only [hzy, hy12, h2pz]
    have hs1 : 5 * n + 12 ≤ 12 * (s + 1) := by linarith only [h12]
    have hprod : (18 * n - 19) * (5 * n + 12) ≤ (19 * (2 * p)) * (12 * (s + 1)) :=
      mul_le_mul h2p hs1 (by linarith only [hn12]) (by linarith only [hp0])
    have hidL : (18 * n - 19) * (5 * n + 12) = 90 * n ^ 2 + 121 * n - 228 := by ring
    have hidR : (19 * (2 * p)) * (12 * (s + 1)) = 456 * (p * (s + 1)) := by ring
    linarith only [hprod, hidL, hidR, haIP, hn12]
  have hLHS : (y + z) * m * n ^ 2 < 25 * ((z * D1 + y * D2) * m) := by
    have h1' : z * n ^ 2 < z * (25 * D1) := mul_lt_mul_of_pos_left h1 (by linarith only [hz1])
    have h2' : y * n ^ 2 < y * (25 * D2) := mul_lt_mul_of_pos_left h2 (by linarith only [hy1])
    have h3' : (y + z) * n ^ 2 < 25 * (z * D1 + y * D2) := by
      have hid1 : (y + z) * n ^ 2 = z * n ^ 2 + y * n ^ 2 := by ring
      have hid2 : 25 * (z * D1 + y * D2) = z * (25 * D1) + y * (25 * D2) := by ring
      linarith only [h1', h2', hid1, hid2]
    have h4' := mul_lt_mul_of_pos_right h3' hm0
    have hid1 : (y + z) * n ^ 2 * m = (y + z) * m * n ^ 2 := by ring
    have hid2 : 25 * (z * D1 + y * D2) * m = 25 * ((z * D1 + y * D2) * m) := by ring
    linarith only [h4', hid1, hid2]
  have hRHS : 76 * (25 * ((z * D1 + y * D2) * m)) ≤ 385 * y * z * n ^ 2 := by
    have hB : 25 * (2 * e) ≤ 10 * n ^ 2 := by linarith only [he]
    have hyz_nn : 0 ≤ y * z := mul_nonneg (by linarith only [hy1]) (by linarith only [hz1])
    have hC : 76 * (25 * (y * z * (2 * e))) ≤ 760 * (y * z * n ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hB hyz_nn
      have hid1 : 76 * (25 * (y * z * (2 * e))) = 76 * (y * z * (25 * (2 * e))) := by ring
      have hid2 : 760 * (y * z * n ^ 2) = 76 * (y * z * (10 * n ^ 2)) := by ring
      linarith only [h, hid1, hid2]
    have hD : 375 * (y * z * n ^ 2) ≤ 76 * (25 * (y * z * (2 * aIP))) := by
      have h := mul_le_mul_of_nonneg_left haIP_lb hyz_nn
      have hid1 : y * z * (15 * n ^ 2) = 15 * (y * z * n ^ 2) := by ring
      have hid2 : y * z * (76 * (2 * aIP)) = 76 * (y * z * (2 * aIP)) := by ring
      linarith only [h, hid1, hid2]
    have hidF : 385 * y * z * n ^ 2 = 385 * (y * z * n ^ 2) := by ring
    linarith only [hcombo, hC, hD, hidF]
  have hpoly : 385 * y * z ≤ 76 * ((y + z) * m) := by
    have h2 : 76 * (y + z) ^ 2 - 385 * y * z =
        (6 * y - 19 * z) * (12 * y - 4 * z) + 4 * y ^ 2 + 19 * (y * z) := by ring
    have h3 : 0 ≤ (6 * y - 19 * z) * (12 * y - 4 * z) :=
      mul_nonneg (by linarith only [hzy]) (by linarith only [hzy, hz1])
    have h4 : (y + z) ^ 2 ≤ (y + z) * m := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hyzm (by linarith only [hy1, hz1])
    have h5 : 0 ≤ y * z := mul_nonneg (by linarith only [hy1]) (by linarith only [hz1])
    linarith only [h2, h3, h4, h5, sq_nonneg y]
  have hpoly_n : 385 * y * z * n ^ 2 ≤ 76 * ((y + z) * m * n ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hpoly (sq_nonneg n)
    have hid1 : 76 * ((y + z) * m) * n ^ 2 = 76 * ((y + z) * m * n ^ 2) := by ring
    linarith only [h, hid1]
  linarith only [hLHS, hRHS, hpoly_n]

private lemma five_twelfths_endgame (n k s p m e aIP aIM aPM DM D1 D2 : ℕ)
    (hk1 : 2 * k ≤ n) (hk2 : n ≤ 2 * k + 1)
    (h12 : 5 * n ≤ 12 * s) (hsk : s + 1 ≤ k) (hpk : p + 1 ≤ k)
    (hm : m + s + p = n)
    (he : 5 * e < n ^ 2)
    (hdecomp : 2 * e = 2 * aIP + 2 * aIM + 2 * aPM + DM)
    (haIP : p * (s + 1) ≤ 2 * aIP)
    (haIM : 2 * aIM ≤ m * s)
    (hDM : DM ≤ m * (k - s - 1))
    (hD1 : D1 * (m * (m - 1)) ≤ 2 * (k - s) * (m - 1) * aIM + (k - s) * (k - s - 1) * DM)
    (hD2 : D2 * (m * (m - 1)) ≤ 2 * (k - p) * (m - 1) * aPM + (k - p) * (k - p - 1) * DM) :
    25 * D1 ≤ n ^ 2 ∨ 25 * D2 ≤ n ^ 2 := by
  set y := k - s with hy_def
  set z := k - p with hz_def
  have hy1 : 1 ≤ y := by omega
  have hz1 : 1 ≤ z := by omega
  have hyzm : y + z ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hy12 : 12 * y ≤ n := by omega
  have hn12 : 12 ≤ n := by omega
  have hD1_bound : D1 * m ≤ y * m * s + y ^ 3 := by
    have hstep1 : D1 * (m * (m - 1)) ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by
      calc D1 * (m * (m - 1))
          ≤ 2 * y * (m - 1) * aIM + y * (y - 1) * DM := hD1
        _ = y * (m - 1) * (2 * aIM) + y * (y - 1) * DM := by ring
        _ ≤ y * (m - 1) * (m * s) + y * (y - 1) * (m * (y - 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ haIM) (Nat.mul_le_mul_left _ hDM)
        _ = m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by ring
    have hstep2 : D1 * (m - 1) ≤ y * (m - 1) * s + y * (y - 1) ^ 2 := by
      have : m * (D1 * (m - 1)) ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hmy : m * (y - 1) ^ 2 ≤ (m - 1) * y ^ 2 := by
      have hm' : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      have hy' : (y : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) := by omega
      have : (m : ℤ) * ((y : ℤ) - 1) ^ 2 ≤ ((m : ℤ) - 1) * (y : ℤ) ^ 2 := by
        have h1 : 0 ≤ (y : ℤ) * ((m : ℤ) - y) := mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (m : ℤ) * ((y : ℤ) - 1) := mul_nonneg (by omega) (by omega)
        nlinarith
      rw [hm', hy'] at this
      exact_mod_cast this
    have hstep3 : (m - 1) * (D1 * m) ≤ (m - 1) * (y * m * s + y ^ 3) := by
      calc (m - 1) * (D1 * m) = m * (D1 * (m - 1)) := by ring
        _ ≤ m * (y * (m - 1) * s + y * (y - 1) ^ 2) := Nat.mul_le_mul_left _ hstep2
        _ = (m - 1) * (y * m * s) + y * (m * (y - 1) ^ 2) := by ring
        _ ≤ (m - 1) * (y * m * s) + y * ((m - 1) * y ^ 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hmy) _
        _ = (m - 1) * (y * m * s + y ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hstep3 (by omega)
  have hcombo : (z * D1 + y * D2) * m + y * z * (2 * aIP) ≤ y * z * (2 * e) := by
    have hyz_sub : y - 1 + (z - 1) ≤ m - 1 := by omega
    have hsum : (m - 1) * ((z * D1 + y * D2) * m) ≤
        (m - 1) * (y * z * (2 * aIM + 2 * aPM + DM)) := by
      calc (m - 1) * ((z * D1 + y * D2) * m)
          = z * (D1 * (m * (m - 1))) + y * (D2 * (m * (m - 1))) := by ring
        _ ≤ z * (2 * y * (m - 1) * aIM + y * (y - 1) * DM) +
            y * (2 * z * (m - 1) * aPM + z * (z - 1) * DM) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hD1) (Nat.mul_le_mul_left _ hD2)
        _ = (m - 1) * (y * z * (2 * aIM + 2 * aPM)) + y * z * (y - 1 + (z - 1)) * DM := by ring
        _ ≤ (m - 1) * (y * z * (2 * aIM + 2 * aPM)) + y * z * (m - 1) * DM :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hyz_sub)) _
        _ = (m - 1) * (y * z * (2 * aIM + 2 * aPM + DM)) := by ring
    have hcancel := Nat.le_of_mul_le_mul_left hsum (by omega : 0 < m - 1)
    have hdec : y * z * (2 * e) = y * z * (2 * aIM + 2 * aPM + DM) + y * z * (2 * aIP) := by
      rw [hdecomp]; ring
    omega
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  exact five_twelfths_int n y z s p m e aIP D1 D2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast le_of_lt he) (by exact_mod_cast haIP) (by exact_mod_cast hD1_bound)
    (by exact_mod_cast hcombo) (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma indep_ge_five_twelfths {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (he : 5 * G.edgeSet.ncard < Fintype.card V ^ 2)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hIcard : 5 * Fintype.card V ≤ 12 * I.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  set s := I.card with hs
  rcases le_or_gt k s with hks | hks
  · exact sparse_of_indep_ge_half G I hI hks
  · set X := (univ : Finset V) \ I with hX
    set Xp := X.filter (fun u => s < 2 * (I.filter (G.Adj u)).card) with hXp
    set Xm := X.filter (fun u => 2 * (I.filter (G.Adj u)).card ≤ s) with hXm
    have hXp_ind : ∀ u ∈ Xp, ∀ w ∈ Xp, ¬ G.Adj u w := by
      intro u hu w hw huw
      have hu' := (Finset.mem_filter.mp hu).2
      have hw' := (Finset.mem_filter.mp hw).2
      have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj w)) := by
        rw [Finset.disjoint_left]
        intro t htu htw
        exact hcf {u, w, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huw, (Finset.mem_filter.mp htu).2, (Finset.mem_filter.mp htw).2⟩)
      have hsub : (I.filter (G.Adj u)) ∪ (I.filter (G.Adj w)) ⊆ I :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega
    rcases le_or_gt k Xp.card with hkp | hkp
    · exact sparse_of_indep_ge_half G Xp hXp_ind hkp
    · set p := Xp.card with hp
      set m := Xm.card with hm
      have hdisj_IX : Disjoint I X := Finset.disjoint_sdiff
      have hunion_IX : I ∪ X = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj_pm : Disjoint Xp Xm := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have a := (Finset.mem_filter.mp hu1).2
        have b := (Finset.mem_filter.mp hu2).2
        omega
      have hunion_pm : Xp ∪ Xm = X := by
        ext u
        simp only [Xp, Xm, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_ge s (2 * (I.filter (G.Adj u)).card) with hlt | hge
          · left; exact ⟨h, hlt⟩
          · right; exact ⟨h, hge⟩
      have hm_sum : m + s + p = n := by
        have h1 : I.card + X.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj_IX, hunion_IX, Finset.card_univ]
        have h2 : Xp.card + Xm.card = X.card := by
          rw [← Finset.card_union_of_disjoint hdisj_pm, hunion_pm]
        omega
      by_cases hdeg : ∃ w ∈ Xm, k - s ≤ (Xm.filter (G.Adj w)).card
      · obtain ⟨w, -, hw⟩ := hdeg
        obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hw
        have hYXm : Y ⊆ Xm := hYsub.trans (Finset.filter_subset _ _)
        have hYind : ∀ u ∈ Y, ∀ t ∈ Y, ¬ G.Adj u t := by
          intro u hu t ht hut
          have huw := (Finset.mem_filter.mp (hYsub hu)).2
          have htw := (Finset.mem_filter.mp (hYsub ht)).2
          exact hcf {w, u, t} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, htw, hut⟩)
        have hdisj_IY : Disjoint I Y :=
          Finset.disjoint_of_subset_right (hYXm.trans (Finset.filter_subset _ _)) hdisj_IX
        have hcard_IY : (I ∪ Y).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_IY, hYcard]; omega
        refine sparse_of_finset G (I ∪ Y) hcard_IY ?_
        rw [D_union G I Y hdisj_IY hI, D_indep G Y hYind, zero_add]
        have hsum : 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card ≤ (k - s) * s := by
          calc 2 * ∑ u ∈ Y, (I.filter (G.Adj u)).card
              = ∑ u ∈ Y, 2 * (I.filter (G.Adj u)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _u ∈ Y, s := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp (hYXm hu)).2
            _ = (k - s) * s := by rw [Finset.sum_const, hYcard, smul_eq_mul]
        have h25 := two_fifths_prod n k s (by omega) (by omega) (by omega)
        nlinarith
      · push Not at hdeg
        set aIP := ∑ u ∈ Xp, (I.filter (G.Adj u)).card
        set aIM := ∑ u ∈ Xm, (I.filter (G.Adj u)).card
        set aPM := ∑ u ∈ Xm, (Xp.filter (G.Adj u)).card
        set DM := ∑ u ∈ Xm, (Xm.filter (G.Adj u)).card
        have haIP : p * (s + 1) ≤ 2 * aIP := by
          calc p * (s + 1) = ∑ _u ∈ Xp, (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ Xp, 2 * (I.filter (G.Adj u)).card :=
                Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
            _ = 2 * aIP := by rw [Finset.mul_sum]
        have haIM : 2 * aIM ≤ m * s := by
          calc 2 * aIM = ∑ u ∈ Xm, 2 * (I.filter (G.Adj u)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _u ∈ Xm, s := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
            _ = m * s := by rw [Finset.sum_const, smul_eq_mul]
        have hDM : DM ≤ m * (k - s - 1) := by
          calc DM ≤ ∑ _u ∈ Xm, (k - s - 1) :=
                Finset.sum_le_sum fun u hu => by have := hdeg u hu; omega
            _ = m * (k - s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hdecomp : 2 * G.edgeSet.ncard = 2 * aIP + 2 * aIM + 2 * aPM + DM := by
          have h1 := deg_sum_univ G
          have h2 := D_union G I X hdisj_IX hI
          rw [hunion_IX] at h2
          have h3 := D_union G Xp Xm hdisj_pm hXp_ind
          rw [hunion_pm] at h3
          have h4 : ∑ u ∈ X, (I.filter (G.Adj u)).card = aIP + aIM := by
            rw [← hunion_pm, Finset.sum_union hdisj_pm]
          omega
        obtain ⟨Y1, hY1sub, hY1card, hY1⟩ := avg_two G Xm I (k - s) (by omega) (by omega)
        obtain ⟨Y2, hY2sub, hY2card, hY2⟩ := avg_two G Xm Xp (k - p) (by omega) (by omega)
        have hdisj_IY1 : Disjoint I Y1 :=
          Finset.disjoint_of_subset_right (hY1sub.trans (Finset.filter_subset _ _)) hdisj_IX
        have hdisj_XpY2 : Disjoint Xp Y2 := Finset.disjoint_of_subset_right hY2sub hdisj_pm
        have hcard1 : (I ∪ Y1).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_IY1, hY1card]; omega
        have hcard2 : (Xp ∪ Y2).card = k := by
          rw [Finset.card_union_of_disjoint hdisj_XpY2, hY2card]; omega
        set D1 := ∑ u ∈ I ∪ Y1, ((I ∪ Y1).filter (G.Adj u)).card
        set D2 := ∑ u ∈ Xp ∪ Y2, ((Xp ∪ Y2).filter (G.Adj u)).card
        have hD1_eq : D1 = 2 * ∑ u ∈ Y1, (I.filter (G.Adj u)).card +
            ∑ u ∈ Y1, (Y1.filter (G.Adj u)).card := by
          dsimp only [D1]; rw [D_union G I Y1 hdisj_IY1 hI]; ring
        have hD2_eq : D2 = 2 * ∑ u ∈ Y2, (Xp.filter (G.Adj u)).card +
            ∑ u ∈ Y2, (Y2.filter (G.Adj u)).card := by
          dsimp only [D2]; rw [D_union G Xp Y2 hdisj_XpY2 hXp_ind]; ring
        rw [← hD1_eq] at hY1
        rw [← hD2_eq] at hY2
        rcases five_twelfths_endgame n k s p m G.edgeSet.ncard aIP aIM aPM DM D1 D2
            (by omega) (by omega) hIcard (by omega) (by omega) hm_sum he hdecomp
            haIP haIM hDM hY1 hY2 with hfin | hfin
        · exact sparse_of_finset G (I ∪ Y1) hcard1 hfin
        · exact sparse_of_finset G (Xp ∪ Y2) hcard2 hfin

/- ## Section 6: Graphs homomorphic to `C_5` have a sparse half -/

lemma hom_C5_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Fin 5)
    (hc : ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V with hn
  set k := n / 2 with hk
  let P : Fin 5 → Finset V := fun i => (univ : Finset V).filter (fun v => c v = i)
  have hP_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hP_sum : ∑ i : Fin 5, (P i).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
      (t := (univ : Finset (Fin 5))) (f := c) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  have hP_ind : ∀ i : Fin 5, ∀ u ∈ P i ∪ P (i + 2), ∀ w ∈ P i ∪ P (i + 2), ¬ G.Adj u w := by
    intro i u hu w hw huw
    have hadj := hc u w huw
    have hu' : c u = i ∨ c u = i + 2 := by
      rcases Finset.mem_union.mp hu with h | h
      · left; exact (Finset.mem_filter.mp h).2
      · right; exact (Finset.mem_filter.mp h).2
    have hw' : c w = i ∨ c w = i + 2 := by
      rcases Finset.mem_union.mp hw with h | h
      · left; exact (Finset.mem_filter.mp h).2
      · right; exact (Finset.mem_filter.mp h).2
    rcases hu' with h1 | h1 <;> rcases hw' with h2 | h2 <;> rw [h1, h2] at hadj <;>
      (fin_cases i <;> simp at hadj)
  by_cases hbig : ∃ j : Fin 5, k ≤ (P j ∪ P (j + 2)).card
  · obtain ⟨j, hj⟩ := hbig
    exact sparse_of_indep_ge_half G (P j ∪ P (j + 2)) (hP_ind j) hj
  · push Not at hbig
    have hsum2 : ∑ i : Fin 5, ((P i).card + (P (i + 2)).card) = 2 * n := by
      rw [Finset.sum_add_distrib, hP_sum]
      have hshift : ∑ i : Fin 5, (P (i + 2)).card = ∑ i : Fin 5, (P i).card :=
        Fintype.sum_equiv (Equiv.addRight (2 : Fin 5)) _ _ fun _ => rfl
      rw [hshift, hP_sum]; ring
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin 5)))
      Finset.univ_nonempty (f := fun _ => 2 * n)
      (g := fun j => 5 * ((P j).card + (P (j + 2)).card))
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum, hsum2])
    have h5part : (P i).card + (P (i + 1)).card + (P (i + 2)).card + (P (i + 3)).card +
        (P (i + 4)).card = n := by
      have h5 : ∑ j : Fin 5, (P (i + j)).card = n := by
        have hshift : ∑ j : Fin 5, (P (i + j)).card = ∑ j : Fin 5, (P j).card :=
          Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
        rw [hshift, hP_sum]
      rw [Fin.sum_univ_five] at h5
      simpa [add_assoc] using h5
    have hcard_pair : ∀ j : Fin 5, (P j ∪ P (j + 2)).card = (P j).card + (P (j + 2)).card := by
      intro j
      exact Finset.card_union_of_disjoint (hP_disj j (j + 2) (by fin_cases j <;> decide))
    have hs_lt : (P i).card + (P (i + 2)).card < k := by rw [← hcard_pair i]; exact hbig i
    have h14_lt : (P (i + 1)).card + (P (i + 4)).card < k := by
      have h := hbig (i + 4)
      rw [hcard_pair] at h
      have e : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
      rw [e] at h; omega
    have h13_lt : (P (i + 1)).card + (P (i + 3)).card < k := by
      have h := hbig (i + 1)
      rw [hcard_pair] at h
      have e : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      rw [e] at h; omega
    set s := (P i).card + (P (i + 2)).card with hs_def
    rcases le_or_gt (P (i + 2)).card (P i).card with hle | hgt
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
        (show k - s ≤ (P (i + 3)).card by omega)
      have hdisj : Disjoint (P i ∪ P (i + 2)) S := by
        refine Finset.disjoint_of_subset_right hSsub ?_
        rw [Finset.disjoint_union_left]
        exact ⟨hP_disj i (i + 3) (by fin_cases i <;> decide),
               hP_disj (i + 2) (i + 3) (by fin_cases i <;> decide)⟩
      have hSind : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
        intro u hu w hw huw
        have hadj := hc u w huw
        rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp (hSsub hw)).2] at hadj
        fin_cases i <;> simp at hadj
      have hcardV : ((P i ∪ P (i + 2)) ∪ S).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_pair, hScard]; omega
      refine sparse_of_finset G ((P i ∪ P (i + 2)) ∪ S) hcardV ?_
      rw [D_union G (P i ∪ P (i + 2)) S hdisj (hP_ind i), D_indep G S hSind, zero_add]
      have hbound : ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card ≤
          (k - s) * (P (i + 2)).card := by
        calc ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card
            ≤ ∑ _u ∈ S, (P (i + 2)).card := by
              refine Finset.sum_le_sum fun u hu => Finset.card_le_card ?_
              intro w hw
              obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
              rcases Finset.mem_union.mp hwU with hwi | hwi2
              · exfalso
                have hadj := hc u w huw
                rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp hwi).2] at hadj
                fin_cases i <;> simp at hadj
              · exact hwi2
          _ = (k - s) * (P (i + 2)).card := by rw [Finset.sum_const, hScard, smul_eq_mul]
      have h25 := two_fifths_prod n k s (by omega) (by omega) hi
      have h2p : 2 * (P (i + 2)).card ≤ s := by omega
      have hmul : 2 * ((k - s) * (P (i + 2)).card) ≤ (k - s) * s := by
        calc 2 * ((k - s) * (P (i + 2)).card) = (k - s) * (2 * (P (i + 2)).card) := by ring
          _ ≤ (k - s) * s := Nat.mul_le_mul_left _ h2p
      exact (Nat.mul_le_mul_left 25 (by omega)).trans h25
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
        (show k - s ≤ (P (i + 4)).card by omega)
      have hdisj : Disjoint (P i ∪ P (i + 2)) S := by
        refine Finset.disjoint_of_subset_right hSsub ?_
        rw [Finset.disjoint_union_left]
        exact ⟨hP_disj i (i + 4) (by fin_cases i <;> decide),
               hP_disj (i + 2) (i + 4) (by fin_cases i <;> decide)⟩
      have hSind : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
        intro u hu w hw huw
        have hadj := hc u w huw
        rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp (hSsub hw)).2] at hadj
        fin_cases i <;> simp at hadj
      have hcardV : ((P i ∪ P (i + 2)) ∪ S).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_pair, hScard]; omega
      refine sparse_of_finset G ((P i ∪ P (i + 2)) ∪ S) hcardV ?_
      rw [D_union G (P i ∪ P (i + 2)) S hdisj (hP_ind i), D_indep G S hSind, zero_add]
      have hbound : ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card ≤
          (k - s) * (P i).card := by
        calc ∑ u ∈ S, ((P i ∪ P (i + 2)).filter (G.Adj u)).card
            ≤ ∑ _u ∈ S, (P i).card := by
              refine Finset.sum_le_sum fun u hu => Finset.card_le_card ?_
              intro w hw
              obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
              rcases Finset.mem_union.mp hwU with hwi | hwi2
              · exact hwi
              · exfalso
                have hadj := hc u w huw
                rw [(Finset.mem_filter.mp (hSsub hu)).2, (Finset.mem_filter.mp hwi2).2] at hadj
                fin_cases i <;> simp at hadj
          _ = (k - s) * (P i).card := by rw [Finset.sum_const, hScard, smul_eq_mul]
      have h25 := two_fifths_prod n k s (by omega) (by omega) hi
      have h2p : 2 * (P i).card ≤ s := by omega
      have hmul : 2 * ((k - s) * (P i).card) ≤ (k - s) * s := by
        calc 2 * ((k - s) * (P i).card) = (k - s) * (2 * (P i).card) := by ring
          _ ≤ (k - s) * s := Nat.mul_le_mul_left _ h2p
      exact (Nat.mul_le_mul_left 25 (by omega)).trans h25

/- ## Section 7: Graphs homomorphic to `And(3)` have a sparse half (all `n`) -/

private lemma fin8_add11 : ∀ i : Fin 8, i + 1 + 1 = i + 2 := by decide
private lemma fin8_add12 : ∀ i : Fin 8, i + 1 + 2 = i + 3 := by decide
private lemma fin8_ne_01 : ∀ i : Fin 8, i ≠ i + 1 := by decide
private lemma fin8_ne_02 : ∀ i : Fin 8, i ≠ i + 2 := by decide
private lemma fin8_ne_03 : ∀ i : Fin 8, i ≠ i + 3 := by decide
private lemma fin8_ne_12 : ∀ i : Fin 8, i + 1 ≠ i + 2 := by decide
private lemma fin8_ne_13 : ∀ i : Fin 8, i + 1 ≠ i + 3 := by decide
private lemma fin8_ne_23 : ∀ i : Fin 8, i + 2 ≠ i + 3 := by decide

private lemma fin8_not_adj_triple :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2) →
      (b = i ∨ b = i + 1 ∨ b = i + 2) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) → False := by
  decide

private lemma fin8_adj_quad :
    ∀ i a b : Fin 8,
      (a = i ∨ a = i + 1 ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 1 ∨ b = i + 2 ∨ b = i + 3) →
      (b - a = 3 ∨ b - a = 4 ∨ b - a = 5) →
      (a = i ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i) := by
  decide

private lemma amgm_lin {m a b : ℕ} (hlt : a + b < m)
    (hgt : 4 * m ^ 2 < 50 * (a * (m - (a + b)))) :
    5 * (a + 2 * b) < 6 * m := by
  zify [le_of_lt hlt] at hgt
  have hsq : 0 ≤ ((a : ℤ) - 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))) := by omega
  have h2 : (4 * (m : ℤ)) ^ 2 <
      (5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ))))) ^ 2 := by nlinarith
  have h3 : 4 * (m : ℤ) < 5 * ((a : ℤ) + 2 * ((m : ℤ) - ((a : ℤ) + (b : ℤ)))) := by nlinarith
  omega

private lemma and3_lin_contradiction (m c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (hge : 2 * m ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
    (h0 : m ≤ c0 + c1 + c2 + c3 →
      5 * (c0 + 2 * (c1 + c2)) < 6 * m ∧ 5 * (c3 + 2 * (c1 + c2)) < 6 * m)
    (h1 : m ≤ c1 + c2 + c3 + c4 →
      5 * (c1 + 2 * (c2 + c3)) < 6 * m ∧ 5 * (c4 + 2 * (c2 + c3)) < 6 * m)
    (h2 : m ≤ c2 + c3 + c4 + c5 →
      5 * (c2 + 2 * (c3 + c4)) < 6 * m ∧ 5 * (c5 + 2 * (c3 + c4)) < 6 * m)
    (h3 : m ≤ c3 + c4 + c5 + c6 →
      5 * (c3 + 2 * (c4 + c5)) < 6 * m ∧ 5 * (c6 + 2 * (c4 + c5)) < 6 * m)
    (h4 : m ≤ c4 + c5 + c6 + c7 →
      5 * (c4 + 2 * (c5 + c6)) < 6 * m ∧ 5 * (c7 + 2 * (c5 + c6)) < 6 * m)
    (h5 : m ≤ c5 + c6 + c7 + c0 →
      5 * (c5 + 2 * (c6 + c7)) < 6 * m ∧ 5 * (c0 + 2 * (c6 + c7)) < 6 * m)
    (h6 : m ≤ c6 + c7 + c0 + c1 →
      5 * (c6 + 2 * (c7 + c0)) < 6 * m ∧ 5 * (c1 + 2 * (c7 + c0)) < 6 * m)
    (h7 : m ≤ c7 + c0 + c1 + c2 →
      5 * (c7 + 2 * (c0 + c1)) < 6 * m ∧ 5 * (c2 + 2 * (c0 + c1)) < 6 * m) :
    False := by
  by_cases w0 : m ≤ c0 + c1 + c2 + c3
  · obtain ⟨h0L, h0R⟩ := h0 w0
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
  · obtain ⟨h4L, h4R⟩ := h4 (by omega)
    by_cases w1 : m ≤ c1 + c2 + c3 + c4
    · obtain ⟨h1L, h1R⟩ := h1 w1
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
    · obtain ⟨h5L, h5R⟩ := h5 (by omega)
      by_cases w2 : m ≤ c2 + c3 + c4 + c5
      · obtain ⟨h2L, h2R⟩ := h2 w2
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega
      · obtain ⟨h6L, h6R⟩ := h6 (by omega)
        by_cases w3 : m ≤ c3 + c4 + c5 + c6
        · obtain ⟨h3L, h3R⟩ := h3 w3; omega
        · obtain ⟨h7L, h7R⟩ := h7 (by omega); omega

private lemma and3_quad_arith (m : ℕ) (c : Fin 8 → ℕ)
    (hge : 2 * m ≤ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7)
    (htri : ∀ i : Fin 8, c i + c (i + 1) + c (i + 2) < m) :
    ∃ i : Fin 8,
      m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) ∧
      (50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) ≤ 4 * m ^ 2 ∨
       50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) ≤ 4 * m ^ 2) := by
  by_contra h
  push Not at h
  have hlin : ∀ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2) + c (i + 3) →
      5 * (c i + 2 * (c (i + 1) + c (i + 2))) < 6 * m ∧
      5 * (c (i + 3) + 2 * (c (i + 1) + c (i + 2))) < 6 * m := by
    intro i hW
    obtain ⟨hL, hR⟩ := h i hW
    have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
      have := htri (i + 1)
      rwa [fin8_add11 i, fin8_add12 i] at this
    refine ⟨amgm_lin (by have := htri i; omega) (by simpa [Nat.add_assoc] using hL),
            amgm_lin (by omega) ?_⟩
    have heq : c (i + 3) + (c (i + 1) + c (i + 2)) = c (i + 1) + c (i + 2) + c (i + 3) := by omega
    rwa [heq]
  exact and3_lin_contradiction m (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) hge
    (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4) (hlin 5) (hlin 6) (hlin 7)

lemma and3_hom_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : V → Fin 8)
    (hφ : ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  set m := Fintype.card V / 2 with hm_def
  have h2m_le : 2 * m ≤ Fintype.card V := by omega
  have h4m2_le : 4 * m ^ 2 ≤ Fintype.card V ^ 2 := by nlinarith
  let P : Fin 8 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let c : Fin 8 → ℕ := fun i => (P i).card
  have hmemP : ∀ i v, v ∈ P i ↔ φ v = i := by intro i v; simp [P]
  have hdisj : ∀ a b : Fin 8, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab (((hmemP a v).mp hva).symm.trans ((hmemP b v).mp hvb))
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = Fintype.card V := by
    have huniv : Finset.univ.biUnion P = (Finset.univ : Finset V) := by
      ext v; simp [P]
    have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 8))) (t := P)
      (fun a _ b _ hab => hdisj a b hab)
    rw [huniv, Finset.card_univ] at hcard
    rw [hcard]
    simp [c, Fin.sum_univ_eight]
  have hge : 2 * m ≤ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 := by omega
  by_cases htri : ∃ i : Fin 8, m ≤ c i + c (i + 1) + c (i + 2)
  · obtain ⟨i, hi⟩ := htri
    let U : Finset V := P i ∪ P (i + 1) ∪ P (i + 2)
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have hUcard : U.card = c i + c (i + 1) + c (i + 2) := by
      dsimp only [U, c]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01]
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (hUcard.symm ▸ hi)
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ 0 := by
      have hle := induce_edge_card_le_prod G S ∅ ∅ (by
        intro u hu v hv hadj
        have hφu : φ u = i ∨ φ u = i + 1 ∨ φ u = i + 2 := by
          have := hSU hu; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i u).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) u).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) u).mp h3'))
        have hφv : φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 := by
          have := hSU hv; dsimp only [U] at this
          rcases Finset.mem_union.mp this with h12' | h3'
          · rcases Finset.mem_union.mp h12' with h1' | h2'
            · exact Or.inl ((hmemP i v).mp h1')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h2'))
          · exact Or.inr (Or.inr ((hmemP (i + 2) v).mp h3'))
        exact False.elim (fin8_not_adj_triple i (φ u) (φ v) hφu hφv (hφ u v hadj)))
      simpa using hle
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard]; omega
    · omega
  · push Not at htri
    obtain ⟨i, hW, hbound⟩ := and3_quad_arith m c hge htri
    have h01 : Disjoint (P i) (P (i + 1)) := hdisj i (i + 1) (fin8_ne_01 i)
    have h02 : Disjoint (P i) (P (i + 2)) := hdisj i (i + 2) (fin8_ne_02 i)
    have h03 : Disjoint (P i) (P (i + 3)) := hdisj i (i + 3) (fin8_ne_03 i)
    have h12 : Disjoint (P (i + 1)) (P (i + 2)) := hdisj (i + 1) (i + 2) (fin8_ne_12 i)
    have h13 : Disjoint (P (i + 1)) (P (i + 3)) := hdisj (i + 1) (i + 3) (fin8_ne_13 i)
    have h23 : Disjoint (P (i + 2)) (P (i + 3)) := hdisj (i + 2) (i + 3) (fin8_ne_23 i)
    rcases hbound with hL | hR
    · have hTle : m - (c i + c (i + 1) + c (i + 2)) ≤ (P (i + 3)).card := by
        change m - (c i + c (i + 1) + c (i + 2)) ≤ c (i + 3); omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := P i ∪ P (i + 1) ∪ P (i + 2) ∪ T
      have hScard : S.card = m := by
        have hdisjT : Disjoint (P i ∪ P (i + 1) ∪ P (i + 2)) T :=
          Finset.disjoint_of_subset_right hTsub
            (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩)
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
            Finset.card_union_of_disjoint h01, hTcard]
        change c i + c (i + 1) + c (i + 2) + (m - (c i + c (i + 1) + c (i + 2))) = m
        have := htri i; omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact False.elim ((fin8_ne_03 i) (((hmemP i v).mp h0').symm.trans hφv))
            · exact False.elim ((fin8_ne_13 i) (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_23 i) (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact hvT
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with h012 | hvT
        · rcases Finset.mem_union.mp h012 with h01' | h2'
          · rcases Finset.mem_union.mp h01' with h0' | h1'
            · exact Or.inl ((hmemP i v).mp h0')
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT))))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤
          c i * (m - (c i + c (i + 1) + c (i + 2))) := by
        have hle := induce_edge_card_le_prod G S (P i) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP i v).mpr hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard]; omega
      · calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c i * (m - (c i + c (i + 1) + c (i + 2)))) := Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hL
          _ ≤ Fintype.card V ^ 2 := h4m2_le
    · have htri1 : c (i + 1) + c (i + 2) + c (i + 3) < m := by
        have := htri (i + 1)
        rwa [fin8_add11 i, fin8_add12 i] at this
      have hTle : m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ (P i).card := by
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) ≤ c i; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hTle
      let S : Finset V := T ∪ P (i + 1) ∪ P (i + 2) ∪ P (i + 3)
      have hScard : S.card = m := by
        have hT1 : Disjoint T (P (i + 1)) := Finset.disjoint_of_subset_left hTsub h01
        have hT2 : Disjoint T (P (i + 2)) := Finset.disjoint_of_subset_left hTsub h02
        have hT3 : Disjoint T (P (i + 3)) := Finset.disjoint_of_subset_left hTsub h03
        dsimp only [S]
        rw [Finset.card_union_of_disjoint
              (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT3, h13⟩, h23⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT2, h12⟩),
            Finset.card_union_of_disjoint hT1, hTcard]
        change m - (c (i + 1) + c (i + 2) + c (i + 3)) + c (i + 1) + c (i + 2) + c (i + 3) = m
        omega
      have hmemT : ∀ v ∈ S, φ v = i → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact hvT
            · exact False.elim ((fin8_ne_01 i).symm (((hmemP (i + 1) v).mp h1').symm.trans hφv))
          · exact False.elim ((fin8_ne_02 i).symm (((hmemP (i + 2) v).mp h2').symm.trans hφv))
        · exact False.elim ((fin8_ne_03 i).symm (((hmemP (i + 3) v).mp h3').symm.trans hφv))
      have hφS : ∀ v ∈ S, φ v = i ∨ φ v = i + 1 ∨ φ v = i + 2 ∨ φ v = i + 3 := by
        intro v hv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with hT12 | h3'
        · rcases Finset.mem_union.mp hT12 with hT1' | h2'
          · rcases Finset.mem_union.mp hT1' with hvT | h1'
            · exact Or.inl ((hmemP i v).mp (hTsub hvT))
            · exact Or.inr (Or.inl ((hmemP (i + 1) v).mp h1'))
          · exact Or.inr (Or.inr (Or.inl ((hmemP (i + 2) v).mp h2')))
        · exact Or.inr (Or.inr (Or.inr ((hmemP (i + 3) v).mp h3')))
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤
          c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3))) := by
        have hle := induce_edge_card_le_prod G S (P (i + 3)) T (by
          intro u hu v hv hadj
          rcases fin8_adj_quad i (φ u) (φ v) (hφS u hu) (hφS v hv) (hφ u v hadj) with
              ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩
          · exact Or.inr ⟨hmemT u hu hu0, (hmemP (i + 3) v).mpr hv3⟩
          · exact Or.inl ⟨(hmemP (i + 3) u).mpr hu3, hmemT v hv hv0⟩)
        simpa only [c, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard]; omega
      · calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (c (i + 3) * (m - (c (i + 1) + c (i + 2) + c (i + 3)))) :=
              Nat.mul_le_mul_left 50 hedg
          _ ≤ 4 * m ^ 2 := hR
          _ ≤ Fintype.card V ^ 2 := h4m2_le

/- ## Section 8: Jin / Häggkvist theorem (`δ(G) > 3 n / 8 → C_5`-homomorphic) -/

private lemma cyclic_of_walk {V : Type} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (_hpos : 0 < p.length) :
    ∃ f : ℕ → V, ∀ i < p.length, G.Adj (f i) (f ((i + 1) % p.length)) := by
  refine ⟨fun i => p.getVert i, fun i hi => ?_⟩
  by_cases hlast : i + 1 = p.length
  · rw [hlast, Nat.mod_self]
    have h1 := p.adj_getVert_succ hi
    rw [hlast, SimpleGraph.Walk.getVert_length] at h1
    simpa [SimpleGraph.Walk.getVert_zero] using h1
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact p.adj_getVert_succ hi

private lemma bipartite_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    ∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨fun v => if distParity v then 0 else 1, fun u v huv => ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
  have hsame : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) := by rw [hcomp]
  set p := Classical.choice (hreach u) with hp_def
  set q := Classical.choice (hreach v) with hq_def
  let q' : G.Walk (rep (G.connectedComponentMk u)) v := q.copy hsame.symm rfl
  have hqlen : q'.length = q.length := SimpleGraph.Walk.length_copy q hsame.symm rfl
  let w : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    p.append (SimpleGraph.Walk.cons huv q'.reverse)
  have hw_len : w.length = p.length + 1 + q.length := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hqlen]
    omega
  have hnotodd := hno_walk _ w
  rw [hw_len] at hnotodd
  have hdiff : distParity u ≠ distParity v := by
    intro heq
    dsimp only [distParity] at heq
    rw [decide_eq_decide, ← hp_def, ← hq_def] at heq
    apply hnotodd
    rcases Nat.even_or_odd p.length with hp | hp
    · have hq := heq.mp hp
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · have hq : Odd q.length := by
        rcases Nat.even_or_odd q.length with hqe | hqo
        · exfalso; exact (Nat.not_even_iff_odd.mpr hp) (heq.mpr hqe)
        · exact hqo
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
  cases hu : distParity u <;> cases hv : distParity v <;> simp_all

private lemma arc_cycle {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L) (f : ℕ → V)
    (hf : ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) (x : V) (s d : ℕ) (hd : 0 < d)
    (hs : G.Adj x (f (s % L))) (he : G.Adj x (f ((s + d) % L))) :
    ∃ g : ℕ → V, ∀ t < d + 2, G.Adj (g t) (g ((t + 1) % (d + 2))) := by
  refine ⟨fun t => if t = 0 then x else f ((s + t - 1) % L), fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : (0 + 1) % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simpa using hs
  · by_cases htlast : t = d + 1
    · subst htlast
      have h1 : (d + 1 + 1) % (d + 2) = 0 := Nat.mod_self _
      rw [h1]
      have h2 : s + (d + 1) - 1 = s + d := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h2]
      exact he.symm
    · have h1 : (t + 1) % (d + 2) = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hmod := hf ((s + t - 1) % L) (Nat.mod_lt _ hL)
      have hstep : ((s + t - 1) % L + 1) % L = (s + (t + 1) - 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hstep] at hmod
      exact hmod

private lemma bipartite_or_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card) :
    (∃ c : V → Fin 5, ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u) ∨
      ∃ v : Fin 5 → V, ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
  classical
  by_cases hodd : ∃ L, Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))
  · right
    set L := Nat.find hodd with hL_def
    have hL_spec : Odd L ∧ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L)) :=
      Nat.find_spec hodd
    have hL_min : ∀ L' < L, Odd L' →
        ¬ ∃ f : ℕ → V, ∀ i < L', G.Adj (f i) (f ((i + 1) % L')) :=
      fun L' hlt ho => fun hex => Nat.find_min hodd hlt ⟨ho, hex⟩
    obtain ⟨hL_odd, f, hf⟩ := hL_spec
    have hL_ne1 : L ≠ 1 := by
      intro h1
      have h0 := hf 0 (by omega)
      rw [h1] at h0; norm_num at h0
    have hL_ne3 : L ≠ 3 := by
      intro h3
      have e0 := hf 0 (by omega)
      have e1 := hf 1 (by omega)
      have e2 := hf 2 (by omega)
      rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
      exact hcf {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
    have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
    by_cases hL5 : L = 5
    · refine ⟨fun i => f i.1, fun i => ?_⟩
      have h := hf i.1 (by omega)
      rw [hL5] at h
      have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
      rw [← hval] at h
      exact h
    · exfalso
      have hL7 : 7 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
      have hnb_le2 : ∀ x : V,
          ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card ≤ 2 := by
        intro x
        by_contra hgt
        push Not at hgt
        have h3 : 3 ≤ ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := hgt
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
        obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hcL⟩ :
            ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < L := by
          obtain ⟨u, hu, hT1⟩ : ∃ u ∈ T, (T.erase u).card = 2 := by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            exact ⟨u, hu, by rw [Finset.card_erase_of_mem hu, hTcard]⟩
          obtain ⟨v, hv, hT2⟩ : ∃ v ∈ T.erase u, ((T.erase u).erase v).card = 1 := by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase u).card)
            exact ⟨v, hv, by rw [Finset.card_erase_of_mem hv, hT1]⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hT2
          have hw' : w ∈ (T.erase u).erase v := by rw [hw]; simp
          have hvT : v ∈ T := Finset.mem_of_mem_erase hv
          have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
          have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          have hvw : v ≠ w := (Finset.mem_erase.mp hw').1.symm
          have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw')).1.symm
          have ne1 : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
          have ne2 : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
          have ne3 : u.1 ≠ w.1 := fun e => huw (Fin.ext e)
          rcases lt_or_gt_of_ne ne1 with h1 | h1 <;>
          rcases lt_or_gt_of_ne ne2 with h2 | h2 <;>
          rcases lt_or_gt_of_ne ne3 with h3' | h3'
          · exact ⟨u, hu, v, hvT, w, hwT, h1, h2, w.2⟩
          · omega
          · exact ⟨u, hu, w, hwT, v, hvT, h3', h2, v.2⟩
          · exact ⟨w, hwT, u, hu, v, hvT, h3', h1, v.2⟩
          · exact ⟨v, hvT, u, hu, w, hwT, h1, h3', w.2⟩
          · exact ⟨v, hvT, w, hwT, u, hu, h2, h3', u.2⟩
          · omega
          · exact ⟨w, hwT, v, hvT, u, hu, h2, h1, u.2⟩
        have hxa : G.Adj x (f a.1) := (Finset.mem_filter.mp (hTsub ha)).2
        have hxb : G.Adj x (f b.1) := (Finset.mem_filter.mp (hTsub hb)).2
        have hxc : G.Adj x (f c.1) := (Finset.mem_filter.mp (hTsub hc)).2
        set d1 := b.1 - a.1
        set d2 := c.1 - b.1
        set d3 := L - (c.1 - a.1)
        have hd1_ge2 : 2 ≤ d1 := by
          by_contra h1
          have : b.1 = a.1 + 1 := by omega
          have hadj := hf a.1 a.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f a.1, f b.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hadj⟩)
        have hd2_ge2 : 2 ≤ d2 := by
          by_contra h1
          have : c.1 = b.1 + 1 := by omega
          have hadj := hf b.1 b.2
          rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
          exact hcf {x, f b.1, f c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxb, hxc, hadj⟩)
        have hd3_ge2 : 2 ≤ d3 := by
          by_contra h1
          have hcL' : c.1 = L - 1 := by omega
          have ha0 : a.1 = 0 := by omega
          have hadj := hf c.1 c.2
          have e1 : (c.1 + 1) % L = a.1 := by
            rw [hcL', ha0, show L - 1 + 1 = L by omega, Nat.mod_self]
          rw [e1] at hadj
          exact hcf {x, f c.1, f a.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxc, hxa, hadj⟩)
        have hsumd : d1 + d2 + d3 = L := by omega
        rcases Nat.even_or_odd d1 with h1e | h1o
        · rcases Nat.even_or_odd d2 with h2e | h2o
          · have h3o : Odd d3 := by
              rcases h1e with ⟨p, hp⟩; rcases h2e with ⟨q, hq⟩; rcases hL_odd with ⟨r, hr⟩
              exact ⟨r - p - q, by omega⟩
            have h3o2 : Odd (d3 + 2) := by rcases h3o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : c.1 % L = c.1 := Nat.mod_eq_of_lt c.2
            have e2 : (c.1 + d3) % L = a.1 := by
              have : c.1 + d3 = L + a.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
            exact hL_min (d3 + 2) (by omega) h3o2
              (arc_cycle (by omega) f hf x c.1 d3 (by omega)
                (by rw [e1]; exact hxc) (by rw [e2]; exact hxa))
          · have h2o2 : Odd (d2 + 2) := by rcases h2o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
            have e1 : b.1 % L = b.1 := Nat.mod_eq_of_lt b.2
            have e2 : (b.1 + d2) % L = c.1 := by
              have : b.1 + d2 = c.1 := by omega
              rw [this, Nat.mod_eq_of_lt c.2]
            exact hL_min (d2 + 2) (by omega) h2o2
              (arc_cycle (by omega) f hf x b.1 d2 (by omega)
                (by rw [e1]; exact hxb) (by rw [e2]; exact hxc))
        · have h1o2 : Odd (d1 + 2) := by rcases h1o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
          have e1 : a.1 % L = a.1 := Nat.mod_eq_of_lt a.2
          have e2 : (a.1 + d1) % L = b.1 := by
            have : a.1 + d1 = b.1 := by omega
            rw [this, Nat.mod_eq_of_lt b.2]
          exact hL_min (d1 + 2) (by omega) h1o2
            (arc_cycle (by omega) f hf x a.1 d1 (by omega)
              (by rw [e1]; exact hxa) (by rw [e2]; exact hxb))
      have hdouble : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card =
          ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [G.adj_comm]
      have hupper : ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card ≤
          2 * Fintype.card V := by
        rw [hdouble]
        calc ∑ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card
            ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hnb_le2 x
          _ = 2 * Fintype.card V := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hlower : L * (3 * Fintype.card V + 1) ≤
          8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
        calc L * (3 * Fintype.card V + 1)
            = ∑ _i : Fin L, (3 * Fintype.card V + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin L, 8 * ((univ : Finset V).filter (G.Adj (f i.1))).card :=
              Finset.sum_le_sum fun i _ => hdeg (f i.1)
          _ = 8 * ∑ i : Fin L, ((univ : Finset V).filter (G.Adj (f i.1))).card := by
              rw [Finset.mul_sum]
      nlinarith
  · left
    exact bipartite_of_no_odd_cycle G (fun L hL hex => hodd ⟨L, hL, hex⟩)

private lemma fin5_haggkvist_check : ∀ (S1 S2 : Finset (Fin 5)),
    (∀ j : Fin 5, j + 4 ∈ S1 ∪ S2 ∨ j + 1 ∈ S1 ∪ S2) →
    ∀ c1 c2 : Fin 5,
      (S1 = {c1 + 4, c1 + 1} ∨ S1 = {c1 + 4}) →
      (S2 = {c2 + 4, c2 + 1} ∨ S2 = {c2 + 4}) →
      c1 + 1 = c2 ∨ c2 + 1 = c1 := by
  intro S1 S2 hhit c1 c2 h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    (simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hhit;
     revert hhit c1 c2; decide)

private lemma fin5_indep_classify : ∀ (S : Finset (Fin 5)), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b) →
    ∃ c : Fin 5, S = {c + 4, c + 1} ∨ S = {c + 4} := by
  intro S hne hind
  obtain ⟨x, hx⟩ := hne
  have h1 : x + 1 ∉ S := fun h => hind x hx (x + 1) h rfl
  have h4 : x + 4 ∉ S := fun h => hind (x + 4) h x hx (by fin_cases x <;> decide)
  have hmem : ∀ y : Fin 5, y = x ∨ y = x + 1 ∨ y = x + 2 ∨ y = x + 3 ∨ y = x + 4 := by
    intro y; fin_cases x <;> fin_cases y <;> decide
  by_cases h2 : x + 2 ∈ S
  · have h3 : x + 3 ∉ S := fun h => hind (x + 2) h2 (x + 3) h (by fin_cases x <;> decide)
    refine ⟨x + 1, Or.inl ?_⟩
    ext y
    have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
    have e2 : x + 1 + 1 = x + 2 := by fin_cases x <;> decide
    rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      rcases hmem y with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hy h1
      · exact Or.inr rfl
      · exact absurd hy h3
      · exact absurd hy h4
    · rintro (rfl | rfl) <;> assumption
  · by_cases h3 : x + 3 ∈ S
    · refine ⟨x + 4, Or.inl ?_⟩
      ext y
      have e1 : x + 4 + 4 = x + 3 := by fin_cases x <;> decide
      have e2 : x + 4 + 1 = x := by fin_cases x <;> decide
      rw [e1, e2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact Or.inl rfl
        · exact absurd hy h4
      · rintro (rfl | rfl) <;> assumption
    · refine ⟨x + 1, Or.inr ?_⟩
      ext y
      have e1 : x + 1 + 4 = x := by fin_cases x <;> decide
      rw [e1, Finset.mem_singleton]
      constructor
      · intro hy
        rcases hmem y with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hy h1
        · exact absurd hy h2
        · exact absurd hy h3
        · exact absurd hy h4
      · rintro rfl; exact hx

private lemma haggkvist_of_C5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card)
    (v : Fin 5 → V) (hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    ∃ c : V → Fin 5, ∀ u w, G.Adj u w → c u + 1 = c w ∨ c w + 1 = c u := by
  classical
  set n := Fintype.card V with hn
  let A : Fin 5 → Finset V := fun i =>
    (univ : Finset V).filter (fun x => G.Adj x (v (i + 4)) ∧ G.Adj x (v (i + 1)))
  have hv_adj_prev : ∀ i : Fin 5, G.Adj (v i) (v (i + 4)) := by
    intro i
    have h := hv (i + 4)
    have e : i + 4 + 1 = i := by fin_cases i <;> decide
    rw [e] at h; exact h.symm
  have hv_mem : ∀ i : Fin 5, v i ∈ A i := by
    intro i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv_adj_prev i, hv i⟩
  have hno_consec : ∀ (x : V) (i : Fin 5), ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
    intro x i ⟨h1, h2⟩
    exact hcf {x, v i, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, hv i⟩)
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hxj).2
    have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl
    · have e : i + 1 + 4 = i := by fin_cases i <;> decide
      have e2 : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 4) ⟨h1, by rw [e2]; exact h3⟩
    · have e2 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have e3 : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e2] at h4
      exact hno_consec x (i + 3) ⟨h4, by rw [e3]; exact h1⟩
    · have e : i + 3 + 4 = i + 2 := by fin_cases i <;> decide
      rw [e] at h3
      exact hno_consec x (i + 1) ⟨h2, by
        have e2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        rw [e2]; exact h3⟩
    · have e : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h4
      exact hno_consec x i ⟨h4, h2⟩
  have hA_adj : ∀ (i j : Fin 5) (x : V), x ∈ A i → ∀ y ∈ A j, G.Adj x y →
      i + 1 = j ∨ j + 1 = i := by
    intro i j x hxi y hyj hxy
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hxi).2
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hyj).2
    by_contra hnot
    have hcases : j = i ∨ j = i + 2 ∨ j = i + 3 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · exact hcf {x, y, v (j + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy2⟩)
    · have e : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
      rw [e] at hy1
      exact hcf {x, y, v (i + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx2, hy1⟩)
    · have e : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
      rw [e] at hy2
      exact hcf {x, y, v (i + 4)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx1, hy2⟩)
  set Aall := (univ : Finset (Fin 5)).biUnion A with hAall
  set R := (univ : Finset V) \ Aall with hR
  have hdisj_AR : Disjoint Aall R := Finset.disjoint_sdiff
  have hunion_AR : Aall ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hAR_card : Aall.card + R.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_AR, hunion_AR, Finset.card_univ]
  have hR_small : 8 * R.card + 5 ≤ n := by
    have hcnt_x : ∀ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card ≤
        if x ∈ Aall then 2 else 1 := by
      intro x
      set T := (univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))
      have hTind : ∀ a ∈ T, ∀ b ∈ T, a + 1 ≠ b := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        rw [← hab] at h2
        exact hno_consec x a ⟨h1, h2⟩
      have hT_le2 : T.card ≤ 2 := by
        rcases T.eq_empty_or_nonempty with hTe | hTne
        · simp [hTe]
        · obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
          · rw [hi]; exact Finset.card_le_two
          · rw [hi, Finset.card_singleton]; omega
      split_ifs with hxA
      · exact hT_le2
      · by_contra hgt
        have hT2 : T.card = 2 := by omega
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi | hi⟩ := fin5_indep_classify T hTne hTind
        · have hxAi : x ∈ A i := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            have m1 : i + 4 ∈ T := by rw [hi]; simp
            have m2 : i + 1 ∈ T := by rw [hi]; simp
            exact ⟨(Finset.mem_filter.mp m1).2, (Finset.mem_filter.mp m2).2⟩
          exact hxA (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxAi⟩)
        · rw [hi, Finset.card_singleton] at hT2; omega
    have hdouble : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card =
        ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [G.adj_comm]
    have hupper : ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card ≤
        2 * Aall.card + R.card := by
      rw [hdouble]
      calc ∑ x : V, ((univ : Finset (Fin 5)).filter (fun i => G.Adj x (v i))).card
          ≤ ∑ x : V, (if x ∈ Aall then 2 else 1) := Finset.sum_le_sum fun x _ => hcnt_x x
        _ = ∑ x ∈ Aall, 2 + ∑ x ∈ R, 1 := by
            rw [← hunion_AR, Finset.sum_union hdisj_AR]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hx' : x ∉ Aall := Finset.disjoint_right.mp hdisj_AR hx
              simp [hx']
        _ = 2 * Aall.card + R.card := by
            rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
    have hlower : 5 * (3 * n + 1) ≤
        8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by
      calc 5 * (3 * n + 1) = ∑ _i : Fin 5, (3 * n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin 5, 8 * ((univ : Finset V).filter (G.Adj (v i))).card :=
            Finset.sum_le_sum fun i _ => hdeg (v i)
        _ = 8 * ∑ i : Fin 5, ((univ : Finset V).filter (G.Adj (v i))).card := by
            rw [Finset.mul_sum]
    omega
  have htriple : ∀ x y z : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj z)) →
      Disjoint (Aall.filter (G.Adj y)) (Aall.filter (G.Adj z)) → False := by
    intro x y z hxy hdxy hdxz hdyz
    have hdeg_split : ∀ w : V, ((univ : Finset V).filter (G.Adj w)).card =
        (Aall.filter (G.Adj w)).card + (R.filter (G.Adj w)).card := by
      intro w
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hA3 : (Aall.filter (G.Adj x)).card + (Aall.filter (G.Adj y)).card +
        (Aall.filter (G.Adj z)).card ≤ Aall.card := by
      have hd12 : Disjoint (Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y))
          (Aall.filter (G.Adj z)) :=
        Finset.disjoint_union_left.mpr ⟨hdxz, hdyz⟩
      have hsub : Aall.filter (G.Adj x) ∪ Aall.filter (G.Adj y) ∪ Aall.filter (G.Adj z) ⊆ Aall :=
        Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hdxy] at hc
      exact hc
    have hRxy : (R.filter (G.Adj x)).card + (R.filter (G.Adj y)).card ≤ R.card := by
      have hd : Disjoint (R.filter (G.Adj x)) (R.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
      have hsub : R.filter (G.Adj x) ∪ R.filter (G.Adj y) ⊆ R :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hc
      exact hc
    have hRz : (R.filter (G.Adj z)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hdx := hdeg x
    have hdy := hdeg y
    have hdz := hdeg z
    rw [hdeg_split x] at hdx
    rw [hdeg_split y] at hdy
    rw [hdeg_split z] at hdz
    omega
  have hdisj_of_adj : ∀ x y : V, G.Adj x y →
      Disjoint (Aall.filter (G.Adj x)) (Aall.filter (G.Adj y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hcf {x, y, t} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hxy, (Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩)
  let S : V → Finset (Fin 5) := fun x =>
    (univ : Finset (Fin 5)).filter (fun i => ∃ u ∈ A i, G.Adj x u)
  have hS_ne : ∀ x : V, (S x).Nonempty := by
    intro x
    have hdeg_split : ((univ : Finset V).filter (G.Adj x)).card =
        (Aall.filter (G.Adj x)).card + (R.filter (G.Adj x)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AR),
        ← Finset.filter_union, hunion_AR]
    have hdx := hdeg x
    rw [hdeg_split] at hdx
    have hRx : (R.filter (G.Adj x)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hpos : 0 < (Aall.filter (G.Adj x)).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨huA, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hui, hxu⟩⟩
  have hS_ind : ∀ x : V, ∀ a ∈ S x, ∀ b ∈ S x, a + 1 ≠ b := by
    intro x a ha b hb hab
    subst hab
    obtain ⟨u, hua, hxu⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨w, hwb, hxw⟩ := (Finset.mem_filter.mp hb).2
    have hdisj_uw : Disjoint (Aall.filter (G.Adj u)) (Aall.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]
      intro t htu htw
      obtain ⟨htA, hut⟩ := Finset.mem_filter.mp htu
      obtain ⟨-, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have h1 := hA_adj a k u hua t htk hut
      have h2 := hA_adj (a + 1) k w hwb t htk hwt
      have hcontra : ∀ a k : Fin 5, (a + 1 = k ∨ k + 1 = a) →
          (a + 1 + 1 = k ∨ k + 1 = a + 1) → False := by decide
      exact hcontra a k h1 h2
    exact htriple x u w hxu (hdisj_of_adj x u hxu) (hdisj_of_adj x w hxw) hdisj_uw
  have hS_hit : ∀ x y : V, G.Adj x y → ∀ j : Fin 5, j + 4 ∈ S x ∪ S y ∨ j + 1 ∈ S x ∪ S y := by
    intro x y hxy j
    by_contra hmiss
    push Not at hmiss
    obtain ⟨hm1, hm2⟩ := hmiss
    have hdj : ∀ w : V, j + 4 ∉ S w → j + 1 ∉ S w →
        Disjoint (Aall.filter (G.Adj w)) (Aall.filter (G.Adj (v j))) := by
      intro w h1 h2
      rw [Finset.disjoint_left]
      intro t htw htv
      obtain ⟨htA, hwt⟩ := Finset.mem_filter.mp htw
      obtain ⟨-, hvt⟩ := Finset.mem_filter.mp htv
      obtain ⟨k, -, htk⟩ := Finset.mem_biUnion.mp htA
      have hk := hA_adj j k (v j) (hv_mem j) t htk hvt
      rcases hk with rfl | hk2
      · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
      · have hprev : ∀ j k : Fin 5, k + 1 = j → k = j + 4 := by decide
        have ek : k = j + 4 := hprev j k hk2
        subst ek
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htk, hwt⟩)
    have hx1 : j + 4 ∉ S x := fun h => hm1 (Finset.mem_union_left _ h)
    have hx2 : j + 1 ∉ S x := fun h => hm2 (Finset.mem_union_left _ h)
    have hy1 : j + 4 ∉ S y := fun h => hm1 (Finset.mem_union_right _ h)
    have hy2 : j + 1 ∉ S y := fun h => hm2 (Finset.mem_union_right _ h)
    exact htriple x y (v j) hxy (hdisj_of_adj x y hxy) (hdj x hx1 hx2) (hdj y hy1 hy2)
  let c : V → Fin 5 := fun x =>
    Classical.choose (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  have hc_spec : ∀ x : V, S x = {c x + 4, c x + 1} ∨ S x = {c x + 4} :=
    fun x => Classical.choose_spec (fin5_indep_classify (S x) (hS_ne x) (hS_ind x))
  refine ⟨c, fun x y hxy => ?_⟩
  exact fin5_haggkvist_check (S x) (S y) (hS_hit x y hxy) (c x) (c y) (hc_spec x) (hc_spec y)

lemma jin_min_deg_le_three_eighths {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hC5 : ¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
    ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V := by
  by_contra hdeg
  push Not at hdeg
  have hdeg' : ∀ v : V, 3 * Fintype.card V < 8 * ((univ : Finset V).filter (G.Adj v)).card := by
    intro v
    rw [← ncard_neighborSet_eq_card_filter]
    exact hdeg v
  rcases bipartite_or_C5 G hcf hdeg' with ⟨c, hc⟩ | ⟨v, hv⟩
  · exact hC5 ⟨c, hc⟩
  · exact hC5 (haggkvist_of_C5 G hcf hdeg' v hv)

/- ## Section 9: Case A asymmetric covering-cut elimination -/

private lemma deg_lt_five_twelfths_of_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V) (v : V) :
    12 * (G.neighborSet v).ncard < 5 * Fintype.card V := by
  classical
  apply halpha (G.neighborSet v)
  intro x hx y hy _ hxy
  exact hcf {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

private lemma caseA_cut_sparse_half {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn12 : 12 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hcut : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let Nu : Finset V := (univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (univ : Finset V).filter (G.Adj w)
  have hNu_coe : (Nu : Set V) = G.neighborSet u := by
    ext x; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_coe : (Nw : Set V) = G.neighborSet w := by
    ext x; simp [Nw, SimpleGraph.mem_neighborSet]
  have hNu_card : Nu.card = (G.neighborSet u).ncard := by
    rw [← hNu_coe, Set.ncard_coe_finset]
  have hdiff_card : (Nu \ Nw).card = (G.neighborSet u \ G.neighborSet w).ncard := by
    have : ((Nu \ Nw : Finset V) : Set V) = G.neighborSet u \ G.neighborSet w := by
      rw [Finset.coe_sdiff, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hunion_card : (Nu ∪ Nw).card = (G.neighborSet u ∪ G.neighborSet w).ncard := by
    have : ((Nu ∪ Nw : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      rw [Finset.coe_union, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hdu_lt : Nu.card < Fintype.card V / 2 := by
    have := deg_lt_five_twelfths_of_alpha G hcf halpha u
    omega
  have hB_ge : Fintype.card V / 2 - Nu.card ≤ (Nw \ Nu).card := by
    have hdisj : Disjoint Nu (Nw \ Nu) := Finset.disjoint_sdiff
    have hunion : Nu ∪ (Nw \ Nu) = Nu ∪ Nw := Finset.union_sdiff_self_eq_union
    have hc : Nu.card + (Nw \ Nu).card = (Nu ∪ Nw).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB_ge
  let S : Finset V := Nu ∪ B'
  have hdisj_SB : Disjoint Nu B' := Finset.disjoint_of_subset_right hB'sub Finset.disjoint_sdiff
  have hScard : S.card = Fintype.card V / 2 := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj_SB, hB'card]
    omega
  have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ (Nu \ Nw).card * B'.card := by
    apply induce_edge_card_le_prod G S (Nu \ Nw) B'
    intro x hx y hy hxy
    dsimp only [S] at hx hy
    rcases Finset.mem_union.mp hx with hxNu | hxB <;> rcases Finset.mem_union.mp hy with hyNu | hyB
    · exfalso
      exact hcf {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNu).2, (Finset.mem_filter.mp hyNu).2, hxy⟩)
    · left
      refine ⟨Finset.mem_sdiff.mpr ⟨hxNu, fun hxNw => ?_⟩, hyB⟩
      have hyNw : y ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hyB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
    · right
      refine ⟨hxB, Finset.mem_sdiff.mpr ⟨hyNu, fun hyNw => ?_⟩⟩
      have hxNw : x ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hxB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
    · exfalso
      have hxNw : x ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hxB)).1
      have hyNw : y ∈ Nw := (Finset.mem_sdiff.mp (hB'sub hyB)).1
      exact hcf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hxNw).2, (Finset.mem_filter.mp hyNw).2, hxy⟩)
  refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hScard]; omega, ?_⟩
  rw [hB'card, hNu_card, hdiff_card] at hedg
  calc 50 * (G.induce (S : Set V)).edgeSet.ncard
      ≤ 50 * ((G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard)) := Nat.mul_le_mul_left 50 hedg
    _ = 50 * (G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard) := by ring
    _ ≤ Fintype.card V ^ 2 := hcut

private lemma caseA_common_nbhd_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn12 : 12 ≤ Fintype.card V)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * Fintype.card V)
    (u w : V)
    (hcut : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard)) :
    50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V := by
  let Nu : Finset V := (univ : Finset V).filter (G.Adj u)
  let Nw : Finset V := (univ : Finset V).filter (G.Adj w)
  have hNu_coe : (Nu : Set V) = G.neighborSet u := by
    ext x; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_coe : (Nw : Set V) = G.neighborSet w := by
    ext x; simp [Nw, SimpleGraph.mem_neighborSet]
  have hdu : Nu.card = (G.neighborSet u).ncard := by rw [← hNu_coe, Set.ncard_coe_finset]
  have hdiff : (Nu \ Nw).card = (G.neighborSet u \ G.neighborSet w).ncard := by
    have : ((Nu \ Nw : Finset V) : Set V) = G.neighborSet u \ G.neighborSet w := by
      rw [Finset.coe_sdiff, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hinter : (Nu ∩ Nw).card = (G.neighborSet u ∩ G.neighborSet w).ncard := by
    have : ((Nu ∩ Nw : Finset V) : Set V) = G.neighborSet u ∩ G.neighborSet w := by
      rw [Finset.coe_inter, hNu_coe, hNw_coe]
    rw [← this, Set.ncard_coe_finset]
  have hsplit : (Nu \ Nw).card + (Nu ∩ Nw).card = Nu.card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hdu_lt : Nu.card < Fintype.card V / 2 := by
    have := deg_lt_five_twelfths_of_alpha G hcf halpha u
    omega
  set n := Fintype.card V
  set k := n / 2
  set a := (Nu \ Nw).card
  set c := (Nu ∩ Nw).card
  set b := k - Nu.card
  have hab_sum : a + b = k - c := by omega
  have hcut' : n ^ 2 < 50 * a * b := by
    rw [← hdiff, ← hdu] at hcut
    exact hcut
  have hamgm : 4 * (a * b) ≤ (k - c) ^ 2 := by
    have hsq : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    have hsum_z : (a : ℤ) + (b : ℤ) = ((k - c : ℕ) : ℤ) := by exact_mod_cast hab_sum
    have : 4 * ((a : ℤ) * (b : ℤ)) ≤ ((k - c : ℕ) : ℤ) ^ 2 := by nlinarith
    exact_mod_cast this
  have h2n2 : 2 * n ^ 2 < 25 * (k - c) ^ 2 := by nlinarith
  by_contra hge
  push Not at hge
  rw [← hinter] at hge
  have hkc_le : 50 * (k - c) ≤ 14 * n := by omega
  have hsq_le : 2500 * (k - c) ^ 2 ≤ 196 * n ^ 2 := by nlinarith
  nlinarith

/- ## Section 10: Case B walk-counting degree-moment theorem and `δ(G) < n / 3` -/

lemma caseB_degree_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) :
    0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) := by
  set n := Fintype.card V with hn_def
  let N : V → Finset V := fun v => (univ : Finset V).filter (G.Adj v)
  have hd_eq : ∀ v : V, (G.neighborSet v).ncard = (N v).card :=
    fun v => ncard_neighborSet_eq_card_filter G v
  have hpair_lt : ∀ u w : V, ¬ G.Adj u w →
      2 * ((N u).card : ℤ) + 2 * ((N w).card : ℤ) - 2 * ((N u ∩ N w).card : ℤ) < (n : ℤ) := by
    intro u w hnuw
    have hunion_coe : ((N u ∪ N w : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      ext x; simp [N, SimpleGraph.mem_neighborSet]
    have hlt : 2 * (N u ∪ N w).card < n := by
      have := hB u w hnuw
      rwa [← hunion_coe, Set.ncard_coe_finset] at this
    have hinc := Finset.card_union_add_card_inter (N u) (N w)
    have hlt_z : 2 * ((N u ∪ N w).card : ℤ) < (n : ℤ) := by exact_mod_cast hlt
    have hinc_z : ((N u ∪ N w).card : ℤ) + ((N u ∩ N w).card : ℤ) =
        ((N u).card : ℤ) + ((N w).card : ℤ) := by exact_mod_cast hinc
    linarith
  let P : Finset (V × V) := (univ : Finset (V × V)).filter (fun p => ¬ G.Adj p.1 p.2)
  have hPne : P.Nonempty := by
    obtain ⟨v0, -⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; exact hn :
      0 < (univ : Finset V).card)
    exact ⟨(v0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩⟩
  have hsum_lt :
      ∑ p ∈ P, (2 * ((N p.1).card : ℤ) + 2 * ((N p.2).card : ℤ) -
        2 * ((N p.1 ∩ N p.2).card : ℤ)) <
      ∑ _p ∈ P, (n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty hPne fun p hp => hpair_lt p.1 p.2 (Finset.mem_filter.mp hp).2
  set S : ℤ := ∑ v : V, ((N v).card : ℤ)
  set D : ℤ := ∑ v : V, ((N v).card : ℤ) ^ 2
  have hnonadj_card : ∀ u : V,
      (((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) = (n : ℤ) - ((N u).card : ℤ) := by
    intro u
    have hdisj : Disjoint (N u) ((univ : Finset V).filter (fun w => ¬ G.Adj u w)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    have hunion : N u ∪ (univ : Finset V).filter (fun w => ¬ G.Adj u w) = univ := by
      ext w
      simp only [N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h1 : (N u).card + ((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h1z : ((N u).card : ℤ) + (((univ : Finset V).filter (fun w => ¬ G.Adj u w)).card : ℤ) =
        (n : ℤ) := by exact_mod_cast h1
    linarith
  have hsum_n : (∑ _p ∈ P, (n : ℤ)) = (n : ℤ) ^ 3 - (n : ℤ) * S := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then (n : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * (n : ℤ) := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]
    dsimp only [n, S]
    ring
  have hsum_p1 : (∑ p ∈ P, ((N p.1).card : ℤ)) = (n : ℤ) * S - D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ u : V, (∑ w : V, if ¬ G.Adj u w then ((N u).card : ℤ) else 0) =
        ((n : ℤ) - ((N u).card : ℤ)) * ((N u).card : ℤ) := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card u]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
    rfl
  have hsum_p2 : (∑ p ∈ P, ((N p.2).card : ℤ)) = (n : ℤ) * S - D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    have hsym : (∑ w : V, ∑ u : V, if ¬ G.Adj u w then ((N w).card : ℤ) else 0) =
        ∑ w : V, ∑ u : V, if ¬ G.Adj w u then ((N w).card : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [G.adj_comm]
    rw [hsym]
    have hinner : ∀ w : V, (∑ u : V, if ¬ G.Adj w u then ((N w).card : ℤ) else 0) =
        ((n : ℤ) - ((N w).card : ℤ)) * ((N w).card : ℤ) := by
      intro w
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hnonadj_card w]
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
    rfl
  have hsum_inter : (∑ p ∈ P, ((N p.1 ∩ N p.2).card : ℤ)) = D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hdrop : ∀ u w : V, (if ¬ G.Adj u w then ((N u ∩ N w).card : ℤ) else 0) =
        ((N u ∩ N w).card : ℤ) := by
      intro u w
      by_cases hadj : G.Adj u w
      · have hempty : N u ∩ N w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvu, hvw⟩ := Finset.mem_inter.mp hv
          exact hcf {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨hadj, (Finset.mem_filter.mp hvu).2, (Finset.mem_filter.mp hvw).2⟩)
        simp [hadj, hempty]
      · simp [hadj]
    simp_rw [hdrop]
    have hcard_sum : ∀ u w : V, ((N u ∩ N w).card : ℤ) =
        ∑ v : V, if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0 := by
      intro u w
      have hset : N u ∩ N w = (univ : Finset V).filter (fun v => G.Adj u v ∧ G.Adj w v) := by
        ext v; simp [N]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    simp_rw [hcard_sum]
    calc ∑ u : V, ∑ w : V, ∑ v : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0)
        = ∑ u : V, ∑ v : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ v : V, ∑ u : V, ∑ w : V, (if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) :=
            Finset.sum_comm
      _ = ∑ v : V, ((N v).card : ℤ) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hprod : (∑ u : V, ∑ w : V, if G.Adj u v ∧ G.Adj w v then (1 : ℤ) else 0) =
                (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) *
                (∑ w : V, if G.Adj v w then (1 : ℤ) else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have h1' : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
              have h2' : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
              simp only [h1', h2']
              by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
            rw [hprod]
            have hNv : (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) = ((N v).card : ℤ) := by
              dsimp only [N]
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
            rw [hNv, sq]
  have hLHS : (∑ p ∈ P, (2 * ((N p.1).card : ℤ) + 2 * ((N p.2).card : ℤ) -
        2 * ((N p.1 ∩ N p.2).card : ℤ))) =
      4 * (n : ℤ) * S - 6 * D := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_p1, hsum_p2, hsum_inter]
    ring
  have hineq : 0 < 6 * D - 5 * (n : ℤ) * S + (n : ℤ) ^ 3 := by
    linarith [hsum_lt, hLHS, hsum_n]
  have hfact : (∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
        ((2 * (G.neighborSet v).ncard : ℤ) - (n : ℤ))) =
      6 * D - 5 * (n : ℤ) * S + (n : ℤ) ^ 3 := by
    have hterm : ∀ v : V,
        ((3 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) *
          ((2 * (G.neighborSet v).ncard : ℤ) - (n : ℤ)) =
        6 * ((N v).card : ℤ) ^ 2 - 5 * (n : ℤ) * ((N v).card : ℤ) + (n : ℤ) ^ 2 := by
      intro v; rw [hd_eq v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [n, S, D]
    ring
  linarith

lemma caseB_min_deg_lt_third {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hmomB : 0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) :
    ∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V := by
  by_contra hge
  push Not at hge
  have hle0 : (∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v _
    have h2 : 2 * (G.neighborSet v).ncard < Fintype.card V := by
      have := hB v v (G.loopless.irrefl v)
      rwa [Set.union_self] at this
    have h3 : Fintype.card V ≤ 3 * (G.neighborSet v).ncard := hge v
    have h2z : (2 * ((G.neighborSet v).ncard : ℤ) - (Fintype.card V : ℤ)) ≤ 0 := by omega
    have h3z : 0 ≤ (3 * ((G.neighborSet v).ncard : ℤ) - (Fintype.card V : ℤ)) := by omega
    exact mul_nonpos_of_nonneg_of_nonpos h3z h2z
  linarith

/- ## Section 11: Main reduction -/

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2.H2 := by
  intro h1 h2 V _ G hcf _ hhigh hmom
  classical
  by_cases hn12 : Fintype.card V < 12
  · exact small_n_sparse_half G hcf hn12
  · push Not at hn12
    have h934 : 934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard :=
      density_floor_of_moment G hmom
    by_cases hbigI : ∃ I : Set V, G.IsIndepSet I ∧ 5 * Fintype.card V ≤ 12 * I.ncard
    · obtain ⟨I, hIind, hIcard⟩ := hbigI
      set Ifin := I.toFinset
      have hIfin_ind : ∀ u ∈ Ifin, ∀ w ∈ Ifin, ¬ G.Adj u w := by
        intro u hu w hw huv
        exact hIind (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hw) (G.ne_of_adj huv) huv
      have hIfin_card : 5 * Fintype.card V ≤ 12 * Ifin.card := by
        rwa [Set.ncard_eq_toFinset_card' I] at hIcard
      exact indep_ge_five_twelfths G hcf hhigh Ifin hIfin_ind hIfin_card
    · push Not at hbigI
      by_cases hC5 : ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u
      · obtain ⟨φ, hφ⟩ := hC5
        exact hom_C5_sparse_half G φ hφ
      · by_cases hAnd3 : ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
            φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5
        · obtain ⟨φ, hφ⟩ := hAnd3
          exact and3_hom_sparse_half G φ hφ
        · have hjin : ∃ v : V, 8 * (G.neighborSet v).ncard ≤ 3 * Fintype.card V :=
            jin_min_deg_le_three_eighths G hcf hC5
          by_cases hCaseA : ∃ u w : V, ¬ G.Adj u w ∧
              Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard
          · obtain ⟨u, w, hnuw, hcov⟩ := hCaseA
            have huw : u ≠ w := by
              intro heq; subst heq
              rw [Set.union_self] at hcov
              have := deg_lt_five_twelfths_of_alpha G hcf hbigI u
              omega
            by_cases hcut1 : 50 * (G.neighborSet u \ G.neighborSet w).ncard *
                (Fintype.card V / 2 - (G.neighborSet u).ncard) ≤ Fintype.card V ^ 2
            · exact caseA_cut_sparse_half G hcf hn12 hbigI u w hcov hcut1
            · push Not at hcut1
              by_cases hcut2 : 50 * (G.neighborSet w \ G.neighborSet u).ncard *
                  (Fintype.card V / 2 - (G.neighborSet w).ncard) ≤ Fintype.card V ^ 2
              · have hcov' : Fintype.card V ≤ 2 * (G.neighborSet w ∪ G.neighborSet u).ncard := by
                  rwa [Set.union_comm]
                exact caseA_cut_sparse_half G hcf hn12 hbigI w u hcov' hcut2
              · push Not at hcut2
                have hinter : 50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V :=
                  caseA_common_nbhd_bound G hcf hn12 hbigI u w hcut1
                exact h1 V G hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 hjin
                  ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter⟩
          · push Not at hCaseA
            have hmomB : 0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
                ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) :=
              caseB_degree_moment G hcf (by omega) hCaseA
            have hdeg3 : ∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V :=
              caseB_min_deg_lt_third G hCaseA hmomB
            exact h2 V G hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 hCaseA hmomB hdeg3

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1
