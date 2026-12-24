import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1

/-!
# Erdős 128, Low-Density Non-4-Colorable Case A (`1 / 10 < e / n ^ 2 ≤ 1 / 9`):
# Tightened 4-Part & Heavy-Edge Bounds, Sub-Half-Edge Degree Cap (`312 / 1000`),
# Pair-Covering 5-Coloring Witness, and Vertex Floors (`16`, `22`)

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.H1` is the low-density
(`n ^ 2 < 10 * e`, `9 * e ≤ n ^ 2`), non-4-colorable Case A core.

Directly inside `main`, we prove for all finite `n ≥ 12` (zero `sorry`, standard axioms only):
1. **Small triangle-free 3-colorability & vertex floors** (`tf_le_ten_colorable_three`,
   `non_four_colorable_card_ge_sixteen`, `caseA_non3col_R_card_ge_22`):
   every triangle-free graph on `≤ 10` vertices is 3-colorable; hence every non-4-colorable
   triangle-free graph satisfies `16 ≤ n`, and if `¬ (G.induce R).Colorable 3` with
   `2 * |R| ≤ n` then `11 ≤ |R|` and `22 ≤ n`.
2. **Universal tightened Case A bounds** (`pair_H1_tight_bounds`):
   for every Case A pair `(u, w)` under `9 * e ≤ n ^ 2`,
   `23 * |N(u) ∪ N(w)| < 14 * n`, `1000 * |C| < 175 * n`,
   `1000 * d(u) < 338 * n`, `1000 * d(w) < 338 * n`, `162 * n < 1000 * |A|`, `162 * n < 1000 * |B|`,
   `n ^ 2 < 50 * e(A ∪ B)`, `225 * e(A ∪ B) < 7 * n ^ 2`, and `n ^ 2 < 250 * e(G[R])`.
3. **Universal heavy-edge bounds** (`heavy_edge_H1_bounds`, `exists_max_heavy_edge`):
   for every heavy edge `x ~ y` (`n < 2 * (d(x) + d(y))`), the disjoint independent neighborhoods
   `(N(x), N(y))` satisfy all tightened Case A bounds with `C = ∅`, and a maximum-weight heavy
   edge exists whenever any heavy edge exists.
4. **Exact sub-half-edge degree cap** (`subhalf_edge_H1_bounds`):
   when every edge satisfies `2 * (d(x) + d(y)) ≤ n`, we prove `2 * ∑ d(v) ^ 2 ≤ n * e`,
   `∀ v, 1000 * d(v) < 312 * n`, `2 * (n - d(x) - d(y)) ^ 2 < 25 * e(G[(N(x) ∪ N(y))ᶜ])`,
   and for every Case A pair `1000 * |C| < 124 * n`.
5. **Pair-covering 5-coloring construction** (`caseA_R_colorable3_col5`):
   whenever a pair `(u, w)` with `n ≤ 2 * |N(u) ∪ N(w)|` has `(G.induce R).Colorable 3`,
   `G` admits a 5-coloring with two color classes summing to `≥ n / 2`.

The target `H1` splits into three disjoint, strictly tightened leaves:
* `H1`: 5-colorable / 3-colorable-`G[R]` (`16 ≤ n`, pair-covering 5-coloring witness).
* `H2`: Non-3-colorable `G[R]` with all sub-half edges (`22 ≤ n`, `∀ v, 1000 * d(v) < 312 * n`, `1000 * |C| < 124 * n`).
* `H3`: Non-3-colorable `G[R]` with a maximum-weight heavy edge (`22 ≤ n`, `∃` max-weight heavy edge with full bounds).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1

open Finset SimpleGraph

/-- `H1`: 5-colorable / 3-colorable-`G[R]` with pair-covering 5-coloring witness (`16 ≤ n`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    16 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    G.Colorable 5 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤
        2 * ((Finset.univ.filter (fun v => c v = i0)).card +
             (Finset.univ.filter (fun v => c v = j0)).card)) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 175 * n ∧
      ¬ (G.induce R).Colorable 2 ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H2`: Non-3-colorable `G[R]` with all sub-half edges (`∀ x ~ y, 2 * (d(x) + d(y)) ≤ n`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    22 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    2 * (∑ v, (G.neighborSet v).ncard ^ 2) ≤ Fintype.card V * G.edgeSet.ncard →
    (∀ v : V, 1000 * (G.neighborSet v).ncard < 312 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V ∧
      2 * (Fintype.card V - (G.neighborSet x).ncard - (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      ¬ (G.induce R).Colorable 3 ∧
      11 ≤ R.ncard ∧
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 124 * n ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- `H3`: Non-3-colorable `G[R]` with a maximum-weight heavy edge (`∃ x ~ y, n < 2 * (d(x) + d(y))`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    22 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard →
    9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∀ x' y' : V, G.Adj x' y' →
        (G.neighborSet x').ncard + (G.neighborSet y').ncard ≤
          (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      let n := Fintype.card V
      let U := G.neighborSet x ∪ G.neighborSet y
      23 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 14 * n ∧
      ¬ (G.induce Uᶜ).Colorable 2 ∧
      n ^ 2 < 50 * (G.induce U).edgeSet.ncard ∧
      225 * (G.induce U).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce Uᶜ).edgeSet.ncard) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) →
    (∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      ¬ (G.induce R).Colorable 3 ∧
      11 ≤ R.ncard ∧
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 175 * n ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

section Helpers

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

/-! ## Section 1: Small triangle-free 3-colorability (`|V| ≤ 10`) and vertex floors -/

private lemma colorable2_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    G.Colorable 2 := by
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
  refine ⟨SimpleGraph.Coloring.mk (fun v => if distParity v then 0 else 1) ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  let pu := Classical.choice (hreach u)
  let pv := Classical.choice (hreach v)
  have hpu_pv : Even (pu.length + 1 + pv.length) := by
    let p_loop : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
      (pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append
        (hcomp ▸ pv.reverse)
    have hcast_len : ∀ {c1 c2 : G.ConnectedComponent} (h : c1 = c2) (q : G.Walk v (rep c2)),
        (h ▸ q).length = q.length := by
      rintro c1 _ rfl q; rfl
    have hlen : p_loop.length = pu.length + 1 + pv.length := by
      simp only [p_loop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      rw [hcast_len hcomp pv.reverse, SimpleGraph.Walk.length_reverse]
    have hne : ¬ Odd p_loop.length := hno_walk _ p_loop
    rw [hlen] at hne
    exact Nat.not_odd_iff_even.mp hne
  have hdiff : distParity u ≠ distParity v := by
    intro hsame
    simp only [distParity, decide_eq_decide] at hsame
    rcases Nat.even_or_odd pu.length with hu_ev | hu_od
    · have hv_ev : Even pv.length := hsame.mp hu_ev
      rcases hu_ev with ⟨a, ha⟩
      rcases hv_ev with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
    · have hv_od : Odd pv.length := Nat.not_even_iff_odd.mp (fun h =>
        (Nat.not_even_iff_odd.mpr hu_od) (hsame.mpr h))
      rcases hu_od with ⟨a, ha⟩
      rcases hv_od with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
  cases hdu : distParity u <;> cases hdv : distParity v <;> simp_all

private lemma not_colorable2_le_six_has_C5 {W : Type} [Fintype W] (H : SimpleGraph W)
    (hTF : H.CliqueFree 3) (hcard : Fintype.card W ≤ 6) (hnb : ¬ H.Colorable 2) :
    ∃ x : Fin 5 → W, Function.Injective x ∧ ∀ i : Fin 5, H.Adj (x i) (x (i + 1)) := by
  classical
  have hodd : ∃ L, Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) := by
    by_contra hno
    exact hnb (colorable2_of_no_odd_cycle H (fun L hL hf => hno ⟨L, hL, hf⟩))
  set L := Nat.find hodd
  have hL_spec : Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) :=
    Nat.find_spec hodd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ f : ℕ → W, ∀ i < L', H.Adj (f i) (f ((i + 1) % L')) :=
    fun L' hlt ho hex => Nat.find_min hodd hlt ⟨ho, hex⟩
  obtain ⟨hL_odd, f, hf⟩ := hL_spec
  have hL_ne1 : L ≠ 1 := by
    intro h1; have h0 := hf 0 (by omega); rw [h1] at h0; norm_num at h0
  have hL_ne3 : L ≠ 3 := by
    intro h3
    have e0 := hf 0 (by omega); have e1 := hf 1 (by omega); have e2 := hf 2 (by omega)
    rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
    exact hTF {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
  have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
  have hinj : Function.Injective (fun a : Fin L => f a.1) := by
    have hlt_ne : ∀ i j, i < j → j < L → f i ≠ f j := by
      intro i j hij hjL heq
      rcases Nat.even_or_odd (j - i) with hev | hod
      · have hodd2 : Odd (L - (j - i)) := by
          rcases hL_odd with ⟨m, hm⟩; rcases hev with ⟨k, hk⟩
          exact ⟨m - k, by omega⟩
        apply hL_min (L - (j - i)) (by omega) hodd2
        refine ⟨fun t => f ((j + t) % L), fun t ht => ?_⟩
        by_cases hlast : t + 1 = L - (j - i)
        · have hmod0 : (t + 1) % (L - (j - i)) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (j + t + 1) % L = i := by
            have hsum : j + t + 1 = L + i := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + t + 1) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp only
          rw [hmod0, Nat.add_zero, Nat.mod_eq_of_lt hjL, ← heq, ← hstep, ← hadd1]
          exact hadj
        · have hmod1 : (t + 1) % (L - (j - i)) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + (t + 1)) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          dsimp only
          rw [hmod1, ← hadd1]
          exact hadj
      · apply hL_min (j - i) (by omega) hod
        refine ⟨fun t => f (i + t), fun t ht => ?_⟩
        by_cases hlast : t + 1 = j - i
        · have hmod0 : (t + 1) % (j - i) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (i + t + 1) % L = j := by
            have hsum : i + t + 1 = j := by omega
            rw [hsum, Nat.mod_eq_of_lt hjL]
          dsimp only
          rw [hmod0, Nat.add_zero, heq, ← hstep]
          exact hf (i + t) (by omega)
        · have hmod1 : (t + 1) % (j - i) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : (i + t + 1) % L = i + (t + 1) := Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [hmod1, ← hstep]
          exact hf (i + t) (by omega)
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_ne a.1 b.1 hlt b.2 hab
    · exact hlt_ne b.1 a.1 hgt a.2 hab.symm
  have hL_le : L ≤ Fintype.card W := by
    have h := Fintype.card_le_of_injective (fun a : Fin L => f a.1) hinj
    simpa using h
  have hL5 : L = 5 := by rcases hL_odd with ⟨m, hm⟩; omega
  refine ⟨fun i => f i.1, ?_, fun i => ?_⟩
  · intro a b hab
    have hfin := @hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    exact Fin.ext (congrArg (@Fin.val L) hfin)
  · have h := hf i.1 (by omega)
    rw [hL5] at h
    have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
    rw [← hval] at h
    exact h

private lemma fin5_indep_forbid_card :
    ∀ S : Finset (Fin 5), (∀ i : Fin 5, ¬ (i ∈ S ∧ i + 1 ∈ S)) →
      #S ≤ 2 ∧ #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) ≤ 1 ∧
      (#S ≤ 1 → #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) = 0) := by
  decide

private lemma fin5_C5_no_chord {W : Type} {H : SimpleGraph W} (hTF : H.CliqueFree 3)
    (x : Fin 5 → W) (hx : ∀ i : Fin 5, H.Adj (x i) (x (i + 1))) (a b : Fin 5) :
    H.Adj (x a) (x b) → b = a + 1 ∨ a = b + 1 := by
  classical
  intro hab
  have hcheck : ∀ d : Fin 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  rcases hcheck (b - a) with hd | hd | hd | hd | hd
  · have hba : b = a := sub_eq_zero.mp hd
    subst hba; exact absurd hab (H.loopless.irrefl _)
  · left; exact eq_add_of_sub_eq' hd
  · exfalso
    have hba : b = a + 2 := by rw [← hd]; abel
    subst hba
    have h1 := hx a
    have h2 := hx (a + 1)
    have h12 : (a + 1 : Fin 5) + 1 = a + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) a
    rw [h12] at h2
    exact hTF {x a, x (a + 1), x (a + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab, h2⟩)
  · exfalso
    have hba : a = b + 2 := by
      have h2 : a - b = 2 := by
        have hstep : ∀ x y : Fin 5, y - x = 3 → x - y = 2 := by decide
        exact hstep a b hd
      rw [← h2]; abel
    subst hba
    have h1 := hx b
    have h2 := hx (b + 1)
    have h12 : (b + 1 : Fin 5) + 1 = b + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) b
    rw [h12] at h2
    exact hTF {x b, x (b + 1), x (b + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab.symm, h2⟩)
  · right
    have h2 : a - b = 1 := by
      have hstep : ∀ x y : Fin 5, y - x = 4 → x - y = 1 := by decide
      exact hstep a b hd
    exact eq_add_of_sub_eq' h2

private lemma fin5_C5_coloring_valid (i a b : Fin 5) (h : b = a + 1 ∨ a = b + 1) :
    (if a = i ∨ a = i + 2 then (0 : Fin 3) else if a = i + 1 ∨ a = i + 3 then 1 else 2) ≠
    (if b = i ∨ b = i + 2 then (0 : Fin 3) else if b = i + 1 ∨ b = i + 3 then 1 else 2) := by
  revert i a b h; decide

private lemma fin5_adj_pair_avoid (i a : Fin 5) :
    (a = i + 1 ∨ a = i + 3) → (a = i + 1 → (i : Fin 5) + 1 = a ∧ a + 1 = i + 2) ∧
    (a = i + 3 → (i + 2 : Fin 5) + 1 = a) := by
  revert i a; decide

/-- Every triangle-free graph on at most 10 vertices is 3-colorable. -/
lemma tf_le_ten_colorable_three :
    ∀ k ≤ 10, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = k → G.CliqueFree 3 → G.Colorable 3 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk10 V _ G hcard hTF
    classical
    by_cases hk3 : k ≤ 3
    · let e := (Fintype.equivFin V).trans (finCongr hcard)
      refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hk3 (e v)) ?_⟩
      intro u v huv heq
      have hev : e u = e v := Fin.ext (by simpa using congrArg Fin.val heq)
      exact G.ne_of_adj huv (e.injective hev)
    · -- k ≥ 4
      by_cases hdeg2 : ∃ v : V, #((Finset.univ : Finset V).filter (G.Adj v)) ≤ 2
      · obtain ⟨v, hv⟩ := hdeg2
        let V' := {x : V // x ≠ v}
        have hcard' : Fintype.card V' = k - 1 := by
          have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard, h1]
        have hTF' : (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
          intro s hs
          apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine ⟨?_, by simp [hs.2]⟩
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        obtain ⟨c'⟩ := ih (k - 1) (by omega) (by omega) V' (G.induce {x : V | x ≠ v}) hcard' hTF'
        let Nv : Finset V := Finset.univ.filter (G.Adj v)
        let used : Finset (Fin 3) := Nv.attach.image (fun y =>
          c' ⟨y.1, fun h => G.ne_of_adj (Finset.mem_filter.mp y.2).2 h.symm⟩)
        have hused_le : #used ≤ 2 := by
          calc #used ≤ #Nv.attach := Finset.card_image_le
            _ = #Nv := Finset.card_attach
            _ ≤ 2 := hv
        have hex_col : ∃ col : Fin 3, col ∉ used := by
          by_contra hall
          push_neg at hall
          have : (Finset.univ : Finset (Fin 3)) ⊆ used := fun x _ => hall x
          have hle := Finset.card_le_card this
          simp at hle; omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = v then col else c' ⟨x, hx⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol
            rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact c'.valid hab
      · -- Minimum degree ≥ 3
        push_neg at hdeg2
        have hne : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          have : 0 < Fintype.card V := by omega
          exact Fintype.card_pos_iff.mp this
        obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
          (fun w => #((Finset.univ : Finset V).filter (G.Adj w))) hne
        let N : Finset V := Finset.univ.filter (G.Adj v)
        let U : Finset V := (Finset.univ \ N).erase v
        have hΔ_ge3 : 3 ≤ #N := by
          have := hdeg2 v; change 2 < #N at this; omega
        have hv_notN : v ∉ N := by simp [N]
        have hv_in_sdiff : v ∈ Finset.univ \ N := by simp [hv_notN]
        have hcard_U : #U = k - 1 - #N := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
          rw [Finset.card_univ, hcard] at h1
          rw [Finset.card_erase_of_mem hv_in_sdiff]; omega
        have hN_indep : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b := by
          intro a ha b hb hab
          exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab
            (Finset.mem_filter.mp hb).2
        by_cases hUbip : (G.induce (U : Set V)).Colorable 2
        · obtain ⟨cU⟩ := hUbip
          refine ⟨SimpleGraph.Coloring.mk (fun w =>
            if w ∈ N then 2
            else if hw : w ∈ U then if cU ⟨w, hw⟩ = 0 then 0 else 1
            else 0) ?_⟩
          intro a b hab
          by_cases haN : a ∈ N
          · by_cases hbN : b ∈ N
            · exact absurd hab (hN_indep a haN b hbN)
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
          · by_cases hbN : b ∈ N
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
            · by_cases hav : a = v
              · subst hav; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) hbN
              · by_cases hbv : b = v
                · subst hbv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩) haN
                · have haU : a ∈ U := Finset.mem_erase.mpr ⟨hav, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haN⟩⟩
                  have hbU : b ∈ U := Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbN⟩⟩
                  simp only [haN, hbN, ↓reduceIte, haU, hbU, ↓reduceDIte]
                  have hne' : cU ⟨a, haU⟩ ≠ cU ⟨b, hbU⟩ := cU.valid hab
                  revert hne'; generalize cU ⟨a, haU⟩ = x1; generalize cU ⟨b, hbU⟩ = x2; decide +revert
        · -- G[U] is not 2-colorable; hence #U ≤ 6 gives a C_5 in U!
          have hcard_U_le6 : Fintype.card (U : Set V) ≤ 6 := by
            have hEq : Fintype.card (U : Set V) = #U := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp
            omega
          have hTF_U : (G.induce (U : Set V)).CliqueFree 3 := by
            intro s hs
            apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
            refine ⟨?_, by simp [hs.2]⟩
            intro a ha b hb hab
            rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
            exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
          obtain ⟨xU, hxU_inj, hxU_adj⟩ := not_colorable2_le_six_has_C5 (G.induce (U : Set V)) hTF_U hcard_U_le6 hUbip
          let x : Fin 5 → V := fun j => (xU j).1
          have hx_mem : ∀ j : Fin 5, x j ∈ U := fun j => (xU j).2
          have hx_inj : Function.Injective x := fun a b h => hxU_inj (Subtype.ext h)
          have hx_adj : ∀ j : Fin 5, G.Adj (x j) (x (j + 1)) := hxU_adj
          let C5 : Finset V := Finset.univ.image x
          have hC5_card : #C5 = 5 := by
            rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
          have hC5_sub : C5 ⊆ U := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
            exact hx_mem j
          have hU_ge5 : 5 ≤ #U := by
            calc 5 = #C5 := hC5_card.symm
              _ ≤ #U := Finset.card_le_card hC5_sub
          -- For any vertex y, define its C5-neighborhood S_y ⊆ Fin 5 and forbidden rotations forbid y
          let Sy : V → Finset (Fin 5) := fun y => Finset.univ.filter (fun j : Fin 5 => G.Adj y (x j))
          let forbid : V → Finset (Fin 5) := fun y =>
            Finset.univ.filter (fun i : Fin 5 => G.Adj y (x i) ∧ G.Adj y (x (i + 3)))
          have hSy_indep : ∀ y : V, ∀ j : Fin 5, ¬ (j ∈ Sy y ∧ j + 1 ∈ Sy y) := by
            intro y j ⟨h1, h2⟩
            exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp h1).2 (hx_adj j)
              (Finset.mem_filter.mp h2).2
          have hforbid_eq : ∀ y : V,
              forbid y = Finset.univ.filter (fun i : Fin 5 => i ∈ Sy y ∧ i + 3 ∈ Sy y) := by
            intro y; ext i; simp [forbid, Sy]
          have hforbid_le1 : ∀ y : V, #(forbid y) ≤ 1 := by
            intro y; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.1
          have hSy_le2 : ∀ y : V, #(Sy y) ≤ 2 := by
            intro y; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).1
          have hforbid_zero_of_le1 : ∀ y : V, #(Sy y) ≤ 1 → #(forbid y) = 0 := by
            intro y h1; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.2 h1
          -- Helper: given i : Fin 5 such that no y ∈ N is in forbid, and any extra z ∈ U \ C5 is
          -- non-adjacent to x (i + 4), build a valid 3-coloring!
          have hbuild : ∀ i : Fin 5,
              (∀ y ∈ N, ¬ (G.Adj y (x i) ∧ G.Adj y (x (i + 3)))) →
              (∀ z ∈ U \ C5, ¬ G.Adj z (x (i + 4))) →
              (∀ z1 ∈ U \ C5, ∀ z2 ∈ U \ C5, ¬ G.Adj z1 z2) →
              G.Colorable 3 := by
            intro i hNi hz4 hzz
            -- Map each w ∈ C5 to its unique index j : Fin 5, or color directly:
            let col : V → Fin 3 := fun w =>
              if w ∈ N then
                if G.Adj w (x i) ∨ G.Adj w (x (i + 2)) then 1 else 0
              else if w = x i ∨ w = x (i + 2) then 0
              else if w = x (i + 1) ∨ w = x (i + 3) then 1
              else 2
            -- Notice: v ↦ 2, x (i+4) ↦ 2, every z ∈ U \ C5 ↦ 2!
            have hcol_x : ∀ j : Fin 5, col (x j) =
                (if j = i ∨ j = i + 2 then (0 : Fin 3) else if j = i + 1 ∨ j = i + 3 then 1 else 2) := by
              intro j
              have hxj_notN : x j ∉ N := by
                have hmem := hx_mem j
                exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
              simp only [col, hxj_notN, ↓reduceIte, hx_inj.eq_iff]
            have hnot_adj_N_13 : ∀ y ∈ N, (G.Adj y (x i) ∨ G.Adj y (x (i + 2))) →
                ¬ G.Adj y (x (i + 1)) ∧ ¬ G.Adj y (x (i + 3)) := by
              intro y hyN hor
              rcases hor with hy0 | hy2
              · refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy0 (hx_adj i) hy1,
                  fun hy3 => hNi y hyN ⟨hy0, hy3⟩⟩
              · have h12 : (i + 1 : Fin 5) + 1 = i + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) i
                have h23 : (i + 2 : Fin 5) + 1 = i + 3 := (by decide : ∀ k : Fin 5, k + 2 + 1 = k + 3) i
                refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy1 (h12 ▸ hx_adj (i + 1)) hy2,
                  fun hy3 => not_adj_of_cliqueFree_three hTF hy2 (h23 ▸ hx_adj (i + 2)) hy3⟩
            have hclassify : ∀ w : V, w ∈ N ∨ w ∈ C5 ∨ w = v ∨ w ∈ U \ C5 := by
              intro w
              by_cases hwN : w ∈ N
              · exact Or.inl hwN
              · by_cases hwv : w = v
                · exact Or.inr (Or.inr (Or.inl hwv))
                · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                  by_cases hwC : w ∈ C5
                  · exact Or.inr (Or.inl hwC)
                  · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hwU, hwC⟩)))
            have hcol_v : col v = 2 := by
              have hvC : ∀ j : Fin 5, v ≠ x j := fun j h =>
                (Finset.mem_erase.mp (hx_mem j)).1 h.symm
              simp only [col, hv_notN, ↓reduceIte, hvC, or_self]
            have hcol_z : ∀ z ∈ U \ C5, col z = 2 := by
              intro z hz
              have hzU := (Finset.mem_sdiff.mp hz).1
              have hzC := (Finset.mem_sdiff.mp hz).2
              have hzN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
              have hzneq : ∀ j : Fin 5, z ≠ x j := fun j h =>
                hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
              simp only [col, hzN, ↓reduceIte, hzneq, or_self]
            refine ⟨SimpleGraph.Coloring.mk col ?_⟩
            intro a b hab
            have hN_col_ne : ∀ y ∈ N, ∀ w : V, G.Adj y w → col y ≠ col w := by
              intro y hyN w hyw
              have hw_notN : w ∉ N := fun hwN => hN_indep y hyN w hwN hyw
              by_cases hor : G.Adj y (x i) ∨ G.Adj y (x (i + 2))
              · have hcy : col y = 1 := by simp [col, hyN, hor]
                rw [hcy]
                have ⟨hn1, hn3⟩ := hnot_adj_N_13 y hyN hor
                have hw1 : w ≠ x (i + 1) := fun h => hn1 (h ▸ hyw)
                have hw3 : w ≠ x (i + 3) := fun h => hn3 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw1, hw3, or_self]
                split_ifs <;> decide
              · have hcy : col y = 0 := by simp [col, hyN, hor]
                rw [hcy]
                push_neg at hor
                have hw0 : w ≠ x i := fun h => hor.1 (h ▸ hyw)
                have hw2 : w ≠ x (i + 2) := fun h => hor.2 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw0, hw2, or_self]
                split_ifs <;> decide
            have hz_C5_ne : ∀ z ∈ U \ C5, ∀ w ∈ C5, G.Adj z w → col z ≠ col w := by
              intro z hz w hw hzw
              rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
              rw [hcol_z z hz, hcol_x j]
              have hj4 : j ≠ i + 4 := fun h => hz4 z hz (h ▸ hzw)
              have hfin : ∀ j0 i0 : Fin 5, j0 ≠ i0 + 4 →
                  (2 : Fin 3) ≠ (if j0 = i0 ∨ j0 = i0 + 2 then 0 else if j0 = i0 + 1 ∨ j0 = i0 + 3 then 1 else 2) := by
                decide
              exact hfin j i hj4
            rcases hclassify a with ha | ha | ha | ha
            · exact hN_col_ne a ha b hab
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · rcases Finset.mem_image.mp ha with ⟨ja, _, rfl⟩
                rcases Finset.mem_image.mp hb with ⟨jb, _, rfl⟩
                rw [hcol_x ja, hcol_x jb]
                exact fin5_C5_coloring_valid i ja jb (fin5_C5_no_chord hTF x hx_adj ja jb hab)
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hC5_sub ha)).2).2
              · exact (hz_C5_ne b hb a ha hab.symm).symm
            · subst ha
              have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              exact (hN_col_ne b hbN a hab.symm).symm
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · exact hz_C5_ne a ha b hb hab
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2).2
              · exact absurd hab (hzz a ha b hb)
          -- Split on #U = 5 vs #U = 6
          by_cases hU5 : #U = 5
          · have hU_eq : U \ C5 = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              exact (Finset.eq_of_subset_of_card_le hC5_sub (by omega)).symm.subset
            have hN_le4 : #N ≤ 4 := by omega
            let bad : Finset (Fin 5) := N.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              calc #bad ≤ ∑ y ∈ N, #(forbid y) := Finset.card_biUnion_le
                _ ≤ ∑ _y ∈ N, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                _ = #N := by simp
                _ < 5 := by omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push_neg at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ (by simp [hU_eq]) (by simp [hU_eq])
            intro y hyN hpair
            apply hi
            exact Finset.mem_biUnion.mpr ⟨y, hyN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩⟩
          · -- #U = 6, hence k = 10 and #N = Δ = 3 (so 3-regular!)
            have hU6 : #U = 6 := by omega
            have hN3 : #N = 3 := by omega
            have hdiff1 : #(U \ C5) = 1 := by
              have h1 := Finset.card_sdiff_add_card_eq_card hC5_sub
              omega
            obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff1
            have hz_mem : z ∈ U \ C5 := by rw [hz_eq]; simp
            have hzU : z ∈ U := (Finset.mem_sdiff.mp hz_mem).1
            have hzC : z ∉ C5 := (Finset.mem_sdiff.mp hz_mem).2
            have hz_notN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
            have hzv : z ≠ v := (Finset.mem_erase.mp hzU).1
            -- Every vertex has degree = 3!
            have hdeg_eq3 : ∀ w : V, #((Finset.univ : Finset V).filter (G.Adj w)) = 3 := by
              intro w
              have hlo : 3 ≤ #((Finset.univ : Finset V).filter (G.Adj w)) := by have := hdeg2 w; omega
              have hhi : #((Finset.univ : Finset V).filter (G.Adj w)) ≤ #N := hv_max w (Finset.mem_univ w)
              omega
            -- Split N into neighbors of z (N_good) and non-neighbors of z (N_bad)
            let Ngood : Finset V := N.filter (fun y => G.Adj z y)
            let Nbad : Finset V := N.filter (fun y => ¬ G.Adj z y)
            let fz : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => G.Adj z (x (i + 4)))
            -- N(z) ⊆ C5 ∪ Ngood (since z ≁ v and z ≁ z and U = C5 ∪ {z})
            have hNz_sub : (Finset.univ.filter (G.Adj z)) ⊆ (C5.filter (G.Adj z)) ∪ Ngood := by
              intro w hw
              have hzw : G.Adj z w := (Finset.mem_filter.mp hw).2
              by_cases hwN : w ∈ N
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwN, hzw⟩)
              · have hwv : w ≠ v := fun h => hz_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h ▸ hzw).symm⟩)
                have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                have hwC : w ∈ C5 := by
                  by_contra hnotC
                  have hmem : w ∈ U \ C5 := Finset.mem_sdiff.mpr ⟨hwU, hnotC⟩
                  rw [hz_eq, Finset.mem_singleton] at hmem
                  subst hmem; exact G.loopless.irrefl _ hzw
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwC, hzw⟩)
            have hdisj_z : Disjoint (C5.filter (G.Adj z)) Ngood := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              have hwU := hC5_sub (Finset.mem_filter.mp hw1).1
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwU).2).2 (Finset.mem_filter.mp hw2).1
            have hCz_eq : #(C5.filter (G.Adj z)) = #(Sy z) := by
              have hbij : C5.filter (G.Adj z) = (Sy z).image x := by
                ext w; simp only [Finset.mem_filter, Finset.mem_image, C5, Sy, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨j, rfl⟩, hzw⟩; exact ⟨j, hzw, rfl⟩
                · rintro ⟨j, hzw, rfl⟩; exact ⟨⟨j, rfl⟩, hzw⟩
              rw [hbij, Finset.card_image_of_injective _ hx_inj]
            have hfz_eq : #fz = #(Sy z) := by
              let e4 : Fin 5 ≃ Fin 5 := Equiv.addRight (4 : Fin 5)
              have hbij : Sy z = fz.map e4.toEmbedding := by
                ext j; simp only [Sy, fz, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.toEmbedding_apply, e4, Equiv.coe_addRight]
                constructor
                · intro h
                  have hj4 : (j - 4 : Fin 5) + 4 = j := (by decide : ∀ k : Fin 5, k - 4 + 4 = k) j
                  exact ⟨j - 4, by rwa [hj4], hj4⟩
                · rintro ⟨i, hi, rfl⟩; exact hi
              rw [hbij, Finset.card_map]
            have h3_le : 3 ≤ #(Sy z) + #Ngood := by
              have hle := Finset.card_le_card hNz_sub
              rw [Finset.card_union_of_disjoint hdisj_z, hCz_eq, hdeg_eq3 z] at hle
              exact hle
            have hN_part : #Ngood + #Nbad = 3 := by
              dsimp only [Ngood, Nbad]; rw [Finset.card_filter_add_card_filter_not, hN3]
            have hNbad_le : #Nbad ≤ #(Sy z) := by omega
            -- For every y ∈ Ngood, y is adjacent to v and z (both ∉ C5), and d(y) = 3, so #(Sy y) ≤ 1!
            have hNgood_forbid : ∀ y ∈ Ngood, forbid y = ∅ := by
              intro y hy
              have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
              have hyz : G.Adj y z := (Finset.mem_filter.mp hy).2.symm
              have hyv : G.Adj y v := (Finset.mem_filter.mp hyN).2.symm
              have hsub : ((Sy y).image x ∪ {v, z}) ⊆ Finset.univ.filter (G.Adj y) := by
                intro w hw
                rcases Finset.mem_union.mp hw with hw1 | hw2
                · rcases Finset.mem_image.mp hw1 with ⟨j, hj, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
                · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩
                  · rw [Finset.mem_singleton.mp hw3]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
              have hdisj_y : Disjoint ((Sy y).image x) {v, z} := by
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                rcases Finset.mem_image.mp hw1 with ⟨j, _, rfl⟩
                rcases Finset.mem_insert.mp hw2 with hvx | hzx
                · exact (Finset.mem_erase.mp (hx_mem j)).1 hvx
                · have hzx' : x j = z := Finset.mem_singleton.mp hzx
                  rw [← hzx'] at hzC
                  exact hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj_y, Finset.card_image_of_injective _ hx_inj,
                Finset.card_pair hzv.symm, hdeg_eq3 y] at hle
              exact Finset.card_eq_zero.mp (hforbid_zero_of_le1 y (by omega))
            let bad : Finset (Fin 5) := fz ∪ Nbad.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              have h1 : #bad ≤ #fz + #(Nbad.biUnion forbid) := Finset.card_union_le _ _
              have h2 : #(Nbad.biUnion forbid) ≤ #Nbad := by
                calc #(Nbad.biUnion forbid) ≤ ∑ y ∈ Nbad, #(forbid y) := Finset.card_biUnion_le
                  _ ≤ ∑ _y ∈ Nbad, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                  _ = #Nbad := by simp
              have h3 : #(Sy z) ≤ 2 := hSy_le2 z
              omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push_neg at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ ?_ ?_
            · intro y hyN hpair
              have hyf : i ∈ forbid y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩
              by_cases hzy : G.Adj z y
              · have h0 := hNgood_forbid y (Finset.mem_filter.mpr ⟨hyN, hzy⟩)
                rw [h0] at hyf; simp at hyf
              · apply hi
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyN, hzy⟩, hyf⟩)
            · intro z' hz' hbadz
              rw [hz_eq, Finset.mem_singleton] at hz'
              subst hz'
              apply hi
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadz⟩)
            · intro z1 hz1 z2 hz2 h12
              rw [hz_eq, Finset.mem_singleton] at hz1 hz2
              subst hz1; subst hz2
              exact G.loopless.irrefl _ h12

/-- Every non-4-colorable triangle-free graph has at least 16 vertices. -/
lemma non_four_colorable_card_ge_sixteen {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot4 : ¬ G.Colorable 4) :
    16 ≤ Fintype.card V := by
  classical
  by_contra hlt
  push_neg at hlt
  by_cases hdeg3 : ∀ v : V, #((Finset.univ : Finset V).filter (G.Adj v)) ≤ 3
  · -- Greedy 4-coloring by induction on cardinality when Δ ≤ 3
    have hgreedy : ∀ k, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
        Fintype.card W = k → (∀ w : W, #((Finset.univ : Finset W).filter (H.Adj w)) ≤ 3) →
        H.Colorable 4 := by
      intro k
      induction k with
      | zero =>
        intro W _ H h0 _
        refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
        intro a; exact absurd (Fintype.card_pos_iff.mpr ⟨a⟩) (by omega)
      | succ k ih =>
        intro W _ H hk hΔ
        have hpos : 0 < Fintype.card W := by omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        let W' := {x : W // x ≠ v}
        have hcard' : Fintype.card W' = k := by
          have h1 : Fintype.card {x : W // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hk, h1]; omega
        have hΔ' : ∀ w : W', #((Finset.univ : Finset W').filter ((H.induce {x : W | x ≠ v}).Adj w)) ≤ 3 := by
          intro w
          have hsub : (Finset.univ.filter ((H.induce {x : W | x ≠ v}).Adj w)).map
              ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ.filter (H.Adj w.1) := by
            intro u hu
            rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2⟩
          calc #((Finset.univ : Finset W').filter ((H.induce {x : W | x ≠ v}).Adj w))
              = #((Finset.univ.filter ((H.induce {x : W | x ≠ v}).Adj w)).map
                  ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
            _ ≤ #(Finset.univ.filter (H.Adj w.1)) := Finset.card_le_card hsub
            _ ≤ 3 := hΔ w.1
        obtain ⟨c'⟩ := ih W' (H.induce {x : W | x ≠ v}) hcard' hΔ'
        let Nv : Finset W := Finset.univ.filter (H.Adj v)
        let used : Finset (Fin 4) := Nv.attach.image (fun y =>
          c' ⟨y.1, fun h => H.ne_of_adj (Finset.mem_filter.mp y.2).2 h.symm⟩)
        have hused : #used ≤ 3 := by
          calc #used ≤ #Nv.attach := Finset.card_image_le
            _ = #Nv := Finset.card_attach
            _ ≤ 3 := hΔ v
        have hex : ∃ col : Fin 4, col ∉ used := by
          by_contra hall; push_neg at hall
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 4)) ⊆ used from fun c _ => hall c)
          simp at hle; omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨SimpleGraph.Coloring.mk (fun w => if hw : w = v then col else c' ⟨w, hw⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (H.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol; rw [heq]
          exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol; rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact c'.valid hab
    exact hnot4 (hgreedy (Fintype.card V) V G rfl hdeg3)
  · -- ∃ v with d(v) ≥ 4; remove N(v) ∪ {v}, leaving ≤ 10 vertices, which is 3-colorable!
    push_neg at hdeg3
    obtain ⟨v, hv4⟩ := hdeg3
    let N : Finset V := Finset.univ.filter (G.Adj v)
    let U : Finset V := (Finset.univ \ N).erase v
    have hv_notN : v ∉ N := by simp [N]
    have hcard_U : #U ≤ 10 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      rw [Finset.card_univ] at h1
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notN⟩)]
      change 3 < #N at hv4
      omega
    have hTF_U : (G.induce (U : Set V)).CliqueFree 3 := by
      intro s hs
      apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      refine ⟨?_, by simp [hs.2]⟩
      intro a ha b hb hab
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
    obtain ⟨cU⟩ := tf_le_ten_colorable_three (Fintype.card (U : Set V))
      (by
        have hEq : Fintype.card (U : Set V) = #U := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        omega) (U : Set V) (G.induce (U : Set V)) rfl hTF_U
    apply hnot4
    refine ⟨SimpleGraph.Coloring.mk (fun w =>
      if w ∈ N then 3
      else if hw : w ∈ U then Fin.castLE (by omega : 3 ≤ 4) (cU ⟨w, hw⟩)
      else 0) ?_⟩
    intro a b hab
    by_cases haN : a ∈ N
    · by_cases hbN : b ∈ N
      · exact False.elim (not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp haN).2 hab
          (Finset.mem_filter.mp hbN).2)
      · simp only [haN, ↓reduceIte, hbN]
        by_cases hbU : b ∈ U
        · simp only [hbU, ↓reduceDIte]
          have hlt3 : (cU ⟨b, hbU⟩).1 < 3 := (cU ⟨b, hbU⟩).2
          intro heq
          have hval : (3 : ℕ) = (cU ⟨b, hbU⟩).1 := congrArg Fin.val heq
          omega
        · simp only [hbU, ↓reduceDIte]; decide
    · by_cases hbN : b ∈ N
      · simp only [haN, ↓reduceIte, hbN]
        by_cases haU : a ∈ U
        · simp only [haU, ↓reduceDIte]
          have hlt3 : (cU ⟨a, haU⟩).1 < 3 := (cU ⟨a, haU⟩).2
          intro heq
          have hval : (cU ⟨a, haU⟩).1 = 3 := congrArg Fin.val heq
          omega
        · simp only [haU, ↓reduceDIte]; decide
      · have hav : a ≠ v := fun h => hbN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hab⟩)
        have hbv : b ≠ v := fun h => haN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hab.symm⟩)
        have haU : a ∈ U := Finset.mem_erase.mpr ⟨hav, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haN⟩⟩
        have hbU : b ∈ U := Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbN⟩⟩
        simp only [haN, hbN, ↓reduceIte, haU, hbU, ↓reduceDIte]
        intro heq
        exact cU.valid (show (G.induce (U : Set V)).Adj ⟨a, haU⟩ ⟨b, hbU⟩ from hab)
          (Fin.ext (by simpa using congrArg Fin.val heq))

/-- If `G[R]` is not 3-colorable and `2 * |R| ≤ n`, then `11 ≤ |R|` and `22 ≤ n`. -/
lemma caseA_non3col_R_card_ge_22 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (R : Set V)
    (hR3 : ¬ (G.induce R).Colorable 3) (h2R : 2 * R.ncard ≤ Fintype.card V) :
    11 ≤ R.ncard ∧ 22 ≤ Fintype.card V := by
  classical
  have hTF_R : (G.induce R).CliqueFree 3 := by
    intro s hs
    apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨?_, by simp [hs.2]⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
  have hR_ge11 : 11 ≤ R.ncard := by
    by_contra hlt
    push_neg at hlt
    have hcard_R : Fintype.card R ≤ 10 := by
      have : R.ncard = Fintype.card R := by
        have hRf : R = ((Finset.univ.filter (· ∈ R) : Finset V) : Set V) := by ext x; simp
        conv_lhs => rw [hRf, Set.ncard_coe_finset]
        exact (Fintype.card_subtype (· ∈ R)).symm
      omega
    exact hR3 (tf_le_ten_colorable_three (Fintype.card R) hcard_R R (G.induce R) rfl hTF_R)
  exact ⟨hR_ge11, by omega⟩

/-! ## Section 2: Unified tightened 4-part bounds for any covering neighborhood pair `(u, w)` -/

/-- Exact 4-part edge partition helper for `A = N(u) \ N(w)`, `B = N(w) \ N(u)`,
`C = N(u) ∩ N(w)`, `R = (N(u) ∪ N(w))ᶜ` in a triangle-free graph `G`.
Because `N(u) = A ∪ C` and `N(w) = B ∪ C` are independent sets, every edge of `G` has endpoints
in one of the five disjoint unordered pairs `{A,B}`, `{A,R}`, `{B,R}`, `{C,R}`, `{R,R}`. -/
private lemma four_part_weighted_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u w : V) (xA xB xC xR : ℚ)
    (hA0 : 0 ≤ xA) (hA1 : xA ≤ 1) (hB0 : 0 ≤ xB) (hB1 : xB ≤ 1)
    (hC0 : 0 ≤ xC) (hC1 : xC ≤ 1) (hR0 : 0 ≤ xR) (hR1 : xR ≤ 1) :
    let Nu : Finset V := Finset.univ.filter (G.Adj u)
    let Nw : Finset V := Finset.univ.filter (G.Adj w)
    let Af : Finset V := Nu \ Nw
    let Bf : Finset V := Nw \ Nu
    let Cf : Finset V := Nu ∩ Nw
    let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
    let eAB : ℚ := (∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ)
    let eAR : ℚ := (∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ)
    let eBR : ℚ := (∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ)
    let eCR : ℚ := (∑ c ∈ Cf, #(Rf.filter (G.Adj c)) : ℕ)
    let eR  : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
    (Fintype.card V : ℚ) / 2 ≤ xA * #Af + xB * #Bf + xC * #Cf + xR * #Rf →
    (Fintype.card V : ℚ) ^ 2 <
      50 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xC * xR * eCR + xR * xR * eR) := by
  intro Nu Nw Af Bf Cf Rf eAB eAR eBR eCR eR hmass
  have hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hNw_ind : ∀ a ∈ Nw, ∀ b ∈ Nw, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  let x : V → ℚ := fun z =>
    if z ∈ Af then xA else if z ∈ Bf then xB else if z ∈ Cf then xC else xR
  have hpart_disj1 : Disjoint Af Bf := disjoint_sdiff_sdiff
  have hpart_disj2 : Disjoint (Af ∪ Bf) Cf := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have h1 := Finset.mem_inter.mp hz2
    rcases Finset.mem_union.mp hz1 with hA | hB
    · exact (Finset.mem_sdiff.mp hA).2 h1.2
    · exact (Finset.mem_sdiff.mp hB).2 h1.1
  have hABC_eq : Af ∪ Bf ∪ Cf = Nu ∪ Nw := by
    ext z; simp only [Af, Bf, Cf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hpart_disj3 : Disjoint (Af ∪ Bf ∪ Cf) Rf := by
    rw [hABC_eq]; exact disjoint_sdiff_self_right
  have huniv_eq : Af ∪ Bf ∪ Cf ∪ Rf = Finset.univ := by
    rw [hABC_eq]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hx_A : ∀ z ∈ Af, x z = xA := fun z hz => by simp [x, hz]
  have hx_B : ∀ z ∈ Bf, x z = xB := fun z hz => by
    have hnotA : z ∉ Af := Finset.disjoint_right.mp hpart_disj1 hz
    simp [x, hnotA, hz]
  have hx_C : ∀ z ∈ Cf, x z = xC := fun z hz => by
    have hnotAB : z ∉ Af ∪ Bf := Finset.disjoint_right.mp hpart_disj2 hz
    simp only [Finset.mem_union, not_or] at hnotAB
    simp [x, hnotAB.1, hnotAB.2, hz]
  have hx_R : ∀ z ∈ Rf, x z = xR := fun z hz => by
    have hnotABC : z ∉ Af ∪ Bf ∪ Cf := Finset.disjoint_right.mp hpart_disj3 hz
    simp only [Finset.mem_union, not_or] at hnotABC
    simp [x, hnotABC.1.1, hnotABC.1.2, hnotABC.2]
  have hsum_split : ∀ f : V → ℚ,
      ∑ z : V, f z = (∑ z ∈ Af, f z) + (∑ z ∈ Bf, f z) + (∑ z ∈ Cf, f z) + (∑ z ∈ Rf, f z) := by
    intro f
    rw [← huniv_eq, Finset.sum_union hpart_disj3, Finset.sum_union hpart_disj2,
      Finset.sum_union hpart_disj1]
  have hsum_x : ∑ z : V, x z = xA * #Af + xB * #Bf + xC * #Cf + xR * #Rf := by
    rw [hsum_split x]
    have h1 : ∑ z ∈ Af, x z = xA * #Af := by rw [Finset.sum_congr rfl hx_A]; simp [mul_comm]
    have h2 : ∑ z ∈ Bf, x z = xB * #Bf := by rw [Finset.sum_congr rfl hx_B]; simp [mul_comm]
    have h3 : ∑ z ∈ Cf, x z = xC * #Cf := by rw [Finset.sum_congr rfl hx_C]; simp [mul_comm]
    have h4 : ∑ z ∈ Rf, x z = xR * #Rf := by rw [Finset.sum_congr rfl hx_R]; simp [mul_comm]
    rw [h1, h2, h3, h4]
  have hcross_sym : ∀ S T : Finset V,
      (∑ s ∈ S, #(T.filter (G.Adj s)) : ℕ) = (∑ t ∈ T, #(S.filter (G.Adj t)) : ℕ) := by
    intro S T
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : G.Adj s t
    · simp [h, h.symm]
    · have h' : ¬ G.Adj t s := fun ht => h ht.symm
      simp [h, h']
  have hpair_sum : ∀ (S T : Finset V) (cS cT : ℚ),
      (∀ s ∈ S, x s = cS) → (∀ t ∈ T, x t = cT) →
      (∑ s ∈ S, ∑ t ∈ T, if G.Adj s t then x s * x t else 0) =
        cS * cT * ((∑ s ∈ S, #(T.filter (G.Adj s)) : ℕ) : ℚ) := by
    intro S T cS cT hS hT
    calc ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then x s * x t else 0)
        = ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then cS * cT else 0) := by
          refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
          rw [hS s hs, hT t ht]
      _ = ∑ s ∈ S, cS * cT * (#(T.filter (G.Adj s)) : ℚ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = cS * cT * ((∑ s ∈ S, #(T.filter (G.Adj s)) : ℕ) : ℚ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
  have hzero_pair : ∀ (S T : Finset V), (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
      (∑ s ∈ S, ∑ t ∈ T, if G.Adj s t then x s * x t else 0) = 0 := by
    intro S T hno
    exact Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => by simp [hno s hs t ht]
  have hAf_sub : Af ⊆ Nu := Finset.sdiff_subset
  have hCf_sub_u : Cf ⊆ Nu := Finset.inter_subset_left
  have hBf_sub : Bf ⊆ Nw := Finset.sdiff_subset
  have hCf_sub_w : Cf ⊆ Nw := Finset.inter_subset_right
  have hedge_sum :
      (∑ s : V, ∑ t : V, if G.Adj s t then x s * x t else 0) =
        2 * (xA * xB * eAB + xA * xR * eAR + xB * xR * eBR + xC * xR * eCR + xR * xR * eR) := by
    rw [hsum_split]
    have hexp : ∀ S : Finset V,
        (∑ s ∈ S, ∑ t : V, if G.Adj s t then x s * x t else 0) =
          (∑ s ∈ S, ∑ t ∈ Af, if G.Adj s t then x s * x t else 0) +
          (∑ s ∈ S, ∑ t ∈ Bf, if G.Adj s t then x s * x t else 0) +
          (∑ s ∈ S, ∑ t ∈ Cf, if G.Adj s t then x s * x t else 0) +
          (∑ s ∈ S, ∑ t ∈ Rf, if G.Adj s t then x s * x t else 0) := by
      intro S
      simp_rw [hsum_split (fun t => if G.Adj _ t then x _ * x t else 0), Finset.sum_add_distrib]
    rw [hexp Af, hexp Bf, hexp Cf, hexp Rf]
    rw [hzero_pair Af Af (fun s hs t ht => hNu_ind s (hAf_sub hs) t (hAf_sub ht)),
        hzero_pair Af Cf (fun s hs t ht => hNu_ind s (hAf_sub hs) t (hCf_sub_u ht)),
        hzero_pair Cf Af (fun s hs t ht => hNu_ind s (hCf_sub_u hs) t (hAf_sub ht)),
        hzero_pair Cf Cf (fun s hs t ht => hNu_ind s (hCf_sub_u hs) t (hCf_sub_u ht)),
        hzero_pair Bf Bf (fun s hs t ht => hNw_ind s (hBf_sub hs) t (hBf_sub ht)),
        hzero_pair Bf Cf (fun s hs t ht => hNw_ind s (hBf_sub hs) t (hCf_sub_w ht)),
        hzero_pair Cf Bf (fun s hs t ht => hNw_ind s (hCf_sub_w hs) t (hBf_sub ht))]
    rw [hpair_sum Af Bf xA xB hx_A hx_B, hpair_sum Bf Af xB xA hx_B hx_A,
        hpair_sum Af Rf xA xR hx_A hx_R, hpair_sum Rf Af xR xA hx_R hx_A,
        hpair_sum Bf Rf xB xR hx_B hx_R, hpair_sum Rf Bf xR xB hx_R hx_B,
        hpair_sum Cf Rf xC xR hx_C hx_R, hpair_sum Rf Cf xR xC hx_R hx_C,
        hpair_sum Rf Rf xR xR hx_R hx_R]
    have hBA : ((∑ b ∈ Bf, #(Af.filter (G.Adj b)) : ℕ) : ℚ) = eAB := by
      dsimp only [eAB]; exact_mod_cast (hcross_sym Af Bf).symm
    have hRA : ((∑ z ∈ Rf, #(Af.filter (G.Adj z)) : ℕ) : ℚ) = eAR := by
      dsimp only [eAR]; exact_mod_cast (hcross_sym Af Rf).symm
    have hRB : ((∑ z ∈ Rf, #(Bf.filter (G.Adj z)) : ℕ) : ℚ) = eBR := by
      dsimp only [eBR]; exact_mod_cast (hcross_sym Bf Rf).symm
    have hRC : ((∑ z ∈ Rf, #(Cf.filter (G.Adj z)) : ℕ) : ℚ) = eCR := by
      dsimp only [eCR]; exact_mod_cast (hcross_sym Cf Rf).symm
    rw [hBA, hRA, hRB, hRC]
    dsimp only [eAB, eAR, eBR, eCR, eR]
    ring
  by_contra hle
  push_neg at hle
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp [x]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hspar := fractional_sparse_half_half G x hbox (by rw [hsum_x]; exact hmass)
    (by rw [hedge_sum]; linarith)
  rcases hspar with ⟨V', hV1, hV2⟩
  exact absurd (hH V' hV1) (not_lt.mpr hV2)

/-- Pure rational algebraic core of `pair_H1_tight_bounds` (from the 8 four-part cuts to the 9 tightened bounds). -/
private lemma pair_H1_tight_alg
    {nq aq bq cq rq duq dwq uq eq_tot eAB eAR eBR eCR eR : ℚ}
    (hn_pos : 0 < nq)
    (hetot_eq : eAB + eAR + eBR + eCR + eR = eq_tot)
    (hdu_eq : aq + cq = duq) (hdw_eq : bq + cq = dwq)
    (huq_eq : aq + bq + cq = uq) (htot_eq : uq + rq = nq)
    (hcov_q : nq ≤ 2 * uq) (hdu_lt : 1000 * duq < 347 * nq) (hdw_lt : 1000 * dwq < 347 * nq)
    (h9e_q : 9 * eq_tot ≤ nq ^ 2)
    (haq_pos : 0 < aq) (hbq_pos : 0 < bq) (hcq_nn : 0 ≤ cq) (hrq_pos : 0 < rq)
    (heAB_nn : 0 ≤ eAB) (heCR_nn : 0 ≤ eCR)
    (hcut_AB_u : bq * nq ^ 2 < 25 * (nq - 2 * duq) * eAB)
    (hcut_AB_w : aq * nq ^ 2 < 25 * (nq - 2 * dwq) * eAB)
    (hcomp_floor_u : (nq / 2 - duq) * (eAR + eCR) + (nq / 2 - duq) ^ 2 / rq * eR > rq * nq ^ 2 / 50)
    (hcomp_floor_b : (nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR > rq * nq ^ 2 / 50)
    (hcomp_floor_w : (nq / 2 - dwq) * (eBR + eCR) + (nq / 2 - dwq) ^ 2 / rq * eR > rq * nq ^ 2 / 50)
    (hcomp_floor_a : (nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR > rq * nq ^ 2 / 50)
    (hcut5 : (nq / 2 - rq) * eAR + aq * eR > aq * nq ^ 2 / 50)
    (hcut6 : (nq / 2 - rq) * eBR + bq * eR > bq * nq ^ 2 / 50) :
    23 * uq < 14 * nq ∧
    1000 * cq < 175 * nq ∧
    1000 * duq < 338 * nq ∧
    1000 * dwq < 338 * nq ∧
    162 * nq < 1000 * aq ∧
    162 * nq < 1000 * bq ∧
    nq ^ 2 < 50 * eAB ∧
    225 * eAB < 7 * nq ^ 2 ∧
    nq ^ 2 < 250 * eR := by
  have heAB_gt : nq ^ 2 < 50 * eAB := by
    have hle : nq - 2 * duq ≤ 2 * bq := by linarith only [hdu_eq, huq_eq, hcov_q]
    have h1 : bq * nq ^ 2 < 50 * bq * eAB := by nlinarith only [hcut_AB_u, hle, heAB_nn]
    nlinarith only [h1, hbq_pos]
  have h1_u : (nq / 2 - duq) > 0 := by linarith only [hdu_lt, hn_pos]
  have h1_b : (nq / 2 - bq) > 0 := by linarith only [hdw_eq, hdw_lt, hcq_nn, hn_pos]
  have h1_w : (nq / 2 - dwq) > 0 := by linarith only [hdw_lt, hn_pos]
  have h1_a : (nq / 2 - aq) > 0 := by linarith only [hdu_eq, hdu_lt, hcq_nn, hn_pos]
  have hdiv_step : ∀ {d x y : ℚ}, 0 < d → d * x + d ^ 2 / rq * y > rq * nq ^ 2 / 50 →
      x + d / rq * y > rq * nq ^ 2 / (50 * d) := by
    intro d x y hd hlt
    have h := div_lt_div_of_pos_right hlt hd
    have hL : (d * x + d ^ 2 / rq * y) / d = x + d / rq * y := by
      apply mul_right_cancel₀ (ne_of_gt hd)
      rw [div_mul_cancel₀ _ (ne_of_gt hd)]; ring
    have hR : (rq * nq ^ 2 / 50) / d = rq * nq ^ 2 / (50 * d) := div_div _ _ _
    linarith only [h, hL, hR]
  have hdiv_u := hdiv_step h1_u hcomp_floor_u
  have hdiv_b := hdiv_step h1_b hcomp_floor_b
  have hdiv_w := hdiv_step h1_w hcomp_floor_w
  have hdiv_a := hdiv_step h1_a hcomp_floor_a
  have hsum_tu : (nq / 2 - duq) + (nq / 2 - bq) = rq := by linarith only [hdu_eq, huq_eq, htot_eq]
  have hsum_tw : (nq / 2 - dwq) + (nq / 2 - aq) = rq := by linarith only [hdw_eq, huq_eq, htot_eq]
  have hfr_u : (nq / 2 - duq) / rq + (nq / 2 - bq) / rq = 1 := by
    rw [← add_div, hsum_tu, div_self (ne_of_gt hrq_pos)]
  have hfr_w : (nq / 2 - dwq) / rq + (nq / 2 - aq) / rq = 1 := by
    rw [← add_div, hsum_tw, div_self (ne_of_gt hrq_pos)]
  have he_sub_u50 : eq_tot - eAB >
      rq * nq ^ 2 / (50 * (nq / 2 - duq)) + rq * nq ^ 2 / (50 * (nq / 2 - bq)) := by
    have heq_l : (eAR + eCR) + (nq / 2 - duq) / rq * eR + (eBR + (nq / 2 - bq) / rq * eR) = eq_tot - eAB := by
      calc (eAR + eCR) + (nq / 2 - duq) / rq * eR + (eBR + (nq / 2 - bq) / rq * eR)
          = eAR + eBR + eCR + ((nq / 2 - duq) / rq + (nq / 2 - bq) / rq) * eR := by ring
        _ = eAR + eBR + eCR + 1 * eR := by rw [hfr_u]
        _ = eq_tot - eAB := by linarith only [hetot_eq]
    linarith only [hdiv_u, hdiv_b, heq_l]
  have he_minus_eAB : 2 * nq ^ 2 < 25 * (eq_tot - eAB) := by
    have hamhm : 4 ≤ rq / (nq / 2 - duq) + rq / (nq / 2 - bq) := by
      rw [← sub_nonneg]
      have hid : rq / (nq / 2 - duq) + rq / (nq / 2 - bq) - 4 =
          ((nq / 2 - duq) - (nq / 2 - bq)) ^ 2 / ((nq / 2 - duq) * (nq / 2 - bq)) := by
        have hden : (nq / 2 - duq) * (nq / 2 - bq) ≠ 0 := mul_ne_zero (ne_of_gt h1_u) (ne_of_gt h1_b)
        apply mul_right_cancel₀ hden
        have h1' : rq / (nq / 2 - duq) * ((nq / 2 - duq) * (nq / 2 - bq)) = rq * (nq / 2 - bq) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt h1_u)]
        have h2' : rq / (nq / 2 - bq) * ((nq / 2 - duq) * (nq / 2 - bq)) = rq * (nq / 2 - duq) := by
          rw [mul_comm (nq / 2 - duq), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt h1_b)]
        rw [sub_mul, add_mul, h1', h2', div_mul_cancel₀ _ hden, ← hsum_tu]; ring
      rw [hid]; exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h1_u) (le_of_lt h1_b))
    have hscale : 4 * (nq ^ 2 / 50) ≤
        rq * nq ^ 2 / (50 * (nq / 2 - duq)) + rq * nq ^ 2 / (50 * (nq / 2 - bq)) := by
      have heq1 : rq * nq ^ 2 / (50 * (nq / 2 - duq)) + rq * nq ^ 2 / (50 * (nq / 2 - bq)) =
          (rq / (nq / 2 - duq) + rq / (nq / 2 - bq)) * (nq ^ 2 / 50) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [heq1]; exact mul_le_mul_of_nonneg_right hamhm (div_nonneg (sq_nonneg nq) (by norm_num))
    linarith only [he_sub_u50, hscale]
  have heAB_lt : 225 * eAB < 7 * nq ^ 2 := by linarith only [h9e_q, he_minus_eAB]
  have hP1 : 0 < 64 * bq * duq - 23 * bq * nq - 18 * duq ^ 2 - 14 * duq * nq + 7 * nq ^ 2 := by
    have h2 : rq * nq ^ 2 / (50 * (nq / 2 - duq)) = rq * nq ^ 2 / (25 * (nq - 2 * duq)) := by congr 1; ring
    have h3 : rq * nq ^ 2 / (50 * (nq / 2 - bq)) = rq * nq ^ 2 / (25 * (nq - 2 * bq)) := by congr 1; ring
    have hAB_div : eAB > bq * nq ^ 2 / (25 * (nq - 2 * duq)) :=
      (div_lt_iff₀ (by linarith only [h1_u])).mpr (by linarith only [hcut_AB_u])
    have he_lb : eq_tot > (bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq)) +
        rq * nq ^ 2 / (25 * (nq - 2 * bq)) := by
      have hadd : (bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq)) =
          bq * nq ^ 2 / (25 * (nq - 2 * duq)) + rq * nq ^ 2 / (25 * (nq - 2 * duq)) := by ring
      linarith only [he_sub_u50, h2, h3, hAB_div, hadd]
    have hpos_den : (0 : ℚ) < 25 * (nq - 2 * duq) * (nq - 2 * bq) :=
      mul_pos (by linarith only [h1_u]) (by linarith only [h1_b])
    have hmul := mul_lt_mul_of_pos_left he_lb hpos_den
    have hne1 : 25 * (nq - 2 * duq) ≠ 0 := by linarith only [h1_u]
    have hne2 : 25 * (nq - 2 * bq) ≠ 0 := by linarith only [h1_b]
    have hsimp_r : 25 * (nq - 2 * duq) * (nq - 2 * bq) *
        ((bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq)) + rq * nq ^ 2 / (25 * (nq - 2 * bq))) =
        nq ^ 2 * ((nq - duq) * (nq - 2 * bq) + rq * (nq - 2 * duq)) := by
      have ha1 : 25 * (nq - 2 * duq) * (nq - 2 * bq) * ((bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq))) =
          (nq - 2 * bq) * ((bq + rq) * nq ^ 2) := by
        calc 25 * (nq - 2 * duq) * (nq - 2 * bq) * ((bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq)))
            = (nq - 2 * bq) * (((bq + rq) * nq ^ 2 / (25 * (nq - 2 * duq))) * (25 * (nq - 2 * duq))) := by ring
          _ = (nq - 2 * bq) * ((bq + rq) * nq ^ 2) := by rw [div_mul_cancel₀ _ hne1]
      have ha2 : 25 * (nq - 2 * duq) * (nq - 2 * bq) * (rq * nq ^ 2 / (25 * (nq - 2 * bq))) =
          (nq - 2 * duq) * (rq * nq ^ 2) := by
        calc 25 * (nq - 2 * duq) * (nq - 2 * bq) * (rq * nq ^ 2 / (25 * (nq - 2 * bq)))
            = (nq - 2 * duq) * ((rq * nq ^ 2 / (25 * (nq - 2 * bq))) * (25 * (nq - 2 * bq))) := by ring
          _ = (nq - 2 * duq) * (rq * nq ^ 2) := by rw [div_mul_cancel₀ _ hne2]
      have hbr : bq + rq = nq - duq := by linarith only [hdu_eq, huq_eq, htot_eq]
      rw [mul_add, ha1, ha2, hbr]; ring
    have hLP_u : nq ^ 2 * ((nq - duq) * (nq - 2 * bq) + rq * (nq - 2 * duq)) <
        25 * (nq - 2 * duq) * (nq - 2 * bq) * eq_tot := by linarith only [hmul, hsimp_r]
    have h9 := mul_le_mul_of_nonneg_left h9e_q (le_of_lt hpos_den)
    have hmul9 : 9 * nq ^ 2 * ((nq - duq) * (nq - 2 * bq) + rq * (nq - 2 * duq)) <
        25 * (nq - 2 * duq) * (nq - 2 * bq) * nq ^ 2 := by nlinarith only [hLP_u, h9]
    have hcancel : 9 * ((nq - duq) * (nq - 2 * bq) + rq * (nq - 2 * duq)) <
        25 * (nq - 2 * duq) * (nq - 2 * bq) := by
      have hn2 : (0 : ℚ) < nq ^ 2 := sq_pos_of_pos hn_pos
      nlinarith only [hmul9, hn2]
    have hP1_id : 25 * (nq - 2 * duq) * (nq - 2 * bq) -
        9 * ((nq - duq) * (nq - 2 * bq) + rq * (nq - 2 * duq)) =
        64 * bq * duq - 23 * bq * nq - 18 * duq ^ 2 - 14 * duq * nq + 7 * nq ^ 2 := by
      have hr_eq : rq = nq - duq - bq := by linarith only [hdu_eq, huq_eq, htot_eq]
      rw [hr_eq]; ring
    linarith only [hcancel, hP1_id]
  have hP2 : 0 < 64 * aq * dwq - 23 * aq * nq - 18 * dwq ^ 2 - 14 * dwq * nq + 7 * nq ^ 2 := by
    have he_sub_w50 : eq_tot - eAB >
        rq * nq ^ 2 / (50 * (nq / 2 - dwq)) + rq * nq ^ 2 / (50 * (nq / 2 - aq)) := by
      have heq_l : (eBR + eCR) + (nq / 2 - dwq) / rq * eR + (eAR + (nq / 2 - aq) / rq * eR) = eq_tot - eAB := by
        calc (eBR + eCR) + (nq / 2 - dwq) / rq * eR + (eAR + (nq / 2 - aq) / rq * eR)
            = eAR + eBR + eCR + ((nq / 2 - dwq) / rq + (nq / 2 - aq) / rq) * eR := by ring
          _ = eAR + eBR + eCR + 1 * eR := by rw [hfr_w]
          _ = eq_tot - eAB := by linarith only [hetot_eq]
      linarith only [hdiv_w, hdiv_a, heq_l]
    have h2 : rq * nq ^ 2 / (50 * (nq / 2 - dwq)) = rq * nq ^ 2 / (25 * (nq - 2 * dwq)) := by congr 1; ring
    have h3 : rq * nq ^ 2 / (50 * (nq / 2 - aq)) = rq * nq ^ 2 / (25 * (nq - 2 * aq)) := by congr 1; ring
    have hAB_div : eAB > aq * nq ^ 2 / (25 * (nq - 2 * dwq)) :=
      (div_lt_iff₀ (by linarith only [h1_w])).mpr (by linarith only [hcut_AB_w])
    have he_lb : eq_tot > (aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq)) +
        rq * nq ^ 2 / (25 * (nq - 2 * aq)) := by
      have hadd : (aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq)) =
          aq * nq ^ 2 / (25 * (nq - 2 * dwq)) + rq * nq ^ 2 / (25 * (nq - 2 * dwq)) := by ring
      linarith only [he_sub_w50, h2, h3, hAB_div, hadd]
    have hpos_den : (0 : ℚ) < 25 * (nq - 2 * dwq) * (nq - 2 * aq) :=
      mul_pos (by linarith only [h1_w]) (by linarith only [h1_a])
    have hmul := mul_lt_mul_of_pos_left he_lb hpos_den
    have hne1 : 25 * (nq - 2 * dwq) ≠ 0 := by linarith only [h1_w]
    have hne2 : 25 * (nq - 2 * aq) ≠ 0 := by linarith only [h1_a]
    have hsimp_r : 25 * (nq - 2 * dwq) * (nq - 2 * aq) *
        ((aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq)) + rq * nq ^ 2 / (25 * (nq - 2 * aq))) =
        nq ^ 2 * ((nq - dwq) * (nq - 2 * aq) + rq * (nq - 2 * dwq)) := by
      have ha1 : 25 * (nq - 2 * dwq) * (nq - 2 * aq) * ((aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq))) =
          (nq - 2 * aq) * ((aq + rq) * nq ^ 2) := by
        calc 25 * (nq - 2 * dwq) * (nq - 2 * aq) * ((aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq)))
            = (nq - 2 * aq) * (((aq + rq) * nq ^ 2 / (25 * (nq - 2 * dwq))) * (25 * (nq - 2 * dwq))) := by ring
          _ = (nq - 2 * aq) * ((aq + rq) * nq ^ 2) := by rw [div_mul_cancel₀ _ hne1]
      have ha2 : 25 * (nq - 2 * dwq) * (nq - 2 * aq) * (rq * nq ^ 2 / (25 * (nq - 2 * aq))) =
          (nq - 2 * dwq) * (rq * nq ^ 2) := by
        calc 25 * (nq - 2 * dwq) * (nq - 2 * aq) * (rq * nq ^ 2 / (25 * (nq - 2 * aq)))
            = (nq - 2 * dwq) * ((rq * nq ^ 2 / (25 * (nq - 2 * aq))) * (25 * (nq - 2 * aq))) := by ring
          _ = (nq - 2 * dwq) * (rq * nq ^ 2) := by rw [div_mul_cancel₀ _ hne2]
      have har : aq + rq = nq - dwq := by linarith only [hdw_eq, huq_eq, htot_eq]
      rw [mul_add, ha1, ha2, har]; ring
    have hLP_w : nq ^ 2 * ((nq - dwq) * (nq - 2 * aq) + rq * (nq - 2 * dwq)) <
        25 * (nq - 2 * dwq) * (nq - 2 * aq) * eq_tot := by linarith only [hmul, hsimp_r]
    have h9 := mul_le_mul_of_nonneg_left h9e_q (le_of_lt hpos_den)
    have hcancel : 9 * ((nq - dwq) * (nq - 2 * aq) + rq * (nq - 2 * dwq)) <
        25 * (nq - 2 * dwq) * (nq - 2 * aq) := by
      have hn2 : (0 : ℚ) < nq ^ 2 := sq_pos_of_pos hn_pos
      nlinarith only [hLP_w, h9, hn2]
    have hP2_id : 25 * (nq - 2 * dwq) * (nq - 2 * aq) -
        9 * ((nq - dwq) * (nq - 2 * aq) + rq * (nq - 2 * dwq)) =
        64 * aq * dwq - 23 * aq * nq - 18 * dwq ^ 2 - 14 * dwq * nq + 7 * nq ^ 2 := by
      have hr_eq : rq = nq - dwq - aq := by linarith only [hdw_eq, huq_eq, htot_eq]
      rw [hr_eq]; ring
    linarith only [hcancel, hP2_id]
  have hdu_338 : 1000 * duq < 338 * nq := by
    have hneg_c : 64 * duq - 23 * nq < 0 := by linarith only [hdu_lt, hn_pos]
    have hb_ge : nq / 2 - duq ≤ bq := by linarith only [hdu_eq, huq_eq, hcov_q]
    have hquad : 0 < -164 * duq ^ 2 + 82 * duq * nq - 9 * nq ^ 2 := by
      have hmul : (64 * duq - 23 * nq) * bq ≤ (64 * duq - 23 * nq) * (nq / 2 - duq) :=
        mul_le_mul_of_nonpos_left hb_ge (le_of_lt hneg_c)
      have hid : 2 * ((64 * duq - 23 * nq) * (nq / 2 - duq) - 18 * duq ^ 2 - 14 * duq * nq + 7 * nq ^ 2) =
          -164 * duq ^ 2 + 82 * duq * nq - 9 * nq ^ 2 := by ring
      linarith only [hP1, hmul, hid]
    by_contra hge; push_neg at hge
    set t : ℚ := duq - 338 / 1000 * nq
    have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hge]
    have hid : -164 * duq ^ 2 + 82 * duq * nq - 9 * nq ^ 2 =
        -(1251 / 62500 : ℚ) * nq ^ 2 - (3608 / 125 : ℚ) * nq * t - 164 * t ^ 2 := by
      have : duq = t + 338 / 1000 * nq := by dsimp [t]; ring
      rw [this]; ring
    have hn2 : 0 < nq ^ 2 := sq_pos_of_pos hn_pos
    have hnt : 0 ≤ nq * t := mul_nonneg (le_of_lt hn_pos) ht0
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [hquad, hid, hn2, hnt, ht2]
  have hdw_338 : 1000 * dwq < 338 * nq := by
    have hneg_c : 64 * dwq - 23 * nq < 0 := by linarith only [hdw_lt, hn_pos]
    have ha_ge : nq / 2 - dwq ≤ aq := by linarith only [hdw_eq, huq_eq, hcov_q]
    have hquad : 0 < -164 * dwq ^ 2 + 82 * dwq * nq - 9 * nq ^ 2 := by
      have hmul : (64 * dwq - 23 * nq) * aq ≤ (64 * dwq - 23 * nq) * (nq / 2 - dwq) :=
        mul_le_mul_of_nonpos_left ha_ge (le_of_lt hneg_c)
      have hid : 2 * ((64 * dwq - 23 * nq) * (nq / 2 - dwq) - 18 * dwq ^ 2 - 14 * dwq * nq + 7 * nq ^ 2) =
          -164 * dwq ^ 2 + 82 * dwq * nq - 9 * nq ^ 2 := by ring
      linarith only [hP2, hmul, hid]
    by_contra hge; push_neg at hge
    set t : ℚ := dwq - 338 / 1000 * nq
    have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hge]
    have hid : -164 * dwq ^ 2 + 82 * dwq * nq - 9 * nq ^ 2 =
        -(1251 / 62500 : ℚ) * nq ^ 2 - (3608 / 125 : ℚ) * nq * t - 164 * t ^ 2 := by
      have : dwq = t + 338 / 1000 * nq := by dsimp [t]; ring
      rw [this]; ring
    have hn2 : 0 < nq ^ 2 := sq_pos_of_pos hn_pos
    have hnt : 0 ≤ nq * t := mul_nonneg (le_of_lt hn_pos) ht0
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [hquad, hid, hn2, hnt, ht2]
  have hA_162 : 162 * nq < 1000 * aq := by linarith only [hdw_eq, huq_eq, hcov_q, hdw_338]
  have hB_162 : 162 * nq < 1000 * bq := by linarith only [hdu_eq, huq_eq, hcov_q, hdu_338]
  have hsumP_id : 0 < (uq - nq) * (23 * uq - 14 * nq) - 41 * (aq - bq) ^ 2 -
      41 * cq ^ 2 - 9 * cq * (2 * uq - nq) := by
    have hP1' : 0 < 64 * bq * (aq + cq) - 23 * bq * nq - 18 * (aq + cq) ^ 2 -
        14 * (aq + cq) * nq + 7 * nq ^ 2 := by rwa [hdu_eq]
    have hP2' : 0 < 64 * aq * (bq + cq) - 23 * aq * nq - 18 * (bq + cq) ^ 2 -
        14 * (bq + cq) * nq + 7 * nq ^ 2 := by rwa [hdw_eq]
    have hid : (64 * bq * (aq + cq) - 23 * bq * nq - 18 * (aq + cq) ^ 2 -
        14 * (aq + cq) * nq + 7 * nq ^ 2) +
        (64 * aq * (bq + cq) - 23 * aq * nq - 18 * (bq + cq) ^ 2 -
        14 * (bq + cq) * nq + 7 * nq ^ 2) =
        ((aq + bq + cq) - nq) * (23 * (aq + bq + cq) - 14 * nq) - 41 * (aq - bq) ^ 2 -
        41 * cq ^ 2 - 9 * cq * (2 * (aq + bq + cq) - nq) := by ring
    rw [← huq_eq]; linarith only [hP1', hP2', hid]
  have hC_175 : 1000 * cq < 175 * nq := by
    by_contra hge; push_neg at hge
    have hneg : (uq - nq) * (23 * uq - 14 * nq) ≤ (5 / 4 : ℚ) * nq ^ 2 := by
      have hid : (5 / 4 : ℚ) * nq ^ 2 - (uq - nq) * (23 * uq - 14 * nq) =
          (2 * uq - nq) * (51 * nq - 46 * uq) / 4 := by ring
      have h1 : 0 ≤ 2 * uq - nq := by linarith only [hcov_q]
      have h2 : 0 ≤ 51 * nq - 46 * uq := by linarith only [hdu_eq, hdw_eq, huq_eq, hdu_lt, hdw_lt, hcq_nn, hn_pos]
      have h3 : 0 ≤ (2 * uq - nq) * (51 * nq - 46 * uq) / 4 := div_nonneg (mul_nonneg h1 h2) (by norm_num)
      linarith only [hid, h3]
    have h41 : (5 / 4 : ℚ) * nq ^ 2 < 41 * cq ^ 2 := by
      have hsq : (7 / 40 * nq) ^ 2 ≤ cq ^ 2 := by nlinarith only [hge, hn_pos]
      have hn2 : 0 < nq ^ 2 := sq_pos_of_pos hn_pos
      nlinarith only [hsq, hn2]
    have h9c : 0 ≤ cq * (2 * uq - nq) := mul_nonneg hcq_nn (by linarith only [hcov_q])
    linarith only [hsumP_id, hneg, h41, h9c, sq_nonneg (aq - bq)]
  have hU_23 : 23 * uq < 14 * nq := by
    by_contra hge; push_neg at hge
    have h1 : uq - nq < 0 := by linarith only [htot_eq, hrq_pos]
    have h2 : 0 ≤ 23 * uq - 14 * nq := by linarith only [hge]
    have h3 : (uq - nq) * (23 * uq - 14 * nq) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt h1) h2
    have h9c : 0 ≤ cq * (2 * uq - nq) := mul_nonneg hcq_nn (by linarith only [hcov_q])
    linarith only [hsumP_id, h3, h9c, sq_nonneg (aq - bq), sq_nonneg cq]
  have h80u_18c : 80 * uq + 18 * cq < 49 * nq := by
    by_contra hge; push_neg at hge
    set u0 : ℚ := (49 * nq - 18 * cq) / 80
    have hu_ge : u0 ≤ uq := by dsimp [u0]; linarith only [hge]
    have hdec : (uq - nq) * (23 * uq - 14 * nq) - 9 * cq * (2 * uq - nq) ≤
        (u0 - nq) * (23 * u0 - 14 * nq) - 9 * cq * (2 * u0 - nq) := by
      have hid : ((uq - nq) * (23 * uq - 14 * nq) - 9 * cq * (2 * uq - nq)) -
          ((u0 - nq) * (23 * u0 - 14 * nq) - 9 * cq * (2 * u0 - nq)) =
          (uq - u0) * (23 * (uq + u0) - 37 * nq - 18 * cq) := by ring
      have hslope : 23 * (uq + u0) - 37 * nq - 18 * cq ≤ 0 := by dsimp [u0]; linarith only [hU_23, hcq_nn, hn_pos]
      have hnp : (uq - u0) * (23 * (uq + u0) - 37 * nq - 18 * cq) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu_ge]) hslope
      linarith only [hid, hnp]
    have hat0 : (u0 - nq) * (23 * u0 - 14 * nq) - 41 * cq ^ 2 - 9 * cq * (2 * u0 - nq) < 0 := by
      have hid : (u0 - nq) * (23 * u0 - 14 * nq) - 41 * cq ^ 2 - 9 * cq * (2 * u0 - nq) =
          -(229028 * cq ^ 2 + 252 * cq * nq + 217 * nq ^ 2) / 6400 := by
        dsimp [u0]; ring
      rw [hid]
      have hn2 : 0 < nq ^ 2 := sq_pos_of_pos hn_pos
      have hc2 : 0 ≤ cq ^ 2 := sq_nonneg cq
      have hcn : 0 ≤ cq * nq := mul_nonneg hcq_nn (le_of_lt hn_pos)
      linarith only [hn2, hc2, hcn]
    linarith only [hsumP_id, hdec, hat0, sq_nonneg (aq - bq)]
  have heR_gt : nq ^ 2 < 250 * eR := by
    have heARBR : eAR + eBR ≤ eq_tot - eAB - eR := by linarith only [hetot_eq, heCR_nn]
    have hnr_nn : 0 ≤ nq / 2 - rq := by linarith only [htot_eq, hcov_q]
    have hrem : (nq / 2 - rq) * (eq_tot - eAB - eR) + (aq + bq) * eR > (aq + bq) * nq ^ 2 / 50 := by
      have := mul_le_mul_of_nonneg_left heARBR hnr_nn
      linarith only [hcut5, hcut6, this]
    have hbound_e : eq_tot - eAB < 41 / 450 * nq ^ 2 := by linarith only [h9e_q, heAB_gt]
    have hstep : (nq / 2 - cq) * eR > (41 * nq - 64 * uq - 18 * cq) * nq ^ 2 / 900 := by
      have hmul_e : (nq / 2 - rq) * (eq_tot - eAB) ≤ (nq / 2 - rq) * (41 / 450 * nq ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hbound_e) hnr_nn
      have hid_l : (nq / 2 - rq) * (eq_tot - eAB - eR) + (aq + bq) * eR =
          (nq / 2 - rq) * (eq_tot - eAB) + (nq / 2 - cq) * eR := by
        linear_combination eR * (huq_eq + htot_eq)
      have hid_r : (aq + bq) * nq ^ 2 / 50 - (nq / 2 - rq) * (41 / 450 * nq ^ 2) =
          (41 * nq - 64 * uq - 18 * cq) * nq ^ 2 / 900 := by
        linear_combination nq ^ 2 / 50 * huq_eq + 41 / 450 * nq ^ 2 * htot_eq
      linarith only [hrem, hmul_e, hid_l, hid_r]
    have hcomp : (nq / 2 - cq) * nq ^ 2 / 250 < (41 * nq - 64 * uq - 18 * cq) * nq ^ 2 / 900 := by
      have h1 : 0 < (49 * nq - 80 * uq - 18 * cq) * nq ^ 2 :=
        mul_pos (by linarith only [h80u_18c]) (sq_pos_of_pos hn_pos)
      have hid : (41 * nq - 64 * uq - 18 * cq) * nq ^ 2 / 900 - (nq / 2 - cq) * nq ^ 2 / 250 =
          (49 * nq - 80 * uq - 18 * cq) * nq ^ 2 / 1125 := by ring
      linarith only [h1, hid]
    have hpos_c : 0 < nq / 2 - cq := by linarith only [hC_175, hn_pos]
    nlinarith only [hstep, hcomp, hpos_c]
  exact ⟨hU_23, hC_175, hdu_338, hdw_338, hA_162, hB_162, heAB_gt, heAB_lt, heR_gt⟩

set_option maxHeartbeats 800000 in
/-- Unified tightened bounds for ANY vertex pair `(u, w)` with `2 * |N(u) ∪ N(w)| ≥ n`
under `9 * e ≤ n ^ 2` and `1000 * α(G) < 347 * n` (works for both Case A non-adjacent pairs
and heavy edges `u ~ w`). -/
lemma pair_H1_tight_bounds {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let B := G.neighborSet w \ G.neighborSet u
    let C := G.neighborSet u ∩ G.neighborSet w
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
    1000 * C.ncard < 175 * n ∧
    1000 * (G.neighborSet u).ncard < 338 * n ∧
    1000 * (G.neighborSet w).ncard < 338 * n ∧
    162 * n < 1000 * A.ncard ∧
    162 * n < 1000 * B.ncard ∧
    n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
    225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
    n ^ 2 < 250 * (G.induce R).edgeSet.ncard ∧
    B.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
    A.ncard * n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V with hn_def
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nw)
  have hNu_set : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_set : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hA_set : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_set : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_set : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_set : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hR_set : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_set : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by
    rw [hA_set, hB_set]; norm_cast
  have hdu_nat : (G.neighborSet u).ncard = #Nu := by rw [hNu_set, Set.ncard_coe_finset]
  have hdw_nat : (G.neighborSet w).ncard = #Nw := by rw [hNw_set, Set.ncard_coe_finset]
  have hA_nat : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_set, Set.ncard_coe_finset]
  have hB_nat : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_set, Set.ncard_coe_finset]
  have hC_nat : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_set, Set.ncard_coe_finset]
  have hU_nat : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by
    rw [hU_set, Set.ncard_coe_finset]
  have hR_nat : (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = #Rf := by
    rw [hR_set, Set.ncard_coe_finset]
  -- Basic cardinality identities
  have hNu_part : #Af + #Cf = #Nu := by
    have h1 : Disjoint Af Cf := by
      rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have h2 : Af ∪ Cf = Nu := by ext z; simp [Af, Cf]; tauto
    rw [← Finset.card_union_of_disjoint h1, h2]
  have hNw_part : #Bf + #Cf = #Nw := by
    have h1 : Disjoint Bf Cf := by
      rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have h2 : Bf ∪ Cf = Nw := by ext z; simp [Bf, Cf]; tauto
    rw [← Finset.card_union_of_disjoint h1, h2]
  have hU_part : #Af + #Bf + #Cf = #(Nu ∪ Nw) := by
    have h1 : Disjoint Af Bf := disjoint_sdiff_sdiff
    have h2 : Disjoint (Af ∪ Bf) Cf := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hz2).2
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hz2).1
    have h3 : Af ∪ Bf ∪ Cf = Nu ∪ Nw := by ext z; simp [Af, Bf, Cf]; tauto
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, h3]
  have htot_part : #(Nu ∪ Nw) + #Rf = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nw))
    rw [Finset.card_univ] at h; change #Rf + #(Nu ∪ Nw) = n at h; omega
  -- Edge count identities
  have hNu_ind : G.IsIndepSet (G.neighborSet u) := by
    intro a ha b hb _ hab
    exact not_adj_of_cliqueFree_three hTF ha hab hb
  have hNw_ind : G.IsIndepSet (G.neighborSet w) := by
    intro a ha b hb _ hab
    exact not_adj_of_cliqueFree_three hTF ha hab hb
  have hdu_347 : 1000 * #Nu < 347 * n := by rw [← hdu_nat]; exact hα347 _ hNu_ind
  have hdw_347 : 1000 * #Nw < 347 * n := by rw [← hdw_nat]; exact hα347 _ hNw_ind
  -- Define rational variables normalized by 1 (actually keep unnormalized `ℚ` counts + `nq > 0`)
  set nq : ℚ := (n : ℚ)
  set aq : ℚ := (#Af : ℚ)
  set bq : ℚ := (#Bf : ℚ)
  set cq : ℚ := (#Cf : ℚ)
  set rq : ℚ := (#Rf : ℚ)
  set duq : ℚ := (#Nu : ℚ)
  set dwq : ℚ := (#Nw : ℚ)
  set uq : ℚ := (#(Nu ∪ Nw) : ℚ)
  set eq_tot : ℚ := (G.edgeSet.ncard : ℚ)
  set eAB : ℚ := ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ)
  set eAR : ℚ := ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ)
  set eBR : ℚ := ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ)
  set eCR : ℚ := ((∑ c ∈ Cf, #(Rf.filter (G.Adj c)) : ℕ) : ℚ)
  set eR  : ℚ := ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) / 2
  have hn_pos : (0 : ℚ) < nq := by dsimp only [nq]; exact_mod_cast (by omega : 0 < n)
  -- Relate eAB to (G.induce (A ∪ B)).edgeSet.ncard, eR to (G.induce R).edgeSet.ncard, and sum to e
  have heAB_eq : eAB = ((G.induce ((G.neighborSet u \ G.neighborSet w) ∪
      (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard : ℚ) := by
    rw [hAB_set]
    have h2 := two_mul_induce_edgeSet_ncard G (Af ∪ Bf)
    have hdisj : Disjoint Af Bf := disjoint_sdiff_sdiff
    have hNu_i : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hNw_i : ∀ a ∈ Nw, ∀ b ∈ Nw, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hsumAB : ∑ v ∈ Af ∪ Bf, #((Af ∪ Bf).filter (G.Adj v)) =
        2 * ∑ a ∈ Af, #(Bf.filter (G.Adj a)) := by
      rw [Finset.sum_union hdisj]
      have hA : ∑ a ∈ Af, #((Af ∪ Bf).filter (G.Adj a)) = ∑ a ∈ Af, #(Bf.filter (G.Adj a)) := by
        refine Finset.sum_congr rfl fun a ha => congrArg Finset.card ?_
        ext z; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hzA | hzB, haz⟩
          · exact absurd haz (hNu_i a (Finset.sdiff_subset ha) z (Finset.sdiff_subset hzA))
          · exact ⟨hzB, haz⟩
        · rintro ⟨hzB, haz⟩; exact ⟨Or.inr hzB, haz⟩
      have hB : ∑ b ∈ Bf, #((Af ∪ Bf).filter (G.Adj b)) = ∑ a ∈ Af, #(Bf.filter (G.Adj a)) := by
        have hB1 : ∑ b ∈ Bf, #((Af ∪ Bf).filter (G.Adj b)) = ∑ b ∈ Bf, #(Af.filter (G.Adj b)) := by
          refine Finset.sum_congr rfl fun b hb => congrArg Finset.card ?_
          ext z; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hzA | hzB, hbz⟩
            · exact ⟨hzA, hbz⟩
            · exact absurd hbz (hNw_i b (Finset.sdiff_subset hb) z (Finset.sdiff_subset hzB))
          · rintro ⟨hzA, hbz⟩; exact ⟨Or.inl hzA, hbz⟩
        rw [hB1]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : G.Adj a b <;> simp [h, SimpleGraph.adj_comm]
      rw [hA, hB]; try ring
    have h2q : (2 : ℚ) * ((G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        2 * eAB := by
      have : 2 * (G.induce ((Af ∪ Bf : Finset V) : Set V)).edgeSet.ncard =
          2 * ∑ a ∈ Af, #(Bf.filter (G.Adj a)) := by rw [h2, hsumAB]
      dsimp only [eAB]; exact_mod_cast this
    linarith
  have heR_eq : eR = ((G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard : ℚ) := by
    rw [hR_set]
    have h2 := two_mul_induce_edgeSet_ncard G Rf
    have h2q : (2 : ℚ) * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ) =
        ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) := by exact_mod_cast h2
    dsimp only [eR]; linarith
  have hetot_eq : eAB + eAR + eBR + eCR + eR = eq_tot := by
    have h2 := two_mul_edgeSet_ncard G
    have hpart_d1 : Disjoint Af Bf := disjoint_sdiff_sdiff
    have hpart_d2 : Disjoint (Af ∪ Bf) Cf := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hz2).2
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hz2).1
    have hABC : Af ∪ Bf ∪ Cf = Nu ∪ Nw := by ext z; simp [Af, Bf, Cf]; tauto
    have hpart_d3 : Disjoint (Af ∪ Bf ∪ Cf) Rf := by rw [hABC]; exact disjoint_sdiff_self_right
    have huniv : Af ∪ Bf ∪ Cf ∪ Rf = Finset.univ := by
      rw [hABC]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hNu_i : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hNw_i : ∀ a ∈ Nw, ∀ b ∈ Nw, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have hsym : ∀ S T : Finset V,
        ∑ s ∈ S, #(T.filter (G.Adj s)) = ∑ t ∈ T, #(S.filter (G.Adj t)) := by
      intro S T; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : G.Adj s t <;> simp [h, SimpleGraph.adj_comm]
    have hdeg_split : ∀ z : V, #(Finset.univ.filter (G.Adj z)) =
        #(Af.filter (G.Adj z)) + #(Bf.filter (G.Adj z)) + #(Cf.filter (G.Adj z)) + #(Rf.filter (G.Adj z)) := by
      intro z
      have hf : Finset.univ.filter (G.Adj z) =
          Af.filter (G.Adj z) ∪ Bf.filter (G.Adj z) ∪ Cf.filter (G.Adj z) ∪ Rf.filter (G.Adj z) := by
        rw [← Finset.filter_union, ← Finset.filter_union, ← Finset.filter_union, huniv]
      rw [hf, Finset.card_union_of_disjoint (by
          rw [← Finset.filter_union, ← Finset.filter_union]
          exact Finset.disjoint_filter_filter hpart_d3),
        Finset.card_union_of_disjoint (by
          rw [← Finset.filter_union]
          exact Finset.disjoint_filter_filter hpart_d2),
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hpart_d1)]
    have hzero : ∀ S T : Finset V, (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
        ∑ s ∈ S, #(T.filter (G.Adj s)) = 0 := by
      intro S T hno
      refine Finset.sum_eq_zero fun s hs => Finset.card_eq_zero.mpr ?_
      rw [Finset.filter_eq_empty_iff]; exact fun t ht => hno s hs t ht
    have h2e : 2 * G.edgeSet.ncard =
        2 * (∑ a ∈ Af, #(Bf.filter (G.Adj a))) + 2 * (∑ a ∈ Af, #(Rf.filter (G.Adj a))) +
        2 * (∑ b ∈ Bf, #(Rf.filter (G.Adj b))) + 2 * (∑ c ∈ Cf, #(Rf.filter (G.Adj c))) +
        ∑ z ∈ Rf, #(Rf.filter (G.Adj z)) := by
      have h2' : 2 * G.edgeSet.ncard = ∑ v : V, #(Finset.univ.filter (G.Adj v)) := by
        rw [h2]; exact Finset.sum_congr rfl fun v _ => ncard_neighborSet_eq_card_filter G v
      rw [h2']
      simp_rw [hdeg_split]
      rw [← huniv, Finset.sum_union hpart_d3, Finset.sum_union hpart_d2, Finset.sum_union hpart_d1]
      simp_rw [Finset.sum_add_distrib]
      rw [hzero Af Af (fun s hs t ht => hNu_i s (Finset.sdiff_subset hs) t (Finset.sdiff_subset ht)),
          hzero Af Cf (fun s hs t ht => hNu_i s (Finset.sdiff_subset hs) t (Finset.inter_subset_left ht)),
          hzero Cf Af (fun s hs t ht => hNu_i s (Finset.inter_subset_left hs) t (Finset.sdiff_subset ht)),
          hzero Cf Cf (fun s hs t ht => hNu_i s (Finset.inter_subset_left hs) t (Finset.inter_subset_left ht)),
          hzero Bf Bf (fun s hs t ht => hNw_i s (Finset.sdiff_subset hs) t (Finset.sdiff_subset ht)),
          hzero Bf Cf (fun s hs t ht => hNw_i s (Finset.sdiff_subset hs) t (Finset.inter_subset_right ht)),
          hzero Cf Bf (fun s hs t ht => hNw_i s (Finset.inter_subset_right hs) t (Finset.sdiff_subset ht)),
          ← hsym Af Bf, ← hsym Af Rf, ← hsym Bf Rf, ← hsym Cf Rf]
      omega
    have h2eq : (2 : ℚ) * eq_tot = 2 * eAB + 2 * eAR + 2 * eBR + 2 * eCR + 2 * eR := by
      dsimp only [eq_tot, eAB, eAR, eBR, eCR, eR]
      have hcast : (2 : ℚ) * (G.edgeSet.ncard : ℚ) =
          2 * ((∑ a ∈ Af, #(Bf.filter (G.Adj a)) : ℕ) : ℚ) +
          2 * ((∑ a ∈ Af, #(Rf.filter (G.Adj a)) : ℕ) : ℚ) +
          2 * ((∑ b ∈ Bf, #(Rf.filter (G.Adj b)) : ℕ) : ℚ) +
          2 * ((∑ c ∈ Cf, #(Rf.filter (G.Adj c)) : ℕ) : ℚ) +
          ((∑ z ∈ Rf, #(Rf.filter (G.Adj z)) : ℕ) : ℚ) := by exact_mod_cast h2e
      linarith
    linarith
  -- Basic rational relations on (aq, bq, cq, rq, duq, dwq, uq, nq)
  have hdu_eq : aq + cq = duq := by dsimp only [aq, cq, duq]; exact_mod_cast hNu_part
  have hdw_eq : bq + cq = dwq := by dsimp only [bq, cq, dwq]; exact_mod_cast hNw_part
  have huq_eq : aq + bq + cq = uq := by dsimp only [aq, bq, cq, uq]; exact_mod_cast hU_part
  have htot_eq : uq + rq = nq := by dsimp only [uq, rq, nq]; exact_mod_cast htot_part
  have hcov_q : nq ≤ 2 * uq := by
    have : n ≤ 2 * #(Nu ∪ Nw) := by rw [← hU_nat]; exact hcov
    dsimp only [nq, uq]; exact_mod_cast this
  have hdu_lt : 1000 * duq < 347 * nq := by dsimp only [duq, nq]; exact_mod_cast hdu_347
  have hdw_lt : 1000 * dwq < 347 * nq := by dsimp only [dwq, nq]; exact_mod_cast hdw_347
  have h9e_q : 9 * eq_tot ≤ nq ^ 2 := by dsimp only [eq_tot, nq]; exact_mod_cast h9e
  have haq_pos : 0 < aq := by linarith only [hdu_eq, hdw_eq, huq_eq, hcov_q, hdw_lt, hn_pos]
  have hbq_pos : 0 < bq := by linarith only [hdu_eq, hdw_eq, huq_eq, hcov_q, hdu_lt, hn_pos]
  have hcq_nn : 0 ≤ cq := by dsimp only [cq]; exact Nat.cast_nonneg _
  have hrq_pos : 0 < rq := by linarith only [hdu_eq, hdw_eq, huq_eq, htot_eq, hdu_lt, hdw_lt, hcq_nn, hn_pos]
  have heAB_nn : 0 ≤ eAB := by dsimp only [eAB]; exact Nat.cast_nonneg _
  have heAR_nn : 0 ≤ eAR := by dsimp only [eAR]; exact Nat.cast_nonneg _
  have heBR_nn : 0 ≤ eBR := by dsimp only [eBR]; exact Nat.cast_nonneg _
  have heCR_nn : 0 ≤ eCR := by dsimp only [eCR]; exact Nat.cast_nonneg _
  have heR_nn : 0 ≤ eR := by dsimp only [eR]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  -- Cut 1: x = (1, (n/2 - du)/b, 1, 0) => b * n^2 < 25 * (n - 2 * du) * eAB
  have hcut_AB_u : bq * nq ^ 2 < 25 * (nq - 2 * duq) * eAB := by
    set tb : ℚ := (nq / 2 - duq) / bq
    have htb0 : 0 ≤ tb := div_nonneg (by linarith) (le_of_lt hbq_pos)
    have htb1 : tb ≤ 1 := (div_le_one hbq_pos).mpr (by linarith)
    have hmass : nq / 2 ≤ 1 * aq + tb * bq + 1 * cq + 0 * rq := by
      have : tb * bq = nq / 2 - duq := div_mul_cancel₀ _ (ne_of_gt hbq_pos)
      linarith
    have hcut := four_part_weighted_cut G hTF hH u w 1 tb 1 0
      (by norm_num) (by norm_num) htb0 htb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : 1 * tb * eAB + 1 * 0 * eAR + tb * 0 * eBR + 1 * 0 * eCR + 0 * 0 * eR = tb * eAB := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hbq_pos
    have htb_mul : 50 * (tb * eAB) * bq = 25 * (nq - 2 * duq) * eAB := by
      have : tb * bq = nq / 2 - duq := div_mul_cancel₀ _ (ne_of_gt hbq_pos)
      calc 50 * (tb * eAB) * bq = 50 * (tb * bq) * eAB := by ring
        _ = 50 * (nq / 2 - duq) * eAB := by rw [this]
        _ = 25 * (nq - 2 * duq) * eAB := by ring
    linarith
  -- Cut 2: symmetric x = ((n/2 - dw)/a, 1, 1, 0) => a * n^2 < 25 * (n - 2 * dw) * eAB
  have hcut_AB_w : aq * nq ^ 2 < 25 * (nq - 2 * dwq) * eAB := by
    set ta : ℚ := (nq / 2 - dwq) / aq
    have hta0 : 0 ≤ ta := div_nonneg (by linarith) (le_of_lt haq_pos)
    have hta1 : ta ≤ 1 := (div_le_one haq_pos).mpr (by linarith)
    have hmass : nq / 2 ≤ ta * aq + 1 * bq + 1 * cq + 0 * rq := by
      have : ta * aq = nq / 2 - dwq := div_mul_cancel₀ _ (ne_of_gt haq_pos)
      linarith
    have hcut := four_part_weighted_cut G hTF hH u w ta 1 1 0
      hta0 hta1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : ta * 1 * eAB + ta * 0 * eAR + 1 * 0 * eBR + 1 * 0 * eCR + 0 * 0 * eR = ta * eAB := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut haq_pos
    have hta_mul : 50 * (ta * eAB) * aq = 25 * (nq - 2 * dwq) * eAB := by
      have : ta * aq = nq / 2 - dwq := div_mul_cancel₀ _ (ne_of_gt haq_pos)
      calc 50 * (ta * eAB) * aq = 50 * (ta * aq) * eAB := by ring
        _ = 50 * (nq / 2 - dwq) * eAB := by rw [this]
        _ = 25 * (nq - 2 * dwq) * eAB := by ring
    linarith
  -- Immediate corollary: n^2 < 50 * eAB (since n - 2 * du ≤ 2 * b)
  have heAB_gt : nq ^ 2 < 50 * eAB := by
    have hle : nq - 2 * duq ≤ 2 * bq := by linarith only [hdu_eq, huq_eq, hcov_q]
    have h1 : bq * nq ^ 2 < 50 * bq * eAB := by nlinarith only [hcut_AB_u, hle, heAB_nn]
    nlinarith only [h1, hbq_pos]
  -- Cut 3 & 4: Complement edge floor `2 * n^2 < 25 * (e - eAB)` via exact `t_u + t_b = 1`!
  -- Cut 3: x = (1, 0, 1, t_u) with t_u = (n/2 - du) / r
  -- Cut 4: x = (0, 1, 0, t_b) with t_b = (n/2 - b) / r
  -- Note t_u + t_b = (n - du - b) / r = (n - u) / r = 1!
  have hcomp_floor_u : (nq / 2 - duq) * (eAR + eCR) + (nq / 2 - duq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set tu : ℚ := (nq / 2 - duq) / rq
    have htu0 : 0 < tu := div_pos (by linarith) hrq_pos
    have htu1 : tu ≤ 1 := (div_le_one hrq_pos).mpr (by linarith)
    have hmass : nq / 2 ≤ 1 * aq + 0 * bq + 1 * cq + tu * rq := by
      have : tu * rq = nq / 2 - duq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
      linarith
    have hcut := four_part_weighted_cut G hTF hH u w 1 0 1 tu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt htu0) htu1 hmass
    have hsimp : 1 * 0 * eAB + 1 * tu * eAR + 0 * tu * eBR + 1 * tu * eCR + tu * tu * eR =
        tu * (eAR + eCR) + tu ^ 2 * eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hrq_pos
    have htu_r : tu * rq = nq / 2 - duq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
    have htu2_r : tu ^ 2 * rq = (nq / 2 - duq) ^ 2 / rq := by
      dsimp only [tu]; field_simp [ne_of_gt hrq_pos]; try ring
    have hre : 50 * (tu * (eAR + eCR) + tu ^ 2 * eR) * rq =
        50 * ((nq / 2 - duq) * (eAR + eCR) + (nq / 2 - duq) ^ 2 / rq * eR) := by
      calc 50 * (tu * (eAR + eCR) + tu ^ 2 * eR) * rq
          = 50 * ((tu * rq) * (eAR + eCR) + (tu ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - duq) * (eAR + eCR) + (nq / 2 - duq) ^ 2 / rq * eR) := by
            rw [htu_r, htu2_r]
    linarith
  have hcomp_floor_b : (nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set tb : ℚ := (nq / 2 - bq) / rq
    have htb0 : 0 < tb := div_pos (by linarith) hrq_pos
    have htb1 : tb ≤ 1 := (div_le_one hrq_pos).mpr (by linarith)
    have hmass : nq / 2 ≤ 0 * aq + 1 * bq + 0 * cq + tb * rq := by
      have : tb * rq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
      linarith
    have hcut := four_part_weighted_cut G hTF hH u w 0 1 0 tb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt htb0) htb1 hmass
    have hsimp : 0 * 1 * eAB + 0 * tb * eAR + 1 * tb * eBR + 0 * tb * eCR + tb * tb * eR =
        tb * eBR + tb ^ 2 * eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hrq_pos
    have htb_r : tb * rq = nq / 2 - bq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
    have htb2_r : tb ^ 2 * rq = (nq / 2 - bq) ^ 2 / rq := by
      dsimp only [tb]; field_simp [ne_of_gt hrq_pos]; try ring
    have hre : 50 * (tb * eBR + tb ^ 2 * eR) * rq =
        50 * ((nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR) := by
      calc 50 * (tb * eBR + tb ^ 2 * eR) * rq
          = 50 * ((tb * rq) * eBR + (tb ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - bq) * eBR + (nq / 2 - bq) ^ 2 / rq * eR) := by
            rw [htb_r, htb2_r]
    linarith
  -- Cuts 5-8: Symmetric complement cuts + e(R) cuts, then call `pair_H1_tight_alg`!
  have hcomp_floor_w : (nq / 2 - dwq) * (eBR + eCR) + (nq / 2 - dwq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set tw : ℚ := (nq / 2 - dwq) / rq
    have htw0 : 0 < tw := div_pos (by linarith only [hdw_lt, hn_pos]) hrq_pos
    have htw1 : tw ≤ 1 := (div_le_one hrq_pos).mpr (by linarith only [hdu_eq, hdu_lt, hcq_nn, hdw_eq, huq_eq, htot_eq, hn_pos])
    have hmass : nq / 2 ≤ 0 * aq + 1 * bq + 1 * cq + tw * rq := by
      have : tw * rq = nq / 2 - dwq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
      linarith only [this, hdw_eq]
    have hcut := four_part_weighted_cut G hTF hH u w 0 1 1 tw
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt htw0) htw1 hmass
    have hsimp : 0 * 1 * eAB + 0 * tw * eAR + 1 * tw * eBR + 1 * tw * eCR + tw * tw * eR =
        tw * (eBR + eCR) + tw ^ 2 * eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hrq_pos
    have htw_r : tw * rq = nq / 2 - dwq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
    have htw2_r : tw ^ 2 * rq = (nq / 2 - dwq) ^ 2 / rq := by
      dsimp only [tw]; field_simp [ne_of_gt hrq_pos]; try ring
    have hre : 50 * (tw * (eBR + eCR) + tw ^ 2 * eR) * rq =
        50 * ((nq / 2 - dwq) * (eBR + eCR) + (nq / 2 - dwq) ^ 2 / rq * eR) := by
      calc 50 * (tw * (eBR + eCR) + tw ^ 2 * eR) * rq
          = 50 * ((tw * rq) * (eBR + eCR) + (tw ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - dwq) * (eBR + eCR) + (nq / 2 - dwq) ^ 2 / rq * eR) := by
            rw [htw_r, htw2_r]
    linarith only [hmul, hre]
  have hcomp_floor_a : (nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR > rq * nq ^ 2 / 50 := by
    set ta : ℚ := (nq / 2 - aq) / rq
    have hta0 : 0 < ta := div_pos (by linarith only [hdu_eq, hdu_lt, hcq_nn, hn_pos]) hrq_pos
    have hta1 : ta ≤ 1 := (div_le_one hrq_pos).mpr (by linarith only [hdw_eq, huq_eq, htot_eq, hdw_lt, hn_pos])
    have hmass : nq / 2 ≤ 1 * aq + 0 * bq + 0 * cq + ta * rq := by
      have : ta * rq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
      linarith only [this]
    have hcut := four_part_weighted_cut G hTF hH u w 1 0 0 ta
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt hta0) hta1 hmass
    have hsimp : 1 * 0 * eAB + 1 * ta * eAR + 0 * ta * eBR + 0 * ta * eCR + ta * ta * eR =
        ta * eAR + ta ^ 2 * eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hrq_pos
    have hta_r : ta * rq = nq / 2 - aq := div_mul_cancel₀ _ (ne_of_gt hrq_pos)
    have hta2_r : ta ^ 2 * rq = (nq / 2 - aq) ^ 2 / rq := by
      dsimp only [ta]; field_simp [ne_of_gt hrq_pos]; try ring
    have hre : 50 * (ta * eAR + ta ^ 2 * eR) * rq =
        50 * ((nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR) := by
      calc 50 * (ta * eAR + ta ^ 2 * eR) * rq
          = 50 * ((ta * rq) * eAR + (ta ^ 2 * rq) * eR) := by ring
        _ = 50 * ((nq / 2 - aq) * eAR + (nq / 2 - aq) ^ 2 / rq * eR) := by
            rw [hta_r, hta2_r]
    linarith only [hmul, hre]
  have hcut5 : (nq / 2 - rq) * eAR + aq * eR > aq * nq ^ 2 / 50 := by
    set ta : ℚ := (nq / 2 - rq) / aq
    have hta0 : 0 ≤ ta := div_nonneg (by linarith only [htot_eq, hcov_q]) (le_of_lt haq_pos)
    have hta1 : ta ≤ 1 := (div_le_one haq_pos).mpr (by linarith only [hdw_eq, huq_eq, htot_eq, hdw_lt, hn_pos])
    have hmass : nq / 2 ≤ ta * aq + 0 * bq + 0 * cq + 1 * rq := by
      have : ta * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt haq_pos)
      linarith only [this]
    have hcut := four_part_weighted_cut G hTF hH u w ta 0 0 1
      hta0 hta1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : ta * 0 * eAB + ta * 1 * eAR + 0 * 1 * eBR + 0 * 1 * eCR + 1 * 1 * eR =
        ta * eAR + eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut haq_pos
    have hta_a : ta * aq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt haq_pos)
    have hre : 50 * (ta * eAR + eR) * aq = 50 * ((nq / 2 - rq) * eAR + aq * eR) := by
      calc 50 * (ta * eAR + eR) * aq = 50 * ((ta * aq) * eAR + aq * eR) := by ring
        _ = 50 * ((nq / 2 - rq) * eAR + aq * eR) := by rw [hta_a]
    linarith only [hmul, hre]
  have hcut6 : (nq / 2 - rq) * eBR + bq * eR > bq * nq ^ 2 / 50 := by
    set tb : ℚ := (nq / 2 - rq) / bq
    have htb0 : 0 ≤ tb := div_nonneg (by linarith only [htot_eq, hcov_q]) (le_of_lt hbq_pos)
    have htb1 : tb ≤ 1 := (div_le_one hbq_pos).mpr (by linarith only [hdu_eq, huq_eq, htot_eq, hdu_lt, hn_pos])
    have hmass : nq / 2 ≤ 0 * aq + tb * bq + 0 * cq + 1 * rq := by
      have : tb * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hbq_pos)
      linarith only [this]
    have hcut := four_part_weighted_cut G hTF hH u w 0 tb 0 1
      (by norm_num) (by norm_num) htb0 htb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass
    have hsimp : 0 * tb * eAB + 0 * 1 * eAR + tb * 1 * eBR + 0 * 1 * eCR + 1 * 1 * eR =
        tb * eBR + eR := by ring
    rw [hsimp] at hcut
    have hmul := mul_lt_mul_of_pos_right hcut hbq_pos
    have htb_b : tb * bq = nq / 2 - rq := div_mul_cancel₀ _ (ne_of_gt hbq_pos)
    have hre : 50 * (tb * eBR + eR) * bq = 50 * ((nq / 2 - rq) * eBR + bq * eR) := by
      calc 50 * (tb * eBR + eR) * bq = 50 * ((tb * bq) * eBR + bq * eR) := by ring
        _ = 50 * ((nq / 2 - rq) * eBR + bq * eR) := by rw [htb_b]
    linarith only [hmul, hre]
  obtain ⟨hU_23, hC_175, hdu_338, hdw_338, hA_162, hB_162, heAB_gt, heAB_lt, heR_gt⟩ :=
    pair_H1_tight_alg hn_pos hetot_eq hdu_eq hdw_eq huq_eq htot_eq hcov_q hdu_lt hdw_lt h9e_q
      haq_pos hbq_pos hcq_nn hrq_pos heAB_nn heCR_nn
      hcut_AB_u hcut_AB_w hcomp_floor_u hcomp_floor_b hcomp_floor_w hcomp_floor_a hcut5 hcut6
  -- Cast all 11 bounds back to ℕ!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_nat]; dsimp only [uq, nq] at hU_23; exact_mod_cast hU_23
  · rw [hC_nat]; dsimp only [cq, nq] at hC_175; exact_mod_cast hC_175
  · rw [hdu_nat]; dsimp only [duq, nq] at hdu_338; exact_mod_cast hdu_338
  · rw [hdw_nat]; dsimp only [dwq, nq] at hdw_338; exact_mod_cast hdw_338
  · rw [hA_nat]; dsimp only [aq, nq] at hA_162; exact_mod_cast hA_162
  · rw [hB_nat]; dsimp only [bq, nq] at hB_162; exact_mod_cast hB_162
  · have : nq ^ 2 < 50 * ((G.induce ((G.neighborSet u \ G.neighborSet w) ∪
        (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard : ℚ) := by rwa [← heAB_eq]
    dsimp only [nq] at this; exact_mod_cast this
  · have : 225 * ((G.induce ((G.neighborSet u \ G.neighborSet w) ∪
        (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard : ℚ) < 7 * nq ^ 2 := by rwa [← heAB_eq]
    dsimp only [nq] at this; exact_mod_cast this
  · have : nq ^ 2 < 250 * ((G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard : ℚ) := by
      rwa [← heR_eq]
    dsimp only [nq] at this; exact_mod_cast this
  · rw [hB_nat, hdu_nat]
    have hle_sub : 2 * #Nu ≤ n := by omega
    have : bq * nq ^ 2 < 25 * ((n - 2 * #Nu : ℕ) : ℚ) *
        ((G.induce ((G.neighborSet u \ G.neighborSet w) ∪
          (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard : ℚ) := by
      rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_ofNat, ← heAB_eq]
      exact hcut_AB_u
    dsimp only [bq, nq] at this; exact_mod_cast this
  · rw [hA_nat, hdw_nat]
    have hle_sub : 2 * #Nw ≤ n := by omega
    have : aq * nq ^ 2 < 25 * ((n - 2 * #Nw : ℕ) : ℚ) *
        ((G.induce ((G.neighborSet u \ G.neighborSet w) ∪
          (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard : ℚ) := by
      rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_ofNat, ← heAB_eq]
      exact hcut_AB_w
    dsimp only [aq, nq] at this; exact_mod_cast this

/-! ## Section 3: Universal heavy-edge bounds and maximum-weight heavy edge -/

lemma heavy_edge_H1_bounds {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V)
    (hnot4 : ¬ G.Colorable 4)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V) (hxy : G.Adj x y)
    (hheavy : Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)) :
    let n := Fintype.card V
    let U := G.neighborSet x ∪ G.neighborSet y
    let R := Uᶜ
    23 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 14 * n ∧
    162 * n < 1000 * (G.neighborSet x).ncard ∧
    1000 * (G.neighborSet x).ncard < 338 * n ∧
    162 * n < 1000 * (G.neighborSet y).ncard ∧
    1000 * (G.neighborSet y).ncard < 338 * n ∧
    ¬ (G.induce R).Colorable 2 ∧
    n ^ 2 < 50 * (G.induce U).edgeSet.ncard ∧
    225 * (G.induce U).edgeSet.ncard < 7 * n ^ 2 ∧
    n ^ 2 < 250 * (G.induce R).edgeSet.ncard ∧
    (G.neighborSet y).ncard * n ^ 2 <
      25 * (n - 2 * (G.neighborSet x).ncard) * (G.induce U).edgeSet.ncard ∧
    (G.neighborSet x).ncard * n ^ 2 <
      25 * (n - 2 * (G.neighborSet y).ncard) * (G.induce U).edgeSet.ncard := by
  classical
  dsimp only
  have hdisj : Disjoint (G.neighborSet x) (G.neighborSet y) := by
    rw [Set.disjoint_left]
    intro z hzx hzy
    exact not_adj_of_cliqueFree_three hTF hzx.symm hxy hzy.symm
  have hA_eq : G.neighborSet x \ G.neighborSet y = G.neighborSet x := hdisj.sdiff_eq_left
  have hB_eq : G.neighborSet y \ G.neighborSet x = G.neighborSet y := hdisj.symm.sdiff_eq_left
  have hU_card : (G.neighborSet x ∪ G.neighborSet y).ncard =
      (G.neighborSet x).ncard + (G.neighborSet y).ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hcov : Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard := by omega
  have htight := pair_H1_tight_bounds G hTF hn12 h9e hα347 hH x y hcov
  rw [hA_eq, hB_eq, hU_card] at htight
  have hnot2 : ¬ (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).Colorable 2 := fun h2 =>
    hnot4 (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.caseA_R_bipartite_colorable4 G hTF x y h2)
  exact ⟨htight.1, htight.2.2.2.2.1, htight.2.2.1, htight.2.2.2.2.2.1, htight.2.2.2.1,
    hnot2, htight.2.2.2.2.2.2.1, htight.2.2.2.2.2.2.2.1, htight.2.2.2.2.2.2.2.2.1,
    htight.2.2.2.2.2.2.2.2.2.1, htight.2.2.2.2.2.2.2.2.2.2⟩

lemma exists_max_heavy_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hex : ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)) :
    ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      ∀ x' y' : V, G.Adj x' y' →
        (G.neighborSet x').ncard + (G.neighborSet y').ncard ≤
          (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
  classical
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  obtain ⟨x0, y0, hxy0, hhe0⟩ := hex
  have hEne : E.Nonempty := ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy0⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hmax⟩ := Finset.exists_max_image E
    (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hEne
  have hxy : G.Adj x y := (Finset.mem_filter.mp hxy_mem).2
  have hge0 := hmax (x0, y0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy0⟩)
  dsimp only at hge0
  refine ⟨x, y, hxy, by omega, fun x' y' hxy' =>
    hmax (x', y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'⟩)⟩

/-! ## Section 4: Sub-half-edge bounds (`2 * ∑ d ^ 2 ≤ n * e`, `1000 * d(v) < 312 * n`) -/

lemma subhalf_edge_H1_bounds {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (h9e : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα347 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hsub : ∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V) :
    2 * (∑ v, (G.neighborSet v).ncard ^ 2) ≤ Fintype.card V * G.edgeSet.ncard ∧
    (∀ v : V, 1000 * (G.neighborSet v).ncard < 312 * Fintype.card V) ∧
    (∀ x y : V, G.Adj x y →
      2 * (Fintype.card V - (G.neighborSet x).ncard - (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard) := by
  classical
  set n := Fintype.card V with hn_def
  let deg : V → ℕ := fun v => #((Finset.univ : Finset V).filter (G.Adj v))
  have hdeg_eq : ∀ v : V, (G.neighborSet v).ncard = deg v := ncard_neighborSet_eq_card_filter G
  -- Part 1: 2 * ∑ d(v)^2 ≤ n * e
  have hD_le : 2 * (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * G.edgeSet.ncard := by
    simp_rw [hdeg_eq]
    have hsum_adj : ∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), (deg x + deg y) =
        2 * ∑ v : V, deg v ^ 2 := by
      have h1 : ∑ x : V, ∑ _y ∈ Finset.univ.filter (G.Adj x), deg x = ∑ v : V, deg v ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, smul_eq_mul, sq]
      have h2 : ∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), deg y = ∑ v : V, deg v ^ 2 := by
        have hre : ∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), deg y =
            ∑ x : V, ∑ y : V, if G.Adj x y then deg y else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
        rw [hre, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hs : (∑ x : V, if G.Adj x y then deg y else 0) =
            ∑ _x ∈ Finset.univ.filter (G.Adj y), deg y := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : G.Adj x y <;> simp [h, SimpleGraph.adj_comm]
        rw [hs, Finset.sum_const, smul_eq_mul, sq]
      calc ∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), (deg x + deg y)
          = (∑ x : V, ∑ _y ∈ Finset.univ.filter (G.Adj x), deg x) +
            (∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), deg y) := by
              simp_rw [Finset.sum_add_distrib]
        _ = 2 * ∑ v : V, deg v ^ 2 := by rw [h1, h2]; ring
    have h4 : 4 * ∑ v : V, deg v ^ 2 ≤ n * (2 * G.edgeSet.ncard) := by
      rw [two_mul_edgeSet_ncard G]
      simp_rw [hdeg_eq]
      calc 4 * ∑ v : V, deg v ^ 2
          = 2 * (2 * ∑ v : V, deg v ^ 2) := by ring
        _ = ∑ x : V, ∑ y ∈ Finset.univ.filter (G.Adj x), (2 * (deg x + deg y)) := by
              rw [← hsum_adj, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
        _ ≤ ∑ x : V, ∑ _y ∈ Finset.univ.filter (G.Adj x), n := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
              have hxy := (Finset.mem_filter.mp hy).2
              have hs := hsub x y hxy
              rw [hdeg_eq x, hdeg_eq y] at hs
              exact hs
        _ = n * ∑ x : V, deg x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul : 2 * (2 * ∑ v : V, deg v ^ 2) ≤ 2 * (n * G.edgeSet.ncard) := by
      calc 2 * (2 * ∑ v : V, deg v ^ 2) = 4 * ∑ v : V, deg v ^ 2 := by ring
        _ ≤ n * (2 * G.edgeSet.ncard) := h4
        _ = 2 * (n * G.edgeSet.ncard) := by ring
    omega
  -- Part 2: ∀ v, 1000 * d(v) < 312 * n
  have hdeg_312 : ∀ v : V, 1000 * (G.neighborSet v).ncard < 312 * n := by
    intro v
    rw [hdeg_eq v]
    let S : Finset V := Finset.univ.filter (G.Adj v)
    let W : Finset V := Finset.univ \ S
    have hS_ind : G.IsIndepSet (G.neighborSet v) := by
      intro a ha b hb _ hab; exact not_adj_of_cliqueFree_three hTF ha hab hb
    have hd_347 : 1000 * #S < 347 * n := by
      have := hα347 (G.neighborSet v) hS_ind
      rwa [hdeg_eq v] at this
    have hW_card : #W = n - #S := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ] at h; change #W + #S = n at h; omega
    set nq : ℚ := (n : ℚ)
    set dq : ℚ := (#S : ℚ)
    set eq_tot : ℚ := (G.edgeSet.ncard : ℚ)
    have hn_pos : (0 : ℚ) < nq := by dsimp only [nq]; exact_mod_cast (by omega : 0 < n)
    have hd_347q : 1000 * dq < 347 * nq := by dsimp only [dq, nq]; exact_mod_cast hd_347
    have h9e_q : 9 * eq_tot ≤ nq ^ 2 := by dsimp only [eq_tot, nq]; exact_mod_cast h9e
    have hnd_pos : (0 : ℚ) < nq - dq := by linarith
    set t : ℚ := (nq / 2 - dq) / (nq - dq)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hnd_pos)
    have ht1 : t ≤ 1 := (div_le_one hnd_pos).mpr (by linarith)
    let x : V → ℚ := fun z => if z ∈ S then 1 else t
    have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
      intro z; dsimp [x]; split_ifs
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨ht0, ht1⟩
    have hsum_x : ∑ z : V, x z = nq / 2 := by
      have huniv : S ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      rw [← huniv, Finset.sum_union disjoint_sdiff_self_right]
      have h1 : ∑ z ∈ S, x z = dq := by
        calc ∑ z ∈ S, x z = ∑ _z ∈ S, (1 : ℚ) := Finset.sum_congr rfl (fun z hz => by simp only [x, hz, ↓reduceIte])
          _ = dq := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ z ∈ W, x z = (#W : ℚ) * t := by
        calc ∑ z ∈ W, x z = ∑ _z ∈ W, t := Finset.sum_congr rfl (fun z hz => by
              have hns : z ∉ S := (Finset.mem_sdiff.mp hz).2
              simp only [x, hns, ↓reduceIte])
          _ = (#W : ℚ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
      have hWq : (#W : ℚ) = nq - dq := by
        have hle : #S ≤ n := by omega
        dsimp only [nq, dq]
        rw [hW_card, Nat.cast_sub hle]
      rw [h1, h2, hWq]
      have : (nq - dq) * t = nq / 2 - dq := mul_div_cancel₀ _ (ne_of_gt hnd_pos)
      linarith
    -- Compute edge sum ∑_{a, b} [a ~ b] x a x b = 2 * t^2 * e + 2 * t * (1 - t) * e(S, W)
    have hS_no_adj : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b := fun a ha b hb hab =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    have heSW_eq : (∑ a ∈ S, deg a) = ∑ a ∈ S, #(W.filter (G.Adj a)) := by
      refine Finset.sum_congr rfl fun a ha => congrArg Finset.card ?_
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_sdiff]
      exact ⟨fun hab => ⟨fun hbS => hS_no_adj a ha b hbS hab, hab⟩, fun h => h.2⟩
    have h2eSW_le : 2 * (∑ a ∈ S, deg a) ≤ #S * (n - 2 * #S) := by
      have hbound : ∑ a ∈ S, 2 * deg a ≤ ∑ _a ∈ S, (n - 2 * #S) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
        have hs := hsub v a hva
        rw [hdeg_eq v, hdeg_eq a] at hs
        change 2 * (#S + deg a) ≤ n at hs
        omega
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hbound
      exact hbound
    have hedge_exact :
        (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
          2 * t ^ 2 * eq_tot + 2 * t * (1 - t) * ((∑ a ∈ S, deg a : ℕ) : ℚ) := by
      have huniv : S ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have hdisj : Disjoint S W := disjoint_sdiff_self_right
      have h2e_split : 2 * G.edgeSet.ncard =
          2 * (∑ a ∈ S, deg a) + ∑ a ∈ W, #(W.filter (G.Adj a)) := by
        rw [two_mul_edgeSet_ncard G]
        simp_rw [hdeg_eq]
        rw [← huniv, Finset.sum_union hdisj]
        have hW_split : ∑ a ∈ W, deg a = (∑ a ∈ W, #(S.filter (G.Adj a))) +
            ∑ a ∈ W, #(W.filter (G.Adj a)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hf : Finset.univ.filter (G.Adj a) = S.filter (G.Adj a) ∪ W.filter (G.Adj a) := by
            rw [← Finset.filter_union, huniv]
          dsimp only [deg]
          rw [hf, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        have hsym_SW : ∑ a ∈ W, #(S.filter (G.Adj a)) = ∑ a ∈ S, #(W.filter (G.Adj a)) := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : G.Adj a b <;> simp [h, SimpleGraph.adj_comm]
        rw [hW_split, hsym_SW, ← heSW_eq]; omega
      have hpair : ∀ (A B : Finset V) (cA cB : ℚ),
          (∀ a ∈ A, x a = cA) → (∀ b ∈ B, x b = cB) →
          (∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then x a * x b else 0) =
            cA * cB * ((∑ a ∈ A, #(B.filter (G.Adj a)) : ℕ) : ℚ) := by
        intro A B cA cB hA hB
        calc ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then x a * x b else 0)
            = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then cA * cB else 0) :=
              Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [hA a ha, hB b hb]
          _ = ∑ a ∈ A, cA * cB * (#(B.filter (G.Adj a)) : ℚ) :=
              Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ = cA * cB * ((∑ a ∈ A, #(B.filter (G.Adj a)) : ℕ) : ℚ) := by
              rw [← Finset.mul_sum]; push_cast; rfl
      have hsym_SW : ∑ a ∈ W, #(S.filter (G.Adj a)) = ∑ a ∈ S, #(W.filter (G.Adj a)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : G.Adj a b <;> simp [h, SimpleGraph.adj_comm]
      have hxS : ∀ a ∈ S, x a = 1 := fun a ha => by simp [x, ha]
      have hxW : ∀ a ∈ W, x a = t := fun a ha => by simp [x, (Finset.mem_sdiff.mp ha).2]
      have hSS : ∑ a ∈ S, ∑ b ∈ S, (if G.Adj a b then x a * x b else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by simp [hS_no_adj a ha b hb]
      rw [← huniv, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      rw [hSS, hpair S W 1 t hxS hxW, hpair W S t 1 hxW hxS, hpair W W t t hxW hxW,
        hsym_SW, ← heSW_eq]
      have h2eq : (2 : ℚ) * eq_tot = 2 * ((∑ a ∈ S, deg a : ℕ) : ℚ) +
          ((∑ a ∈ W, #(W.filter (G.Adj a)) : ℕ) : ℚ) := by
        dsimp only [eq_tot]; exact_mod_cast h2e_split
      linear_combination -t ^ 2 * h2eq
    have hstrict : nq ^ 2 < 25 * (2 * t ^ 2 * eq_tot + 2 * t * (1 - t) * ((∑ a ∈ S, deg a : ℕ) : ℚ)) := by
      by_contra hle; push_neg at hle
      have hspar := fractional_sparse_half_half G x hbox (by rw [hsum_x]) (by rw [hedge_exact]; exact hle)
      rcases hspar with ⟨V', hV1, hV2⟩
      exact absurd (hH V' hV1) (not_lt.mpr hV2)
    have h2eSW_q : 2 * ((∑ a ∈ S, deg a : ℕ) : ℚ) ≤ dq * (nq - 2 * dq) := by
      have hle2 : 2 * #S ≤ n := by omega
      have hcast : (2 * (∑ a ∈ S, deg a) : ℚ) ≤ (#S : ℚ) * ((n - 2 * #S : ℕ) : ℚ) := by
        exact_mod_cast h2eSW_le
      rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    have ht1t_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    have hstep1 : nq ^ 2 < 25 * (2 * t ^ 2 * eq_tot + t * (1 - t) * dq * (nq - 2 * dq)) := by
      nlinarith [mul_le_mul_of_nonneg_left h2eSW_q ht1t_nn]
    -- Clear denominator 4 * (nq - dq)^2 > 0 and substitute 9 * eq_tot ≤ nq ^ 2
    have h1mt : 1 - t = (nq / 2) / (nq - dq) := by
      dsimp only [t]; field_simp [ne_of_gt hnd_pos]; try ring
    have hmul_den : 4 * (nq - dq) ^ 2 * nq ^ 2 <
        25 * (2 * (nq - 2 * dq) ^ 2 * eq_tot + (nq - 2 * dq) ^ 2 * nq * dq) := by
      have hpos : (0 : ℚ) < 4 * (nq - dq) ^ 2 := by positivity
      have hm := mul_lt_mul_of_pos_left hstep1 hpos
      have hre : 4 * (nq - dq) ^ 2 * (25 * (2 * t ^ 2 * eq_tot + t * (1 - t) * dq * (nq - 2 * dq))) =
          25 * (2 * (nq - 2 * dq) ^ 2 * eq_tot + (nq - 2 * dq) ^ 2 * nq * dq) := by
        rw [h1mt]; dsimp only [t]; field_simp [ne_of_gt hnd_pos]; try ring
      linarith
    have hcubic : 0 < 900 * dq ^ 3 - 736 * dq ^ 2 * nq + 97 * dq * nq ^ 2 + 14 * nq ^ 3 := by
      have h9 := mul_le_mul_of_nonneg_left h9e_q (show (0 : ℚ) ≤ 50 * (nq - 2 * dq) ^ 2 by positivity)
      have hstep2 : 36 * (nq - dq) ^ 2 * nq ^ 2 <
          25 * (nq - 2 * dq) ^ 2 * (2 * nq ^ 2 + 9 * nq * dq) := by
        nlinarith only [hmul_den, h9]
      have hcancel : 36 * (nq - dq) ^ 2 * nq < 25 * (nq - 2 * dq) ^ 2 * (2 * nq + 9 * dq) := by
        nlinarith only [hstep2, hn_pos]
      linarith only [hcancel]
    -- Show 900*d^3 - 736*d^2*n + 97*d*n^2 + 14*n^3 ≤ 0 for 312/1000*n ≤ d < 347/1000*n!
    have hd_312q : 1000 * dq < 312 * nq := by
      by_contra hge; push_neg at hge
      set u : ℚ := dq - 312 / 1000 * nq
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u < 35 / 1000 * nq := by dsimp [u]; linarith
      have hid : 900 * dq ^ 3 - 736 * dq ^ 2 * nq + 97 * dq * nq ^ 2 + 14 * nq ^ 3 =
          900 * u ^ 3 + (532 / 5 : ℚ) * u ^ 2 * nq - (62147 / 625 : ℚ) * u * nq ^ 2 -
          (3671 / 78125 : ℚ) * nq ^ 3 := by
        have : dq = u + 312 / 1000 * nq := by dsimp [u]; ring
        rw [this]; ring
      rw [hid] at hcubic
      have hquad_le : 900 * u ^ 3 + (532 / 5 : ℚ) * u ^ 2 * nq ≤ (62147 / 625 : ℚ) * u * nq ^ 2 := by
        have hu_sq : u ^ 2 ≤ (35 / 1000 * nq) * u := by nlinarith only [hu0, hu1]
        have hu_cu : u ^ 3 ≤ (35 / 1000 * nq) ^ 2 * u := by
          have : 0 ≤ (35 / 1000 * nq) := by linarith only [hn_pos]
          nlinarith only [hu0, hu1, hu_sq, this]
        nlinarith only [hu_sq, hu_cu, hu0, hn_pos]
      have hn3 : 0 < nq ^ 3 := pow_pos hn_pos 3
      linarith only [hcubic, hquad_le, hn3]
    dsimp only [dq, nq] at hd_312q
    exact_mod_cast hd_312q
  -- Part 3: ∀ x ~ y, 2 * (n - d(x) - d(y))^2 < 25 * e(G[(N(x) ∪ N(y))ᶜ])
  have hR_bound : ∀ x y : V, G.Adj x y →
      2 * (n - (G.neighborSet x).ncard - (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard := by
    intro x y hxy
    have hdisj : Disjoint (G.neighborSet x) (G.neighborSet y) := by
      rw [Set.disjoint_left]; intro z hzx hzy
      exact not_adj_of_cliqueFree_three hTF hzx.symm hxy hzy.symm
    let Uf : Finset V := Finset.univ.filter (fun z => G.Adj x z ∨ G.Adj y z)
    let Rf : Finset V := Finset.univ \ Uf
    have hUf_eq : G.neighborSet x ∪ G.neighborSet y = (Uf : Set V) := by
      ext z; simp [Uf, SimpleGraph.mem_neighborSet]
    have hRf_eq : (G.neighborSet x ∪ G.neighborSet y)ᶜ = (Rf : Set V) := by
      ext z; simp [Rf, Uf, SimpleGraph.mem_neighborSet]
    have hU_card : #Uf = (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
      rw [← Set.ncard_coe_finset, ← hUf_eq]
      exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hR_card : #Rf = n - (G.neighborSet x).ncard - (G.neighborSet y).ncard := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Uf)
      rw [Finset.card_univ, hU_card] at h; change #Rf + ((G.neighborSet x).ncard + (G.neighborSet y).ncard) = n at h; omega
    have h2U : 2 * #Uf ≤ n := by rw [hU_card]; exact hsub x y hxy
    have hR_ge_half : n ≤ 2 * #Rf := by omega
    set nq : ℚ := (n : ℚ)
    set rq : ℚ := (#Rf : ℚ)
    have hr_pos : (0 : ℚ) < rq := by
      dsimp only [rq]
      exact_mod_cast (by omega : 0 < #Rf)
    set t : ℚ := (nq / 2) / rq
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hr_pos).mpr (by
      have : nq ≤ 2 * rq := by dsimp only [nq, rq]; exact_mod_cast hR_ge_half
      linarith)
    let w : V → ℚ := fun z => if z ∈ Rf then t else 0
    have hbox : ∀ z, 0 ≤ w z ∧ w z ≤ 1 := by
      intro z; dsimp [w]; split_ifs
      · exact ⟨ht0, ht1⟩
      · exact ⟨le_refl 0, by norm_num⟩
    have hsum_w : ∑ z : V, w z = nq / 2 := by
      have hf : Finset.univ.filter (fun z => z ∈ Rf) = Rf := by ext z; simp
      dsimp only [w]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (ne_of_gt hr_pos)
    have hedge_w : (∑ a : V, ∑ b : V, if G.Adj a b then w a * w b else 0) =
        t ^ 2 * (2 * ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ)) := by
      rw [hRf_eq]
      have h2 := two_mul_induce_edgeSet_ncard G Rf
      have h2q : (2 : ℚ) * ((G.induce (Rf : Set V)).edgeSet.ncard : ℚ) =
          ((∑ a ∈ Rf, #(Rf.filter (G.Adj a)) : ℕ) : ℚ) := by exact_mod_cast h2
      rw [h2q]
      have hinner : ∀ a : V, (∑ b : V, if G.Adj a b then w a * w b else 0) =
          if a ∈ Rf then t ^ 2 * (#(Rf.filter (G.Adj a)) : ℚ) else 0 := by
        intro a
        by_cases ha : a ∈ Rf
        · simp only [ha, ↓reduceIte]
          calc ∑ b : V, (if G.Adj a b then w a * w b else 0)
              = ∑ b ∈ Rf, (if G.Adj a b then t ^ 2 else 0) := by
                rw [← Finset.sum_subset (Finset.subset_univ Rf)]
                · refine Finset.sum_congr rfl fun b hb => by simp [w, ha, hb, sq]
                · intro b _ hb; simp [w, hb]
            _ = t ^ 2 * (#(Rf.filter (G.Adj a)) : ℚ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · simp only [ha, ↓reduceIte]
          exact Finset.sum_eq_zero fun b _ => by simp [w, ha]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun a => a ∈ Rf) = Rf := by ext a; simp
      rw [hf, ← Finset.mul_sum]
      push_cast; rfl
    have hstrict : nq ^ 2 < 25 * (t ^ 2 * (2 * ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ))) := by
      by_contra hle; push_neg at hle
      have hspar := fractional_sparse_half_half G w hbox (by rw [hsum_w]) (by rw [hedge_w]; exact hle)
      rcases hspar with ⟨V', hV1, hV2⟩
      exact absurd (hH V' hV1) (not_lt.mpr hV2)
    have hcleared : 2 * rq ^ 2 < 25 * ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ) := by
      have hre : 25 * (t ^ 2 * (2 * ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ))) =
          25 * nq ^ 2 * ((G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard : ℚ) / (2 * rq ^ 2) := by
        dsimp only [t]; field_simp [ne_of_gt hr_pos]; try ring
      rw [hre] at hstrict
      have hpos : (0 : ℚ) < 2 * rq ^ 2 := by positivity
      have hm := (lt_div_iff₀ hpos).mp hstrict
      have hn2 : (0 : ℚ) < nq ^ 2 := by
        have : 0 < n := by omega
        positivity
      nlinarith
    rw [← hR_card]
    dsimp only [rq] at hcleared
    exact_mod_cast hcleared
  exact ⟨hD_le, hdeg_312, hR_bound⟩

/-! ## Section 5: Pair-covering 5-coloring from 3-colorable `G[R]` -/

/-- If a vertex pair `(u, w)` with `n ≤ 2 * |N(u) ∪ N(w)|` has a 3-colorable complement `G[R]`,
then `G` is 5-colorable and admits a 5-coloring with two color classes summing to `≥ n / 2`. -/
lemma caseA_R_colorable3_col5 {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hR3 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3) :
    G.Colorable 5 ∧
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤
        2 * ((Finset.univ.filter (fun v => c v = i0)).card +
             (Finset.univ.filter (fun v => c v = j0)).card)) := by
  classical
  obtain ⟨cR⟩ := hR3
  let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
  let c : V → Fin 5 := fun z =>
    if G.Adj u z then 0
    else if G.Adj w z then 1
    else if hz : z ∈ R then
      match cR ⟨z, hz⟩ with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 3
      | ⟨2, _⟩ => 4
    else 2
  have hc_valid : ∀ {a b : V}, G.Adj a b → c a ≠ c b := by
    intro a b hab
    dsimp only [c]
    by_cases hua : G.Adj u a
    · by_cases hub : G.Adj u b
      · exact False.elim (not_adj_of_cliqueFree_three hTF hua hab hub)
      · by_cases hwb : G.Adj w b
        · simp [hua, hub, hwb]
        · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
          simp only [hua, ↓reduceIte, hub, hwb, hbR, ↓reduceDIte]
          generalize cR ⟨b, hbR⟩ = k; fin_cases k <;> decide
    · by_cases hwa : G.Adj w a
      · by_cases hub : G.Adj u b
        · simp [hua, hwa, hub]
        · by_cases hwb : G.Adj w b
          · exact False.elim (not_adj_of_cliqueFree_three hTF hwa hab hwb)
          · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
            simp only [hua, ↓reduceIte, hwa, hub, hwb, hbR, ↓reduceDIte]
            generalize cR ⟨b, hbR⟩ = k; fin_cases k <;> decide
      · have haR : a ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hua, hwa]
        by_cases hub : G.Adj u b
        · simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub]
          generalize cR ⟨a, haR⟩ = k; fin_cases k <;> decide
        · by_cases hwb : G.Adj w b
          · simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub, hwb]
            generalize cR ⟨a, haR⟩ = k; fin_cases k <;> decide
          · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
            simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub, hwb, hbR]
            have hne : cR ⟨a, haR⟩ ≠ cR ⟨b, hbR⟩ := cR.valid hab
            revert hne
            generalize cR ⟨a, haR⟩ = ka; generalize cR ⟨b, hbR⟩ = kb
            fin_cases ka <;> fin_cases kb <;> decide
  let col5 : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk c hc_valid
  have hcol5_eq : ∀ z : V, col5 z = c z := fun _ => rfl
  have h01_eq : (Finset.univ.filter (fun z => col5 z = 0)).card +
      (Finset.univ.filter (fun z => col5 z = 1)).card =
      (G.neighborSet u ∪ G.neighborSet w).ncard := by
    let C0 : Finset V := Finset.univ.filter (fun z => col5 z = 0)
    let C1 : Finset V := Finset.univ.filter (fun z => col5 z = 1)
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro z h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have hunion : ((C0 ∪ C1 : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      ext z
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, C0, C1, Finset.mem_filter,
        Finset.mem_univ, true_and, SimpleGraph.mem_neighborSet, hcol5_eq]
      constructor
      · rintro (h0 | h1)
        · by_cases hu : G.Adj u z
          · exact Or.inl hu
          · by_cases hw : G.Adj w z
            · exact Or.inr hw
            · have hzR : z ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hu, hw]
              dsimp only [c] at h0
              simp only [hu, hw, ↓reduceIte, hzR, ↓reduceDIte] at h0
              exfalso; revert h0; generalize cR ⟨z, hzR⟩ = k; fin_cases k <;> decide
        · by_cases hu : G.Adj u z
          · exact Or.inl hu
          · by_cases hw : G.Adj w z
            · exact Or.inr hw
            · have hzR : z ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hu, hw]
              dsimp only [c] at h1
              simp only [hu, hw, ↓reduceIte, hzR, ↓reduceDIte] at h1
              exfalso; revert h1; generalize cR ⟨z, hzR⟩ = k; fin_cases k <;> decide
      · rintro (hu | hw)
        · left; dsimp only [c]; simp [hu]
        · by_cases hu : G.Adj u z
          · left; dsimp only [c]; simp [hu]
          · right; dsimp only [c]; simp [hu, hw]
    rw [← Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset, hunion]
  refine ⟨⟨col5⟩, ⟨col5, 0, 1, by decide, ?_⟩⟩
  rw [h01_eq]; exact hcov

end Helpers


/-! ## Section 6: Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.H1 := by
  intro hH1 hH2 hH3
  intro V _ G hTF hn12 h10e h9e hmom hα347 hIC hnot4 hnoC5 hδ hC4 hC5 h2K2 hcaseA hcaseA_all
  classical
  by_contra hno_sparse
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    by_contra hle
    push_neg at hle
    exact hno_sparse ⟨V', hV', hle⟩
  have hn16 : 16 ≤ Fintype.card V := non_four_colorable_card_ge_sixteen G hTF hnot4
  have htight_all : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let n := Fintype.card V
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * n ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 175 * n ∧
      ¬ (G.induce R).Colorable 2 ∧
      n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      225 * (G.induce (A ∪ B)).edgeSet.ncard < 7 * n ^ 2 ∧
      n ^ 2 < 250 * (G.induce R).edgeSet.ncard := by
    intro u w huw hnuw hcov
    have ht := pair_H1_tight_bounds G hTF hn12 h9e hα347 hH u w hcov
    have hprev := hcaseA_all u w huw hnuw hcov
    exact ⟨ht.1, ht.2.1, hprev.2.2.1,
      ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1⟩
  by_cases hR3_ex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3
  · obtain ⟨u0, w0, huw0, hnuw0, hcov0, hR3_0⟩ := hR3_ex
    obtain ⟨hcol5, hpair5⟩ := caseA_R_colorable3_col5 G hTF u0 w0 hcov0 hR3_0
    exact hno_sparse (hH1 V G hTF hn16 h10e h9e hmom hα347 hcol5 hpair5 hnot4 hnoC5 hδ
      ⟨u0, w0, huw0, hnuw0, hcov0, hR3_0⟩ htight_all)
  · push_neg at hR3_ex
    obtain ⟨u0, w0, huw0, hnuw0, hcov0⟩ := hcaseA
    have hR0_card : (G.neighborSet u0 ∪ G.neighborSet w0).ncard +
        (G.neighborSet u0 ∪ G.neighborSet w0)ᶜ.ncard = Fintype.card V := by
      rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have h2R0 : 2 * (G.neighborSet u0 ∪ G.neighborSet w0)ᶜ.ncard ≤ Fintype.card V := by omega
    have ⟨_, hn22⟩ := caseA_non3col_R_card_ge_22 G hTF _ (hR3_ex u0 w0 huw0 hnuw0 hcov0) h2R0
    by_cases hheavy_ex : ∃ x y : V, G.Adj x y ∧
        Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)
    · obtain ⟨x, y, hxy, hhe, hmax⟩ := exists_max_heavy_edge G hheavy_ex
      have hhb := heavy_edge_H1_bounds G hTF hn12 h9e hα347 hnot4 hH x y hxy hhe
      apply hno_sparse
      refine hH3 V G hTF hn22 h10e h9e hmom hα347 hnot4 hnoC5
        ⟨x, y, hxy, hhe, hmax, hhb.1, hhb.2.2.2.2.2.1, hhb.2.2.2.2.2.2.1,
          hhb.2.2.2.2.2.2.2.1, hhb.2.2.2.2.2.2.2.2.1⟩
        ⟨u0, w0, huw0, hnuw0, hcov0⟩ ?_
      intro u w huw hnuw hcov
      have ht := htight_all u w huw hnuw hcov
      have hR3 := hR3_ex u w huw hnuw hcov
      have hRc : (G.neighborSet u ∪ G.neighborSet w).ncard +
          (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = Fintype.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      have ⟨hR11, _⟩ := caseA_non3col_R_card_ge_22 G hTF _ hR3 (by omega)
      exact ⟨hR3, hR11, ht.1, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
    · push_neg at hheavy_ex
      obtain ⟨hD_le, hdeg312, hR_sub⟩ := subhalf_edge_H1_bounds G hTF hn12 h9e hα347 hH hheavy_ex
      apply hno_sparse
      refine hH2 V G hTF hn22 h10e h9e hmom hD_le hdeg312 hα347 hnot4 hnoC5
        (fun x y hxy => ⟨hheavy_ex x y hxy, hR_sub x y hxy⟩)
        ⟨u0, w0, huw0, hnuw0, hcov0⟩ ?_
      intro u w huw hnuw hcov
      have ht := htight_all u w huw hnuw hcov
      have hR3 := hR3_ex u w huw hnuw hcov
      have hRc : (G.neighborSet u ∪ G.neighborSet w).ncard +
          (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = Fintype.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      have ⟨hR11, _⟩ := caseA_non3col_R_card_ge_22 G hTF _ hR3 (by omega)
      have hdu312 := hdeg312 u
      have hdw312 := hdeg312 w
      have hU_eq : (G.neighborSet u ∪ G.neighborSet w).ncard +
          (G.neighborSet u ∩ G.neighborSet w).ncard =
          (G.neighborSet u).ncard + (G.neighborSet w).ncard := by
        let Nu : Finset V := Finset.univ.filter (G.Adj u)
        let Nw : Finset V := Finset.univ.filter (G.Adj w)
        have hNu : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
        have hNw : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
        rw [hNu, hNw, ← Finset.coe_union, ← Finset.coe_inter, Set.ncard_coe_finset,
          Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact Finset.card_union_add_card_inter Nu Nw
      have hC124 : 1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 124 * Fintype.card V := by omega
      exact ⟨hR3, hR11, ht.1, hC124, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1
