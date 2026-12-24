import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3

/-!
# Erdős 128, 5-Colorable Non-4-Colorable Heavy-Edge Case A (`H3.R1.H3.R1.H3`):
# 5-Critical Edge Floor (`32 ≤ e`), Sorted Pair-Covering 5-Coloring (`n ≤ 2(|C_0|+|C_1|)`),
# 3-Colorable Subset Floors (`Q3a`/`Q3b`), and `8·e ≤ n^2` vs `n^2 < 8·e` Stratification

Directly inside this reduction (all finite `n ≥ 16`, zero `sorry`, standard axioms only), we prove:
1. **5-critical minimal subgraph edge floor (`32 ≤ e`)**:
   Every triangle-free non-4-colorable graph contains a 5-critical induced subgraph `S` with
   `16 ≤ |S|` and minimum degree `≥ 4`, hence `64 ≤ 2 * e`, i.e., **`32 ≤ e`**.
2. **Sorted pair-covering 5-coloring**:
   Extracts `c : G.Coloring (Fin 5)` with `|C_4| ≤ |C_3| ≤ |C_2| ≤ |C_1| ≤ |C_0|`, `0 < |C_4|`,
   `n ≤ 2 * (|C_0| + |C_1|)`, `n ≤ 4 * |C_0|`, `n < 10 * |C_1|`, `5 * (|C_0| + |C_1|) < 4 * n`,
   and `n^2 < 50 * e(C_0 ∪ C_1)`.
3. **3-colorable half-plus subset floors (`Q3a`, `Q3b`)**:
   Supplied for every 3-colorable half-plus subset `W` (including `C_0 ∪ C_1 ∪ C_k` for `k ∈ {2,3,4}`).
4. **Density split (`H1`: `8 * e ≤ n^2`, `H2`: `n^2 < 8 * e`)**:
   In `H1` (`1/9 < e/n^2 ≤ 1/8`), additionally proves **`8 * |I| < 3 * n`** for every independent
   set `I`, **`4 * (|C_0| + |C_1|) < 3 * n`**, and **`n < 8 * |C_1|`**.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1

/-- `H1`: 5-colorable non-4-colorable heavy-edge Case A, lower density (`n^2 < 9·e`, `8·e ≤ n^2`,
`32 ≤ e`, `8·α < 3·n`, `n < 8·|C_1|`, sorted pair-covering 5-coloring, `Q3a`/`Q3b`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → 32 ≤ e → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, (G.induce W).Colorable 3 → n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
      22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ)) →
    G.Colorable 5 → ¬ G.Colorable 4 →
    (∃ c : G.Coloring (Fin 5), let C : Fin 5 → Set V := fun i => {v | c v = i}
      (C 4).ncard ≤ (C 3).ncard ∧ (C 3).ncard ≤ (C 2).ncard ∧
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 4).ncard ∧ n ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
      4 * ((C 0).ncard + (C 1).ncard) < 3 * n ∧ n ≤ 4 * (C 0).ncard ∧
      n < 8 * (C 1).ncard ∧ n ^ 2 < 50 * eW (C 0 ∪ C 1)) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 2 ∧
      5 ≤ R.ncard ∧ 5 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: 5-colorable non-4-colorable heavy-edge Case A, higher density (`n^2 < 8·e`, `5·e < n^2`,
`32 ≤ e`, sorted pair-covering 5-coloring, `Q3a`/`Q3b`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → 32 ≤ e → n ^ 2 < 8 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, (G.induce W).Colorable 3 → n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
      22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ)) →
    G.Colorable 5 → ¬ G.Colorable 4 →
    (∃ c : G.Coloring (Fin 5), let C : Fin 5 → Set V := fun i => {v | c v = i}
      (C 4).ncard ≤ (C 3).ncard ∧ (C 3).ncard ≤ (C 2).ncard ∧
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 4).ncard ∧ n ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
      5 * ((C 0).ncard + (C 1).ncard) < 4 * n ∧ n ≤ 4 * (C 0).ncard ∧
      n < 10 * (C 1).ncard ∧ n ^ 2 < 50 * eW (C 0 ∪ C 1)) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 2 ∧
      5 ≤ R.ncard ∧ 5 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

private lemma induce_edgeSet_ncard_le {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hsub : (Sym2.map (Subtype.val : S → V)) '' (G.induce S).edgeSet ⊆ G.edgeSet := by
    rintro e ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b => exact he'
  calc (G.induce S).edgeSet.ncard
      = ((Sym2.map (Subtype.val : S → V)) '' (G.induce S).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma min_critical_subgraph_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    (k m : ℕ) (hnotk : ¬ G.Colorable k)
    (hmin_card : ∀ (S : Finset V), ¬ (G.induce (S : Set V)).Colorable k → m ≤ #S) :
    k * m ≤ 2 * G.edgeSet.ncard := by
  classical
  let P : ℕ → Prop := fun r => ∃ S : Finset V, #S = r ∧ ¬ (G.induce (S : Set V)).Colorable k
  have hexP : ∃ r, P r := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun h => hnotk ?_⟩
    obtain ⟨c⟩ := h
    refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩) ?_⟩
    intro u v huv; exact c.valid (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj _ _ from huv)
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hexP
  have hm_le : m ≤ #S := hmin_card S hSnot
  have hdeg_ge : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
    intro v hv
    by_contra hlt; push_neg at hlt
    let S' : Finset V := S.erase v
    have hS'_lt : #S' < Nat.find hexP := by
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem hv
    have hS'_col : (G.induce (S' : Set V)).Colorable k := by
      by_contra hnot'
      exact Nat.find_min hexP hS'_lt ⟨S', rfl, hnot'⟩
    obtain ⟨c'⟩ := hS'_col
    let Nv : Finset V := S.filter (G.Adj v)
    let used : Finset (Fin k) :=
      Nv.attach.image (fun (x : ↥Nv) =>
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp x.2).1
        have hxv : x.1 ≠ v := (G.ne_of_adj (Finset.mem_filter.mp x.2).2).symm
        c' ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxS⟩)⟩)
    have hused_lt : #used < k := by
      calc #used ≤ #Nv.attach := Finset.card_image_le
        _ = #Nv := Finset.card_attach
        _ < k := hlt
    have hfree_ne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨col_v, hcol_v⟩ := hfree_ne
    have hcol_v_not : col_v ∉ used := (Finset.mem_sdiff.mp hcol_v).2
    apply hSnot
    refine ⟨SimpleGraph.Coloring.mk
      (fun u => if h : u.1 = v then col_v else c' ⟨u.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_coe.mp u.2⟩)⟩) ?_⟩
    intro a b hab
    change G.Adj a.1 b.1 at hab
    by_cases ha : a.1 = v
    · have hb : b.1 ≠ v := fun hb =>
        G.irrefl (v := v) (by simpa only [ha, hb] using hab)
      simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcol_v_not
      rw [heq]
      refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp b.2, by rwa [← ha]⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b.1 = v
      · simp only [ha, hb, ↓reduceDIte]
        intro heq
        apply hcol_v_not
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp a.2, by simpa only [hb] using hab.symm⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid (show (G.induce (S' : Set V)).Adj _ _ from hab)
  have hsum : k * m ≤ 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    calc k * m ≤ k * #S := Nat.mul_le_mul_left k hm_le
      _ = ∑ _v ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, #(S.filter (G.Adj v)) := Finset.sum_le_sum hdeg_ge
      _ = 2 * (G.induce (S : Set V)).edgeSet.ncard := (two_mul_induce_edgeSet_ncard G S).symm
  have hle := induce_edgeSet_ncard_le G (S : Set V)
  omega

private lemma indep_lt_three_eighths_of_8e {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn_pos : 0 < Fintype.card V) (h8e : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hId : ∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard)
    (I : Set V) (hI : G.IsIndepSet I) :
    8 * I.ncard < 3 * Fintype.card V := by
  set n := Fintype.card V
  have hI5 := hα I hI
  have h1 := hId I hI
  have hlt : 16 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * n ^ 2 := by
    calc 16 * n * (n - I.ncard) ^ 2 = 8 * (2 * n * (n - I.ncard) ^ 2) := by ring
      _ < 8 * (25 * (n - 2 * I.ncard) * G.edgeSet.ncard) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = 25 * (n - 2 * I.ncard) * (8 * G.edgeSet.ncard) := by ring
      _ ≤ 25 * (n - 2 * I.ncard) * n ^ 2 := Nat.mul_le_mul_left _ h8e
  have hlt' : 16 * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * n := by
    have hmul : n * (16 * (n - I.ncard) ^ 2) < n * (25 * (n - 2 * I.ncard) * n) := by
      calc n * (16 * (n - I.ncard) ^ 2) = 16 * n * (n - I.ncard) ^ 2 := by ring
        _ < 25 * (n - 2 * I.ncard) * n ^ 2 := hlt
        _ = n * (25 * (n - 2 * I.ncard) * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  zify [show I.ncard ≤ n by omega, show 2 * I.ncard ≤ n by omega] at hlt'
  by_contra hge; push_neg at hge
  have hgeZ : (3 : ℤ) * (n : ℤ) ≤ 8 * (I.ncard : ℤ) := by exact_mod_cast hge
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  nlinarith only [hlt', hgeZ, hnZ]

private lemma sorted_pair_covering_5col {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnot4 : ¬ G.Colorable 4)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hpair5 : ∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤ 2 * ((Finset.univ.filter (fun v => c v = i0)).card +
                            (Finset.univ.filter (fun v => c v = j0)).card)) :
    ∃ c : G.Coloring (Fin 5), let C : Fin 5 → Set V := fun i => {v | c v = i}
      (C 4).ncard ≤ (C 3).ncard ∧ (C 3).ncard ≤ (C 2).ncard ∧
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 4).ncard ∧
      Fintype.card V ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
      Fintype.card V ≤ 4 * (C 0).ncard ∧
      Fintype.card V ^ 2 < 50 * (G.induce (C 0 ∪ C 1)).edgeSet.ncard := by
  classical
  obtain ⟨c0, i0, j0, hij0, hcov0⟩ := hpair5
  let sz0 : Fin 5 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 5) := Tuple.sort (fun i : Fin 5 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let Cf : Fin 5 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 5, #(Cf i) = sz0 (ord i) := by
    intro i; dsimp [Cf, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 5, i ≤ j → #(Cf j) ≤ #(Cf i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 5 => OrderDual.toDual (sz0 t)) hij
  have hC_set : ∀ i : Fin 5, {v : V | c v = i} = (Cf i : Set V) := by
    intro i; ext v; simp [Cf]
  have hC_ncard : ∀ i : Fin 5, ({v : V | c v = i} : Set V).ncard = #(Cf i) := by
    intro i; rw [hC_set i, Set.ncard_coe_finset]
  have hC4_pos : 0 < #(Cf 4) := by
    by_contra h0; push_neg at h0
    apply hnot4
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne4 : c v ≠ 4 := fun hv4 => by
        have hmem : v ∈ Cf 4 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv4⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  let a : Fin 5 := ord.symm i0
  let b : Fin 5 := ord.symm j0
  have hab : a ≠ b := fun h => hij0 (ord.symm.injective h)
  have hsz_a : sz0 i0 = #(Cf a) := by rw [hC_card a]; dsimp [a]; rw [Equiv.apply_symm_apply]
  have hsz_b : sz0 j0 = #(Cf b) := by rw [hC_card b]; dsimp [b]; rw [Equiv.apply_symm_apply]
  have hsum_le : #(Cf a) + #(Cf b) ≤ #(Cf 0) + #(Cf 1) := by
    have h0a : #(Cf a) ≤ #(Cf 0) := hmono 0 a (Fin.zero_le a)
    have h0b : #(Cf b) ≤ #(Cf 0) := hmono 0 b (Fin.zero_le b)
    by_cases ha0 : a = 0
    · have hb1 : (1 : Fin 5) ≤ b := by
        have hne : b ≠ 0 := fun hb0 => hab (ha0.trans hb0.symm)
        exact Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr (fun h => hne (Fin.ext h)))
      have h1b : #(Cf b) ≤ #(Cf 1) := hmono 1 b hb1
      rw [ha0]; omega
    · have ha1 : (1 : Fin 5) ≤ a :=
        Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr (fun h => ha0 (Fin.ext h)))
      have h1a : #(Cf a) ≤ #(Cf 1) := hmono 1 a ha1
      omega
  have h01_cov : Fintype.card V ≤ 2 * (#(Cf 0) + #(Cf 1)) := by
    have hcov0' : Fintype.card V ≤ 2 * (sz0 i0 + sz0 j0) := hcov0
    omega
  have hC0_4 : Fintype.card V ≤ 4 * #(Cf 0) := by
    have := hmono 0 1 (by decide); omega
  have hdisj01 : Disjoint (Cf 0) (Cf 1) :=
    Finset.disjoint_left.mpr fun v h0 h1 => by
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
  have h01_ncard : ({v : V | c v = 0} ∪ {v : V | c v = 1} : Set V).ncard = #(Cf 0) + #(Cf 1) := by
    have hunion : ({v : V | c v = 0} ∪ {v : V | c v = 1} : Set V) = ((Cf 0 ∪ Cf 1 : Finset V) : Set V) := by
      rw [hC_set 0, hC_set 1]
      exact (Finset.coe_union (Cf 0) (Cf 1)).symm
    rw [hunion, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj01]
  have he01 : Fintype.card V ^ 2 < 50 * (G.induce ({v : V | c v = 0} ∪ {v : V | c v = 1})).edgeSet.ncard := by
    apply hH; rw [h01_ncard]; omega
  refine ⟨c, ?_⟩
  dsimp only
  simp_rw [hC_ncard]
  exact ⟨hmono 3 4 (by decide), hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide),
    hC4_pos, h01_cov, hC0_4, he01⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1.H3 := by
  intro hH1 hH2
  intro V _ G
  dsimp only
  intro hTF hn16 he_lo he_hi hD hInd hcol5 hnot4 hpair5 _hnc5 _hmin hmax hR3_ex hPair
  classical
  by_contra hNoHalf
  push_neg at hNoHalf
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV => hNoHalf V' hV
  have hn_pos : 0 < Fintype.card V := by omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V := fun I hI => (hInd I hI).1
  have hId : ∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard := fun I hI => (hInd I hI).2.2
  have he32 : 32 ≤ G.edgeSet.ncard := by
    have h64 := min_critical_subgraph_edges G 4 16 hnot4 (fun S hSnot => by
      have hTF_S : (G.induce (S : Set V)).CliqueFree 3 := by
        intro t ht
        apply hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
        refine ⟨?_, by simp [ht.2]⟩
        intro a ha b hb hab
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
      have h16 := non_four_colorable_card_ge_sixteen (G.induce (S : Set V)) hTF_S hSnot
      simpa using h16)
    omega
  have hQ3 : ∀ W : Set V, (G.induce W).Colorable 3 → Fintype.card V ≤ 2 * W.ncard →
      let w : ℤ := W.ncard
      48 * w ^ 2 - 34 * w * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
        200 * ((G.induce W).edgeSet.ncard : ℤ) ∧
      22 * w * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
        100 * ((G.induce W).edgeSet.ncard : ℤ) := fun W hW3 hW =>
    let hf := three_color_subset_floors G W hW3 hn_pos hH hα hW
    ⟨hf.2.1, hf.2.2⟩
  obtain ⟨c, h43, h32, h21, h10, hC4_pos, h01_cov, hC0_4, he01⟩ :=
    sorted_pair_covering_5col G hnot4 hH hpair5
  dsimp only at h01_cov
  have hC_ind : ∀ i : Fin 5, G.IsIndepSet {v : V | c v = i} := fun i u hu v hv _ huv =>
    c.valid huv (hu.trans hv.symm)
  have hPair' : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let C := G.neighborSet u ∩ G.neighborSet w
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      8 * Fintype.card V ^ 2 < 25 * (Fintype.card V - 2 * C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 2 ∧ 5 ≤ R.ncard ∧ 5 ≤ (G.induce R).edgeSet.ncard ∧
      Fintype.card V ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard := by
    intro u w huw hnuw hcov
    obtain ⟨h8C, hRnb, hR5c, hR5e, heAB50, _, _, _, _⟩ := hPair u w huw hnuw hcov
    exact ⟨h8C, hRnb, hR5c, hR5e, heAB50⟩
  by_cases h8e : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · have hα38 : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V :=
      fun I hI => indep_lt_three_eighths_of_8e G hn_pos h8e hα hId I hI
    have hC0_38 := hα38 {v | c v = 0} (hC_ind 0)
    have hC1_38 := hα38 {v | c v = 1} (hC_ind 1)
    have h01_34 : 4 * (({v | c v = 0} : Set V).ncard + ({v | c v = 1} : Set V).ncard) < 3 * Fintype.card V := by omega
    have hC1_8 : Fintype.card V < 8 * ({v | c v = 1} : Set V).ncard := by omega
    obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn16 he32 he_lo h8e hD
      (fun I hI => ⟨hα38 I hI, (hInd I hI).2.1, (hInd I hI).2.2⟩) hQ3 hcol5 hnot4
      ⟨c, h43, h32, h21, h10, hC4_pos, h01_cov, h01_34, hC0_4, hC1_8, he01⟩ hmax hR3_ex hPair'
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push_neg at h8e
    have hC0_5 := hα {v | c v = 0} (hC_ind 0)
    have hC1_5 := hα {v | c v = 1} (hC_ind 1)
    have h01_45 : 5 * (({v | c v = 0} : Set V).ncard + ({v | c v = 1} : Set V).ncard) < 4 * Fintype.card V := by omega
    have hC1_10 : Fintype.card V < 10 * ({v | c v = 1} : Set V).ncard := by omega
    obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn16 he32 h8e he_hi hD hInd hQ3 hcol5 hnot4
      ⟨c, h43, h32, h21, h10, hC4_pos, h01_cov, h01_45, hC0_4, hC1_10, he01⟩ hmax hR3_ex hPair'
    exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1
