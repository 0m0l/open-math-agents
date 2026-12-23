import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H4.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H4

/-!
# Erdős 128, Deep Non-4-Colorable Heavy-Edge Case A (`H3.R1.H3.R1.H4`):
# Critical-Subgraph Edge Floors (`17 ≤ e(G[R])`, `32 ≤ e`, `40 ≤ e` when `¬ G.Colorable 5`)
# and Density / 5-Colorability Split

Directly inside this reduction (all finite `n ≥ 22`, zero `sorry`, standard axioms only), we prove:
1. **4-critical residual edge floor (`17 ≤ e(G[R])`)**:
   Every Case A pair `(u, w)` in `H4` has a non-3-colorable triangle-free complement `G[R]`.
   Its minimal non-3-colorable induced subgraph `S ⊆ R` has `11 ≤ |S|` (by
   `tf_le_ten_colorable_three`) and minimum degree `≥ 3`, hence `33 ≤ 2 * e(G[R])`, upgrading
   the residual edge floor from `5` to **`17 ≤ e(G[R])`**.
2. **5-critical / 6-critical global edge floors (`32 ≤ e`, and `40 ≤ e` when `¬ G.Colorable 5`)**:
   Every non-4-colorable triangle-free graph contains a 5-critical induced subgraph of size `≥ 16`
   and minimum degree `≥ 4` (`32 ≤ e`); if moreover `¬ G.Colorable 5`, a 6-critical induced
   subgraph of size `≥ 16` and minimum degree `≥ 5` gives **`40 ≤ e`**.
3. **3-way structural split (`H1`: `8·e ≤ n^2`, `H2`: `n^2 < 8·e ∧ G.Colorable 5`,
   `H3`: `n^2 < 8·e ∧ ¬ G.Colorable 5`)**:
   In `H1` (`1/9 < e/n^2 ≤ 1/8`), additionally proves **`8 * |I| < 3 * n`** for every independent
   set `I`.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H4_R1

/-- `H1`: Deep non-4-colorable heavy-edge Case A, lower density (`n^2 < 9·e`, `8·e ≤ n^2`,
`22 ≤ n`, `32 ≤ e`, `8·α < 3·n`, `∀` Case A pairs `11 ≤ |R| ∧ 17 ≤ e(G[R])`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → 32 ≤ e → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 3 ∧
      11 ≤ R.ncard ∧ 17 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: Deep non-4-colorable 5-colorable heavy-edge Case A, higher density (`n^2 < 8·e`, `5·e < n^2`,
`22 ≤ n`, `32 ≤ e`, `G.Colorable 5`, `∀` Case A pairs `11 ≤ |R| ∧ 17 ≤ e(G[R])`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → 32 ≤ e → n ^ 2 < 8 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    G.Colorable 5 → ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 3 ∧
      11 ≤ R.ncard ∧ 17 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: Deep non-5-colorable heavy-edge Case A, higher density (`n^2 < 8·e`, `5·e < n^2`,
`22 ≤ n`, `40 ≤ e`, `¬ G.Colorable 5`, `∀` Case A pairs `11 ≤ |R| ∧ 17 ≤ e(G[R])`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → 40 ≤ e → n ^ 2 < 8 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    ¬ G.Colorable 5 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 3 ∧
      11 ≤ R.ncard ∧ 17 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

private lemma induce_edgeSet_ncard_le_H4 {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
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

private lemma min_critical_subgraph_edges_H4 {V : Type} [Fintype V] (G : SimpleGraph V)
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
    have hS'_lt : #S' < Nat.find hexP :=
      (Finset.card_erase_lt_of_mem hv).trans_eq hScard
    have hS'_col : (G.induce (S' : Set V)).Colorable k := by
      by_contra hnot'
      exact Nat.find_min hexP hS'_lt ⟨S', rfl, hnot'⟩
    obtain ⟨c'⟩ := hS'_col
    let Nv : Finset V := S.filter (G.Adj v)
    let used : Finset (Fin k) :=
      Nv.attach.image (fun (x : {u // u ∈ Nv}) =>
        have hx : x.1 ∈ S.filter (G.Adj v) := x.2
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp hx).1
        have hxv : x.1 ≠ v := (G.ne_of_adj (Finset.mem_filter.mp hx).2).symm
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
    have hadj : G.Adj a.1 b.1 := hab
    by_cases ha : a.1 = v
    · have hb : b.1 ≠ v := by simpa only [ha] using (G.ne_of_adj hadj).symm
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
        have hva : G.Adj v a.1 := by simpa only [hb] using hadj.symm
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp a.2, hva⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid (show (G.induce (S' : Set V)).Adj _ _ from hab)
  have hsum : k * m ≤ 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    calc k * m ≤ k * #S := Nat.mul_le_mul_left k hm_le
      _ = ∑ _v ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, #(S.filter (G.Adj v)) := Finset.sum_le_sum hdeg_ge
      _ = 2 * (G.induce (S : Set V)).edgeSet.ncard := (two_mul_induce_edgeSet_ncard G S).symm
  have hle := induce_edgeSet_ncard_le_H4 G (S : Set V)
  omega

private lemma induce_cliqueFree_three {V : Type} (G : SimpleGraph V) (hTF : G.CliqueFree 3) (S : Set V) :
    (G.induce S).CliqueFree 3 := by
  intro t ht
  apply hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
  refine ⟨?_, by simp [ht.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
  exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h))

private lemma indep_lt_three_eighths_of_8e_H4 {V : Type} [Fintype V] (G : SimpleGraph V)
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

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1.H4 := by
  intro hH1 hH2 hH3
  intro V _ G
  dsimp only
  intro hTF hn22 he_lo he_hi hD hα hIc hId _hbip hnot4 hnc5 _hmin hmax hCaseA hPair
  classical
  by_contra hNoHalf
  push_neg at hNoHalf
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV => hNoHalf V' hV
  have hn_pos : 0 < Fintype.card V := by omega
  have he32 : 32 ≤ G.edgeSet.ncard := by
    have h64 := min_critical_subgraph_edges_H4 G 4 16 hnot4 (fun S hSnot => by
      have h16 := non_four_colorable_card_ge_sixteen (G.induce (S : Set V))
        (induce_cliqueFree_three G hTF (S : Set V)) hSnot
      simpa using h16)
    omega
  have hmax' : ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∀ a b : V, G.Adj a b →
        (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
          (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∑ v, (G.neighborSet v).ncard ^ 2) ≤
        ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard ∧
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
    rcases hmax with ⟨x, y, h1, h2, _, h4', h5, _, _, _, h9⟩
    exact ⟨x, y, h1, h2, h4', h5, h9⟩
  have hPair17 : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let C := G.neighborSet u ∩ G.neighborSet w
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      8 * Fintype.card V ^ 2 < 25 * (Fintype.card V - 2 * C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 3 ∧ 11 ≤ R.ncard ∧ 17 ≤ (G.induce R).edgeSet.ncard ∧
      Fintype.card V ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      4 * Fintype.card V ^ 2 * R.ncard + Fintype.card V ^ 3 < 100 * G.edgeSet.ncard * R.ncard := by
    intro u w huw hnuw hcov
    obtain ⟨_, _, _, _, h8C, _, hRnot3, hR11, _, heAB50, _, _, _, h4R⟩ := hPair u w huw hnuw hcov
    let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    have hTF_R : (G.induce R).CliqueFree 3 := induce_cliqueFree_three G hTF R
    have heR17 : 17 ≤ (G.induce R).edgeSet.ncard := by
      have h33 := min_critical_subgraph_edges_H4 (G.induce R) 3 11 hRnot3 (fun S hSnot => by
        by_contra hlt; push_neg at hlt
        have hle10 : Fintype.card (S : Set R) ≤ 10 := by simpa using Nat.le_of_lt_succ hlt
        exact hSnot (tf_le_ten_colorable_three (Fintype.card (S : Set R)) hle10
          (S : Set R) ((G.induce R).induce (S : Set R)) rfl
          (induce_cliqueFree_three (G.induce R) hTF_R (S : Set R))))
      omega
    exact ⟨h8C, hRnot3, hR11, heR17, heAB50, h4R⟩
  by_cases h8e : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · have hα38 : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V :=
      fun I hI => indep_lt_three_eighths_of_8e_H4 G hn_pos h8e hα hId I hI
    obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn22 he32 he_lo h8e hD
      (fun I hI => ⟨hα38 I hI, hIc I hI, hId I hI⟩) hnot4 hnc5 hmax' hCaseA hPair17
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push_neg at h8e
    by_cases h5 : G.Colorable 5
    · obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn22 he32 h8e he_hi hD
        (fun I hI => ⟨hα I hI, hIc I hI, hId I hI⟩) h5 hnot4 hnc5 hmax' hCaseA hPair17
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · have he40 : 40 ≤ G.edgeSet.ncard := by
        have h80 := min_critical_subgraph_edges_H4 G 5 16 h5 (fun S hSnot => by
          have hSnot4 : ¬ (G.induce (S : Set V)).Colorable 4 := fun hS4 => by
            obtain ⟨c4⟩ := hS4
            exact hSnot ⟨SimpleGraph.Coloring.mk (fun v => (c4 v).castSucc)
              (fun huv h => c4.valid huv (Fin.castSucc_injective 4 h))⟩
          have h16 := non_four_colorable_card_ge_sixteen (G.induce (S : Set V))
            (induce_cliqueFree_three G hTF (S : Set V)) hSnot4
          simpa using h16)
        omega
      obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn22 he40 h8e he_hi hD
        (fun I hI => ⟨hα I hI, hIc I hI, hId I hI⟩) h5 hnc5 hmax' hCaseA hPair17
      exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H4_R1
