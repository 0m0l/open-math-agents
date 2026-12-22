import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H2

/-!
# Erdős 128, 4-Colorable Heavy-Edge Case A (`H3.R1.H3.R1.H2`):
# Lower-Sliver Case 4B Refutation (`1000·α < 358·n`, `39·n < 1000·|C_3| < 220·n`)
# and Upper-Density Case 4A / Case 4B Stratification

Directly inside this reduction (all finite `n ≥ 12`, zero `sorry`, standard axioms only), we prove:
1. **Lower-density sliver (`H1`, `11196·n^2 < 100000·e`, `250·e ≤ 29·n^2`)**:
   - **Refutes Case 4B** (`2*(|C_1|+|C_2|) ≤ n` forces `29·n^2 < 250·e`, contradiction), leaving only Case 4A.
   - Tightens independence number from `α < 2n/5` to **`1000·|I| < 358·n`** (`20·(n - |I|)^2 < 29·n·(n - 2·|I|)`).
   - Proves the exact quadratic **`116·|C_3|^2 + n^2 < 30·n·|C_3|`** on the smallest color class, trapping
     **`39·n < 1000·|C_3| ∧ 1000·|C_3| < 220·n`**, alongside `n < 4·|C_0|`, `n < 4·|C_1|`, `n < 10·|C_2|`.
2. **Upper-density Case 4A (`H2`, `29·n^2 < 250·e`, `5·e < n^2`, `n < 2·(|C_1| + |C_2|)`)**:
   - Proves `4·|C_3| < n`, `n < 4·|C_0|`, `n < 4·|C_1|`, `n < 10·|C_2|`, and
     **`3·n^3·(n - |C_3|) < 25·(n - 2·|C_3|)·(n + 2·|C_3|)·e`**.
3. **Upper-density Case 4B (`H3`, `29·n^2 < 250·e`, `5·e < n^2`, `2·(|C_1| + |C_2|) ≤ n`)**:
   - Proves **`n^3·(n - |C_0|) < 50·|C_0|·(n - 2·|C_0|)·e`**, `n ≤ 4·|C_0|`, `4·|C_2| ≤ n`,
     `4·|C_3| ≤ n`, and `n ≤ 2·(|C_0| + |C_3|)`.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H2_R1

/-- `H1`: 4-colorable heavy-edge Case A lower sliver (`11196·n^2 < 100000·e`, `250·e ≤ 29·n^2`,
Case 4B refuted, `1000·α < 358·n`, `116·|C_3|^2 + n^2 < 30·n·|C_3|`, `39·n < 1000·|C_3| < 220·n`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 11196 * n ^ 2 < 100000 * e → 250 * e ≤ 29 * n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 358 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 2 * ((C 1).ncard + (C 2).ncard) ∧ n < 4 * (C 1).ncard ∧ n < 10 * (C 2).ncard ∧
      116 * (C 3).ncard ^ 2 + n ^ 2 < 30 * n * (C 3).ncard ∧
      39 * n < 1000 * (C 3).ncard ∧ 1000 * (C 3).ncard < 220 * n) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ 0 < eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: 4-colorable heavy-edge Case A upper-density Case 4A (`29·n^2 < 250·e`, `5·e < n^2`,
`n < 2·(|C_1| + |C_2|)`, `4·|C_3| < n`, `3·n^3·(n - |C_3|) < 25·(n - 2·|C_3|)·(n + 2·|C_3|)·e`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 29 * n ^ 2 < 250 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 3).ncard ∧ 4 * (C 3).ncard < n ∧ n < 4 * (C 1).ncard ∧ n < 10 * (C 2).ncard ∧
      n < 2 * ((C 1).ncard + (C 2).ncard) ∧
      3 * n ^ 3 * (n - (C 3).ncard) < 25 * (n - 2 * (C 3).ncard) * (n + 2 * (C 3).ncard) * e) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ 0 < eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: 4-colorable heavy-edge Case A upper-density Case 4B (`29·n^2 < 250·e`, `5·e < n^2`,
`2·(|C_1| + |C_2|) ≤ n`, `n^3·(n - |C_0|) < 50·|C_0|·(n - 2·|C_0|)·e`, `n ≤ 2·(|C_0| + |C_3|)`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 29 * n ^ 2 < 250 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 3).ncard ∧ 2 * ((C 1).ncard + (C 2).ncard) ≤ n ∧ n ≤ 2 * ((C 0).ncard + (C 3).ncard) ∧
      n ≤ 4 * (C 0).ncard ∧ 4 * (C 2).ncard ≤ n ∧
      n ^ 3 * (n - (C 0).ncard) < 50 * (C 0).ncard * (n - 2 * (C 0).ncard) * e) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ 0 < eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

private lemma color_class_sum_four_H2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 4)) :
    let C : Fin 4 → Set V := fun i => {v : V | c v = i}
    (C 0).ncard + (C 1).ncard + (C 2).ncard + (C 3).ncard = Fintype.card V := by
  dsimp only
  let Cf : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  have hnc : ∀ i : Fin 4, ({v : V | c v = i} : Set V).ncard = #(Cf i) := by
    intro i
    have hset : ({v : V | c v = i} : Set V) = (Cf i : Set V) := by ext v; simp [Cf]
    rw [hset, Set.ncard_coe_finset]
  simp_rw [hnc]
  have hsum : (∑ i : Fin 4, #(Cf i)) = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun v : V => c v)
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _)
    simpa [Cf] using h.symm
  rw [Fin.sum_univ_four] at hsum
  exact hsum

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1.H2 := by
  intro hH1 hH2 hH3
  intro V _ G
  dsimp only
  intro hTF hn12 he11196 he_hi hD hInd hQ h4 hnc3 _hs4 _hmin hmax hCaseA hPair
  classical
  by_contra hNoHalf
  push_neg at hNoHalf
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV => hNoHalf V' hV
  have hn_pos : 0 < Fintype.card V := by omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => (hInd I hI).1
  have hmax' : ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∀ a b : V, G.Adj a b →
        (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
          (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∑ v, (G.neighborSet v).ncard ^ 2) ≤
        ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard ∧
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
    rcases hmax with ⟨x, y, h1, h2, h3, h4', h5, _, _⟩
    exact ⟨x, y, h1, h2, h3, h4', h5⟩
  have hPair' : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let A := G.neighborSet u \ G.neighborSet w
      let B := G.neighborSet w \ G.neighborSet u
      let C := G.neighborSet u ∩ G.neighborSet w
      let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
      8 * Fintype.card V ^ 2 < 25 * (Fintype.card V - 2 * C.ncard) ^ 2 ∧
      0 < (G.induce R).edgeSet.ncard ∧
      Fintype.card V ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
      4 * Fintype.card V ^ 2 * R.ncard + Fintype.card V ^ 3 < 100 * G.edgeSet.ncard * R.ncard := by
    intro u w huw hnuw hcov
    obtain ⟨h8C, heRpos, heAB50, _, h4R⟩ := hPair u w huw hnuw hcov
    exact ⟨h8C, heRpos, heAB50, h4R⟩
  obtain ⟨_, c, h32, h21, h10, hC3_pos, _h01_ge, hC_5lt, h4AB⟩ :=
    sorted_four_coloring_H3 G hn_pos hH hα h4 hnc3
  have hCsum := color_class_sum_four_H2 G c
  dsimp only at h32 h21 h10 hC3_pos hC_5lt hCsum h4AB
  by_cases h29 : 250 * G.edgeSet.ncard ≤ 29 * Fintype.card V ^ 2
  · -- Lower density sliver: Case 4B is impossible!
    rcases h4AB with ⟨_, he29, _⟩ | ⟨h4A, h4A_exact⟩
    · omega
    · have hα358 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V := by
        intro I hI
        set n := Fintype.card V
        have hI5 := (hInd I hI).1
        have hId := (hInd I hI).2.2
        have h1 : 20 * n * (n - I.ncard) ^ 2 < 29 * (n - 2 * I.ncard) * n ^ 2 := by
          calc 20 * n * (n - I.ncard) ^ 2 = 10 * (2 * n * (n - I.ncard) ^ 2) := by ring
            _ < 10 * (25 * (n - 2 * I.ncard) * G.edgeSet.ncard) :=
                Nat.mul_lt_mul_of_pos_left hId (by decide)
            _ = (n - 2 * I.ncard) * (250 * G.edgeSet.ncard) := by ring
            _ ≤ (n - 2 * I.ncard) * (29 * n ^ 2) := Nat.mul_le_mul_left _ h29
            _ = 29 * (n - 2 * I.ncard) * n ^ 2 := by ring
        have h2 : n * (20 * (n - I.ncard) ^ 2) < n * (29 * (n - 2 * I.ncard) * n) := by
          calc n * (20 * (n - I.ncard) ^ 2) = 20 * n * (n - I.ncard) ^ 2 := by ring
            _ < 29 * (n - 2 * I.ncard) * n ^ 2 := h1
            _ = n * (29 * (n - 2 * I.ncard) * n) := by ring
        have h3 := Nat.lt_of_mul_lt_mul_left h2
        zify [show I.ncard ≤ n by omega, show 2 * I.ncard ≤ n by omega] at h3
        have h3_exp : 20 * (I.ncard : ℤ) ^ 2 + 18 * (n : ℤ) * (I.ncard : ℤ) - 9 * (n : ℤ) ^ 2 < 0 := by
          have hexp : 20 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 - 29 * ((n : ℤ) - 2 * (I.ncard : ℤ)) * (n : ℤ) =
              20 * (I.ncard : ℤ) ^ 2 + 18 * (n : ℤ) * (I.ncard : ℤ) - 9 * (n : ℤ) ^ 2 := by ring
          linarith
        by_contra hge; push_neg at hge
        have hge_z : (358 : ℤ) * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
        have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        set u : ℤ := 1000 * (I.ncard : ℤ) - 358 * (n : ℤ)
        have hu : 0 ≤ u := by dsimp [u]; linarith
        have hid : 1000000 * (20 * (I.ncard : ℤ) ^ 2 + 18 * (n : ℤ) * (I.ncard : ℤ) - 9 * (n : ℤ) ^ 2) =
            20 * u ^ 2 + 32320 * u * (n : ℤ) + 7280 * (n : ℤ) ^ 2 := by dsimp [u]; ring
        nlinarith only [hu, hn_z, h3_exp, hid]
      have hC3_quad : 116 * ({v | c v = 3} : Set V).ncard ^ 2 + Fintype.card V ^ 2 <
          30 * Fintype.card V * ({v | c v = 3} : Set V).ncard := by
        set n := Fintype.card V
        set c3 := ({v | c v = 3} : Set V).ncard
        have hc3_lt : 2 * c3 < n := by have := hC_5lt 3; omega
        have h1 : 30 * n ^ 3 * (n - c3) < 29 * (n - 2 * c3) * (n + 2 * c3) * n ^ 2 := by
          calc 30 * n ^ 3 * (n - c3) = 10 * (3 * n ^ 3 * (n - c3)) := by ring
            _ < 10 * (25 * (n - 2 * c3) * (n + 2 * c3) * G.edgeSet.ncard) :=
                Nat.mul_lt_mul_of_pos_left h4A_exact (by decide)
            _ = (n - 2 * c3) * (n + 2 * c3) * (250 * G.edgeSet.ncard) := by ring
            _ ≤ (n - 2 * c3) * (n + 2 * c3) * (29 * n ^ 2) := Nat.mul_le_mul_left _ h29
            _ = 29 * (n - 2 * c3) * (n + 2 * c3) * n ^ 2 := by ring
        have h2 : n ^ 2 * (30 * n * (n - c3)) < n ^ 2 * (29 * (n - 2 * c3) * (n + 2 * c3)) := by
          calc n ^ 2 * (30 * n * (n - c3)) = 30 * n ^ 3 * (n - c3) := by ring
            _ < 29 * (n - 2 * c3) * (n + 2 * c3) * n ^ 2 := h1
            _ = n ^ 2 * (29 * (n - 2 * c3) * (n + 2 * c3)) := by ring
        have h3 := Nat.lt_of_mul_lt_mul_left h2
        zify [show c3 ≤ n by omega, show 2 * c3 ≤ n by omega] at h3
        have hid : 30 * (n : ℤ) * ((n : ℤ) - (c3 : ℤ)) - 29 * ((n : ℤ) - 2 * (c3 : ℤ)) * ((n : ℤ) + 2 * (c3 : ℤ)) =
            116 * (c3 : ℤ) ^ 2 + (n : ℤ) ^ 2 - 30 * (n : ℤ) * (c3 : ℤ) := by ring
        have h4z : 116 * (c3 : ℤ) ^ 2 + (n : ℤ) ^ 2 < 30 * (n : ℤ) * (c3 : ℤ) := by linarith
        exact_mod_cast h4z
      have hC3_39 : 39 * Fintype.card V < 1000 * ({v | c v = 3} : Set V).ncard := by
        set n := Fintype.card V
        set c3 := ({v | c v = 3} : Set V).ncard
        by_contra hle; push_neg at hle
        have hle_z : 1000 * (c3 : ℤ) ≤ 39 * (n : ℤ) := by exact_mod_cast hle
        have hq_z : 116 * (c3 : ℤ) ^ 2 + (n : ℤ) ^ 2 < 30 * (n : ℤ) * (c3 : ℤ) := by exact_mod_cast hC3_quad
        have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        set u : ℤ := 39 * (n : ℤ) - 1000 * (c3 : ℤ)
        have hu : 0 ≤ u := by dsimp [u]; linarith
        have hid : 1000000 * (116 * (c3 : ℤ) ^ 2 - 30 * (n : ℤ) * (c3 : ℤ) + (n : ℤ) ^ 2) =
            116 * u ^ 2 + 20952 * u * (n : ℤ) + 6436 * (n : ℤ) ^ 2 := by dsimp [u]; ring
        nlinarith only [hu, hn_z, hq_z, hid]
      have hC3_220 : 1000 * ({v | c v = 3} : Set V).ncard < 220 * Fintype.card V := by
        set n := Fintype.card V
        set c3 := ({v | c v = 3} : Set V).ncard
        by_contra hge; push_neg at hge
        have hge_z : 220 * (n : ℤ) ≤ 1000 * (c3 : ℤ) := by exact_mod_cast hge
        have hq_z : 116 * (c3 : ℤ) ^ 2 + (n : ℤ) ^ 2 < 30 * (n : ℤ) * (c3 : ℤ) := by exact_mod_cast hC3_quad
        have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        set u : ℤ := 1000 * (c3 : ℤ) - 220 * (n : ℤ)
        have hu : 0 ≤ u := by dsimp [u]; linarith
        have hid : 1000000 * (116 * (c3 : ℤ) ^ 2 - 30 * (n : ℤ) * (c3 : ℤ) + (n : ℤ) ^ 2) =
            116 * u ^ 2 + 21040 * u * (n : ℤ) + 14400 * (n : ℤ) ^ 2 := by dsimp [u]; ring
        nlinarith only [hu, hn_z, hq_z, hid]
      have hC1_4 : Fintype.card V < 4 * ({v | c v = 1} : Set V).ncard := by omega
      have hC2_10 : Fintype.card V < 10 * ({v | c v = 2} : Set V).ncard := by
        have := hC_5lt 0; have := hC_5lt 1; omega
      obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 he11196 h29 hD
        (fun I hI => ⟨hα358 I hI, (hInd I hI).2.1, (hInd I hI).2.2⟩) hQ h4 hnc3
        ⟨c, h32, h21, h10, h4A, hC1_4, hC2_10, hC3_quad, hC3_39, hC3_220⟩
        hmax' hCaseA hPair'
      exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push_neg at h29
    rcases h4AB with ⟨h4B, _, h4B_exact⟩ | ⟨h4A, h4A_exact⟩
    · -- Upper density Case 4B
      have h03_ge : Fintype.card V ≤ 2 * (({v | c v = 0} : Set V).ncard + ({v | c v = 3} : Set V).ncard) := by omega
      have hC0_4 : Fintype.card V ≤ 4 * ({v | c v = 0} : Set V).ncard := by omega
      have hC2_4 : 4 * ({v | c v = 2} : Set V).ncard ≤ Fintype.card V := by omega
      obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn12 h29 he_hi hD hInd hQ h4 hnc3
        ⟨c, h32, h21, h10, hC3_pos, h4B, h03_ge, hC0_4, hC2_4, h4B_exact⟩
        hmax' hCaseA hPair'
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · -- Upper density Case 4A
      have hC3_4 : 4 * ({v | c v = 3} : Set V).ncard < Fintype.card V := by omega
      have hC1_4 : Fintype.card V < 4 * ({v | c v = 1} : Set V).ncard := by omega
      have hC2_10 : Fintype.card V < 10 * ({v | c v = 2} : Set V).ncard := by
        have := hC_5lt 0; have := hC_5lt 1; omega
      obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 h29 he_hi hD hInd hQ h4 hnc3
        ⟨c, h32, h21, h10, hC3_pos, hC3_4, hC1_4, hC2_10, h4A, h4A_exact⟩
        hmax' hCaseA hPair'
      exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H2_R1
