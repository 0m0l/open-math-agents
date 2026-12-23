import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1`:
Proves Non-Uniform Fisher's inequality (Majumdar 1953) for pairwise-intersecting linear
hypergraphs (`F.card ≤ n`), and splits `R1.H2.R1.H2` (`13 ≤ n`, `2|b| < n`, `n < |L_{≥3}|`) into:
- `H1`: `(n - 1)`-degenerate `L_{≥3}` with any of: High-Slack Degeneracy of `L_2`,
  subcubic `G_2` (`Δ(G_2) ≤ 3`), or Bipartite `G_2` Galvin (`Δ(G_2) + t(u) + t(v) ≤ n`).
- `H2`: Dense `L_{≥3}` `n`-core `S_3 ⊆ L_{≥3}` with `n + 2 ≤ |S_3|` (eliminating `|L_{≥3}| = n + 1`
  unconditionally via Non-Uniform Fisher).
- `H3`: `(n - 1)`-degenerate `L_{≥3}` with a nonempty High-Slack core `E ⊆ L_2` satisfying
  `6 ≤ deg_E(u) + deg_E(v)` on every edge, `∃ v, 4 ≤ d_2(v)`, and no Bipartite `G_2` Galvin cover. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma pairwise_inter_card_le {n : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ F, 2 ≤ a.card)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card = 1) :
    F.card ≤ n := by
  classical
  let f : (↥F → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x v => ∑ a : ↥F, if v ∈ a.1 then x a else 0
      map_add' := fun x y => by
        ext v; dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h]
      map_smul' := fun r x => by
        ext v; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsq0 : ∑ v : Fin n, (f x v) ^ 2 = 0 := by simp [hx]
    have hexpand : ∑ v : Fin n, (f x v) ^ 2 =
        ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 + (∑ a : ↥F, x a) ^ 2 := by
      have h1 : ∀ v : Fin n, (f x v) ^ 2 =
          ∑ a : ↥F, ∑ b : ↥F, if v ∈ a.1 ∩ b.1 then x a * x b else 0 := by
        intro v
        rw [sq, show f x v = ∑ a : ↥F, if v ∈ a.1 then x a else 0 from rfl, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : v ∈ a.1 <;> by_cases hb : v ∈ b.1 <;> simp [ha, hb]
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ a : ↥F, ∑ b : ↥F, ((a.1 ∩ b.1).card : ℚ) * (x a * x b)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : Finset.univ.filter (fun v => v ∈ a.1 ∩ b.1) = a.1 ∩ b.1 := by ext v; simp
        rw [this]
      · have h2 : (∑ a : ↥F, x a) ^ 2 = ∑ a : ↥F, ∑ b : ↥F, x a * x b := by
          rw [sq, Finset.sum_mul_sum]
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : ((a.1 ∩ a.1).card : ℚ) * (x a * x a) =
            ((a.1.card : ℚ) - 1) * (x a) ^ 2 + x a * x a := by
          rw [Finset.inter_self, sq]; ring
        have hoff : ∑ b ∈ Finset.univ.erase a, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) =
            ∑ b ∈ Finset.univ.erase a, x a * x b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h.symm)
          rw [hlin a.1 a.2 b.1 b.2 hne]; simp
        rw [hdiag, hoff]; ring
    rw [hexpand] at hsq0
    have hterm_nn : ∀ a : ↥F, 0 ≤ ((a.1.card : ℚ) - 1) * (x a) ^ 2 := fun a => by
      have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 := Finset.sum_nonneg fun a _ => hterm_nn a
    have hsq_nn : 0 ≤ (∑ a : ↥F, x a) ^ 2 := sq_nonneg _
    have hsum0 : ∑ a : ↥F, ((a.1.card : ℚ) - 1) * (x a) ^ 2 = 0 := by linarith
    ext a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nn b)).mp hsum0 a (Finset.mem_univ a)
    have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
    have hxsq : (x a) ^ 2 = 0 := (mul_eq_zero.mp ha0).resolve_left (by linarith)
    exact sq_eq_zero_iff.mp hxsq
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hrank

private lemma deg2_add_two_t_le_red {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    (L.filter (fun a => a.card = 2 ∧ v ∈ a)).card +
      2 * (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)).card ≤ n - 1 := by
  classical
  let Lv := L.filter (fun a => v ∈ a)
  have hdisj : (Lv : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have hne_w : w ≠ v := (Finset.mem_erase.mp hw1).1
    have hsub : ({v, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw1).2, (Finset.mem_erase.mp hw2).2⟩
    have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hne_w.symm).symm.trans_le (Finset.card_le_card hsub)
    have h1 := hlin a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 hne
    omega
  have hbi_sub : Lv.biUnion (fun a => a.erase v) ⊆ Finset.univ.erase v := fun w hw => by
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwa).1, Finset.mem_univ w⟩
  have hsum_le : Lv.sum (fun a => a.card - 1) ≤ n - 1 := by
    calc Lv.sum (fun a => a.card - 1)
        = Lv.sum (fun a => (a.erase v).card) := Finset.sum_congr rfl fun a ha =>
            (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
      _ = (Lv.biUnion (fun a => a.erase v)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hbi_sub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let L2v := L.filter (fun a => a.card = 2 ∧ v ∈ a)
  let L3v := L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)
  have hpart_disj : Disjoint L2v L3v :=
    Finset.disjoint_filter.mpr fun a _ h2 h3 => by omega
  have hpart_sub : L2v ∪ L3v ⊆ Lv := fun a ha => by
    rcases Finset.mem_union.mp ha with h2 | h3
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.2⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3).1, (Finset.mem_filter.mp h3).2.2⟩
  have h1 : L2v.card = L2v.sum (fun a => a.card - 1) := by
    calc L2v.card = L2v.sum (fun _ => 1) := by simp
      _ = L2v.sum (fun a => a.card - 1) := Finset.sum_congr rfl fun a ha => by
          have := (Finset.mem_filter.mp ha).2.1; omega
  have h2 : 2 * L3v.card ≤ L3v.sum (fun a => a.card - 1) := by
    calc 2 * L3v.card = L3v.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ L3v.sum (fun a => a.card - 1) := Finset.sum_le_sum fun a ha => by
          have := (Finset.mem_filter.mp ha).2.1; omega
  have hsum_union : (L2v ∪ L3v).sum (fun a => a.card - 1) ≤ Lv.sum (fun a => a.card - 1) :=
    Finset.sum_le_sum_of_subset hpart_sub
  rw [Finset.sum_union hpart_disj] at hsum_union
  have _ := hsize
  have _ := hcov
  change L2v.card + 2 * L3v.card ≤ n - 1
  omega

/-- H1: `(n - 1)`-degenerate `L_{≥3}` with High-Slack Degenerate `L_2`, subcubic `G_2`, or Bipartite `G_2` Galvin. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    ((∀ E ⊆ L2, E.Nonempty → ∃ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
        (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1) ∨
     (∀ v : Fin n, (L2.filter fun e => v ∈ e).card ≤ 3) ∨
     (∃ A : Finset (Fin n), (∀ e ∈ L2, (e ∩ A).card = 1) ∧
       ∃ D : ℕ, (∀ v : Fin n, (L2.filter fun e => v ∈ e).card ≤ D) ∧
       ∀ e ∈ L2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
         D + (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Dense `L_{≥3}` `n`-core (`n + 2 ≤ |S_3| ≤ |L_{≥3}|` via Non-Uniform Fisher). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
    (∀ b ∈ L, 2 * b.card < n) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
    (∃ S3 ⊆ L.filter (fun a => 3 ≤ a.card), n + 2 ≤ S3.card ∧
      ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `(n - 1)`-degenerate `L_{≥3}` with non-subcubic, non-Galvin-bipartite `L_2` High-Slack core (`deg_E(u) + deg_E(v) ≥ 6`). -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
    (∀ b ∈ L, 2 * b.card < n) →
    n < (L.filter fun a => 3 ≤ a.card).card →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E ⊆ L2, E.Nonempty ∧ ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
        (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ∧
      6 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card) →
    (∃ v : Fin n, 4 ≤ (L2.filter fun e => v ∈ e).card) →
    ¬ (∃ A : Finset (Fin n), (∀ e ∈ L2, (e ∩ A).card = 1) ∧
      ∃ D : ℕ, (∀ v : Fin n, (L2.filter fun e => v ∈ e).card ≤ D) ∧
      ∀ e ∈ L2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        D + (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 n L hn13 hsize hlin hcov hcore _ hnot13 hsmall hext1 _ hdense _
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  by_cases hdeg3 : ∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n
  · by_cases hE1 : ∀ E ⊆ L2, E.Nonempty → ∃ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
        (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1
    · exact h1 n L hn13 hsize hlin hcov hdeg3 (Or.inl hE1)
    · by_cases hE2 : ∀ v : Fin n, (L2.filter fun e => v ∈ e).card ≤ 3
      · exact h1 n L hn13 hsize hlin hcov hdeg3 (Or.inr (Or.inl hE2))
      · by_cases hE3 : ∃ A : Finset (Fin n), (∀ e ∈ L2, (e ∩ A).card = 1) ∧
            ∃ D : ℕ, (∀ v : Fin n, (L2.filter fun e => v ∈ e).card ≤ D) ∧
            ∀ e ∈ L2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              D + (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n
        · exact h1 n L hn13 hsize hlin hcov hdeg3 (Or.inr (Or.inr hE3))
        · push Not at hE1 hE2
          obtain ⟨E, hEL2, hEne, hEmin⟩ := hE1
          obtain ⟨v4, hv4⟩ := hE2
          have hEcore : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              n + 2 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
                (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ∧
              6 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card := by
            intro e he u hu v hv huv
            have hge := hEmin e he u hu v hv huv
            have hEu : (E.filter fun f => u ∈ f).card ≤ (L.filter fun a => a.card = 2 ∧ u ∈ a).card :=
              Finset.card_le_card fun f hf => by
                obtain ⟨hfE, huf⟩ := Finset.mem_filter.mp hf
                obtain ⟨hfL, hf2⟩ := Finset.mem_filter.mp (hEL2 hfE)
                exact Finset.mem_filter.mpr ⟨hfL, hf2, huf⟩
            have hEv : (E.filter fun f => v ∈ f).card ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card :=
              Finset.card_le_card fun f hf => by
                obtain ⟨hfE, hvf⟩ := Finset.mem_filter.mp hf
                obtain ⟨hfL, hf2⟩ := Finset.mem_filter.mp (hEL2 hfE)
                exact Finset.mem_filter.mpr ⟨hfL, hf2, hvf⟩
            have hL3u : (L3.filter fun a => u ∈ a).card = (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card := by
              congr 1; ext a; simp [L3, and_assoc]
            have hL3v : (L3.filter fun a => v ∈ a).card = (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card := by
              congr 1; ext a; simp [L3, and_assoc]
            have hdu := deg2_add_two_t_le_red hsize hlin hcov u
            have hdv := deg2_add_two_t_le_red hsize hlin hcov v
            omega
          exact h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall hdense hdeg3
            ⟨E, hEL2, hEne, hEcore⟩ ⟨v4, by change 3 < (L2.filter fun e => v4 ∈ e).card at hv4; change 4 ≤ (L2.filter fun e => v4 ∈ e).card; omega⟩ hE3
  · push Not at hdeg3
    obtain ⟨S3, hS3L, hS3ne, hS3deg⟩ := hdeg3
    obtain ⟨a₀, ha₀⟩ := hS3ne
    have hS3_ge1 : n + 1 ≤ S3.card := by
      have h1 := hS3deg a₀ ha₀
      have h2 : ((S3.erase a₀).filter fun b => (a₀ ∩ b).Nonempty).card ≤ (S3.erase a₀).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h3 := Finset.card_erase_add_one ha₀
      omega
    have hS3_ne : S3.card ≠ n + 1 := by
      intro heq
      have hpair : ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).card = 1 := by
        intro a ha b hb hne
        have hdeg_a := hS3deg a ha
        have herase_card : (S3.erase a).card = n := by
          have := Finset.card_erase_add_one ha; omega
        have hfilt_eq : (S3.erase a).filter (fun c => (a ∩ c).Nonempty) = S3.erase a :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hb_mem : b ∈ (S3.erase a).filter (fun c => (a ∩ c).Nonempty) := by
          rw [hfilt_eq]; exact Finset.mem_erase.mpr ⟨hne.symm, hb⟩
        have hpos : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (Finset.mem_filter.mp hb_mem).2
        have hle1 := hlin a (Finset.mem_filter.mp (hS3L ha)).1 b (Finset.mem_filter.mp (hS3L hb)).1 hne
        omega
      have hfish := pairwise_inter_card_le S3 (fun a ha => hsize a (Finset.mem_filter.mp (hS3L ha)).1) hpair
      omega
    exact h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hext1 ⟨S3, hS3L, by omega, hS3deg⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1
