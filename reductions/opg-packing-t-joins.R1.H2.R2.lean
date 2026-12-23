import OMAReductions.R_opg_packing_t_joins_R1

/-!
# Reduction of `opg-packing-t-joins.R1.H2`

Proves unconditionally:
1. Any graph containing the five-set parity branch-set obstruction `B : Fin 5 → Finset W` has at
   least `6` vertices (`6 ≤ Fintype.card W`), since `B 0, ..., B 4` are pairwise disjoint, each is
   nonempty (induced-connected), and `B 1` has even positive cardinality `≥ 2`.
2. All cut-connectivity values `k ≤ 3` are discharged vacuously with `m = 0` once `c ≥ 2`.

Splits the remaining `4 ≤ k`, `6 ≤ Fintype.card W` problem by parity of `k`:
- `H1`: even odd-cut connectivity (`4 ≤ k`, `Even k`), and
- `H2`: odd odd-cut connectivity (`5 ≤ k`, `Odd k`).
-/

namespace OMA.R_opg_packing_t_joins_R1_H2_R2

open Finset OMA.S_opg_packing_t_joins

private lemma card_ge_six_of_obstruction {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W)
    (hobs : ∃ B : Fin 5 → Finset W,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ((SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))).induce (B i : Set W)).Connected) ∧
      (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
      (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
        ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))) :
    6 ≤ Fintype.card W := by
  obtain ⟨B, hdisj, hconn, hodd, _⟩ := hobs
  have hpos : ∀ i : Fin 5, 1 ≤ (B i).card := by
    intro i
    obtain ⟨⟨v, hv⟩⟩ := (hconn i).nonempty
    exact Finset.card_pos.mpr ⟨v, hv⟩
  have hB1_ge2 : 2 ≤ (B 1).card := by
    have hnot_odd : ¬ Odd (B 1).card := by
      intro ho
      exact (hodd 1).mp ho rfl
    have heven : Even (B 1).card := Nat.not_odd_iff_even.mp hnot_odd
    have hp1 := hpos 1
    rcases heven with ⟨t, ht⟩
    omega
  have hsum_eq : (Finset.univ.biUnion B).card = ∑ i : Fin 5, (B i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisj hij)
  have hle_univ : (Finset.univ.biUnion B).card ≤ Fintype.card W :=
    Finset.card_le_univ _
  have hsum_ge : 6 ≤ ∑ i : Fin 5, (B i).card := by
    rw [Fin.sum_univ_five]
    have h0 := hpos 0
    have h2 := hpos 2
    have h3 := hpos 3
    have h4 := hpos 4
    omega
  omega

/-- Approximate packing in bipartite all-terminal graphs with the parity branch-set obstruction,
`6 ≤ |W|`, and even odd-cut connectivity `4 ≤ k`. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (color : W → Bool),
    let G := SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))
    6 ≤ Fintype.card W →
    (∀ e, ∃ a b, ends e = s(a, b) ∧ color a ≠ color b) →
    Even (Fintype.card W) →
    (∃ B : Fin 5 → Finset W,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (G.induce (B i : Set W)).Connected) ∧
      (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
      (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
        ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))) →
    ∀ k : ℕ, 4 ≤ k → Even k →
      (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y).card) →
      ∃ (m : ℕ) (S : Fin m → Finset F), (∀ i, IsTJoin ends univ (S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - c ≤ m

/-- Approximate packing in bipartite all-terminal graphs with the parity branch-set obstruction,
`6 ≤ |W|`, and odd odd-cut connectivity `5 ≤ k`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (color : W → Bool),
    let G := SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))
    6 ≤ Fintype.card W →
    (∀ e, ∃ a b, ends e = s(a, b) ∧ color a ≠ color b) →
    Even (Fintype.card W) →
    (∃ B : Fin 5 → Finset W,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (G.induce (B i : Set W)).Connected) ∧
      (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
      (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
        ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))) →
    ∀ k : ℕ, 5 ≤ k → Odd k →
      (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y).card) →
      ∃ (m : ℕ) (S : Fin m → Finset F), (∀ i, IsTJoin ends univ (S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - c ≤ m

theorem main : H1 → H2 → OMA.R_opg_packing_t_joins_R1.H2 := by
  rintro ⟨c₁, h1⟩ ⟨c₂, h2⟩
  let c : ℕ := max 2 (max c₁ c₂)
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by
    have : 2 ≤ c := le_max_left _ _
    exact_mod_cast this
  have hcc1 : (c₁ : ℝ) ≤ (c : ℝ) := by
    have : c₁ ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast this
  have hcc2 : (c₂ : ℝ) ≤ (c : ℝ) := by
    have : c₂ ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast this
  refine ⟨c, ?_⟩
  intro W F _ _ _ ends color G hcolor heven hobs k hcut
  by_cases hk3 : k ≤ 3
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    have hk3r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    simp only [Nat.cast_zero]
    linarith
  · have hW6 : 6 ≤ Fintype.card W := card_ge_six_of_obstruction ends hobs
    rcases Nat.even_or_odd k with hek | hok
    · obtain ⟨m, S, hjoin, hdisj, hbound⟩ :=
        h1 W F ends color hW6 hcolor heven hobs k (by omega) hek hcut
      exact ⟨m, S, hjoin, hdisj, by linarith⟩
    · have hk5 : 5 ≤ k := by rcases hok with ⟨t, ht⟩; omega
      obtain ⟨m, S, hjoin, hdisj, hbound⟩ :=
        h2 W F ends color hW6 hcolor heven hobs k hk5 hok hcut
      exact ⟨m, S, hjoin, hdisj, by linarith⟩

end OMA.R_opg_packing_t_joins_R1_H2_R2
