import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1
import Mathlib

/-!
Reduction of `opg-caccetta-haggkvist-conjecture.R2.H2.R1.H2` (strongly connected, oriented,
`r`-out-regular digraphs with `3 ≤ r` and `2r < |V|`) by proving unconditionally that
`3 ≤ ⌈|V| / r⌉₊`, every vertex has positive in-degree, and `∑ v, indegree v = r * |V|`,
then splitting the smallest open out-degree `r = 3` (`H1`) from `4 ≤ r` (`H2`).
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1

open OMA.S_opg_caccetta_haggkvist_conjecture

private lemma three_le_ceil_div {n r : ℕ} (hr : 1 ≤ r) (hsize : 2 * r < n) :
    3 ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ := by
  have hlt : (2 : ℚ) < (n : ℚ) / (r : ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < r) : (0 : ℚ) < r)]
    exact_mod_cast hsize
  have hceil : 2 < ⌈(n : ℚ) / (r : ℚ)⌉₊ := by
    exact Nat.lt_ceil.mpr (by simpa using hlt)
  omega

private lemma pos_indegree_of_strong {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hstrong : ∀ u v : V, Relation.ReflTransGen G.Adj u v)
    (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ (Finset.univ.filter (fun w => G.Adj w v)).card := by
  have hex : ∃ u : V, u ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => Finset.mem_singleton.mpr (hall x)
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨u, huv⟩ := hex
  have hpath := hstrong u v
  rcases Relation.ReflTransGen.cases_tail hpath with hEq | ⟨w, _, hwv⟩
  · exact absurd hEq.symm huv
  · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩⟩

private lemma sum_indegree_eq_mul {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hdeg : ∀ v : V, outdegree G v = r) :
    (∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card) = r * Fintype.card V := by
  calc
    ∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card
        = ∑ v : V, ∑ w : V, if G.Adj w v then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ w : V, ∑ v : V, if G.Adj w v then 1 else 0 := Finset.sum_comm
    _ = ∑ w : V, outdegree G w := by
          apply Finset.sum_congr rfl
          intro w _
          rw [outdegree, Finset.sum_boole, Nat.cast_id]
    _ = ∑ _w : V, r := Finset.sum_congr rfl (fun w _ => hdeg w)
    _ = r * Fintype.card V := by simp [mul_comm]

/-- Smallest open out-degree `r = 3` for strongly connected, oriented, `3`-out-regular digraphs
with `7 ≤ |V|`, positive in-degree at every vertex, and `3 ≤ ⌈|V| / 3⌉₊`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = 3) → 7 ≤ Fintype.card V →
    (∀ v, 1 ≤ (Finset.univ.filter (fun w => G.Adj w v)).card) →
    (∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card) = 3 * Fintype.card V →
    3 ≤ ⌈(Fintype.card V : ℚ) / 3⌉₊ →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / 3⌉₊ ∧ HasDirectedCycleOfLength G k

/-- Higher out-degree `4 ≤ r` for strongly connected, oriented, `r`-out-regular digraphs with
`2 * r < |V|`, positive in-degree at every vertex, and `3 ≤ ⌈|V| / r⌉₊`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    4 ≤ r →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) → 2 * r < Fintype.card V →
    (∀ v, 1 ≤ (Finset.univ.filter (fun w => G.Adj w v)).card) →
    (∑ v : V, (Finset.univ.filter (fun w => G.Adj w v)).card) = r * Fintype.card V →
    3 ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ r hr ho hstrong hdeg hsize
  have hceil := three_le_ceil_div (by omega : 1 ≤ r) hsize
  have hind := pos_indegree_of_strong G hstrong (by omega)
  have hsum := sum_indegree_eq_mul G r hdeg
  rcases eq_or_lt_of_le hr with rfl | hr4
  · exact h1 V G ho hstrong hdeg (by omega) hind hsum (by simpa using hceil)
  · exact h2 V G r hr4 ho hstrong hdeg hsize hind hsum hceil

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1
