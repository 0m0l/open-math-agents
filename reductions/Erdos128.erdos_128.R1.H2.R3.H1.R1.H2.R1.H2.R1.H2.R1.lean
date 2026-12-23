import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H2.R1.H2` (Case A)

Proves:
- `deg_gt_n_div_23`: `n < 23 * deg u` and `n < 23 * deg w` from the cut lower bounds.
- `deg_sq_sum_lt_caseA`: `14050 * (∑ v, deg v ^ 2) < 2377 * n ^ 3` from `hmom` and `5 * e < n ^ 2`.
- `exists_c4_of_density`: `35 ≤ n → ∃ C_4` from `934 * n ^ 2 < 10000 * e` via Cauchy-Schwarz.

Splits Case A (`H2`) into:
- `H1`: `n / 3 ≤ δ(G) < 5n / 14` (with the strengthened bounds).
- `H2`: `δ(G) < n / 3` (with the strengthened bounds).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical BigOperators

def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    G.CliqueFree 3 → 12 ≤ n → 934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    14050 * (∑ v, deg v ^ 2) < 2377 * n ^ 3 →
    (35 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ v : V, n ≤ 3 * deg v) →
    (∃ v : V, 14 * deg v < 5 * n) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      n < 23 * deg u ∧ n < 23 * deg w ∧
      n ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard * (n / 2 - deg u) ∧
      n ^ 2 < 50 * (G.neighborSet w \ G.neighborSet u).ncard * (n / 2 - deg w) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n) →
    ∀ S : Finset V, S.card = n / 2 → n ^ 2 < 25 * E S →
    n * E S ≤ S.card * e →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card → 25 * (E A + 6 * p) ≤ n ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    let d := fun (A : Finset V) (x : V) => (A.filter (G.Adj x)).card
    let E := fun A : Finset V => ∑ x ∈ A, d A x
    G.CliqueFree 3 → 12 ≤ n → 934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    14050 * (∑ v, deg v ^ 2) < 2377 * n ^ 3 →
    (35 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * deg v < n) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      n < 23 * deg u ∧ n < 23 * deg w ∧
      n ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard * (n / 2 - deg u) ∧
      n ^ 2 < 50 * (G.neighborSet w \ G.neighborSet u).ncard * (n / 2 - deg w) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * n) →
    ∀ S : Finset V, S.card = n / 2 → n ^ 2 < 25 * E S →
    n * E S ≤ S.card * e →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card → 25 * (E A + 6 * p) ≤ n ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

section Helpers

private lemma deg_gt_n_div_23 {V : Type} [Fintype V] (G : SimpleGraph V) (u w : V)
    (hcut : Fintype.card V ^ 2 < 50 * (G.neighborSet u \ G.neighborSet w).ncard *
      (Fintype.card V / 2 - (G.neighborSet u).ncard)) :
    Fintype.card V < 23 * (G.neighborSet u).ncard := by
  classical
  set n := Fintype.card V
  set d := (G.neighborSet u).ncard
  have hsub : (G.neighborSet u \ G.neighborSet w).ncard ≤ d :=
    Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
  have h1 : n ^ 2 < 50 * d * (n / 2 - d) :=
    lt_of_lt_of_le hcut (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hsub))
  have h2 : 2 * n ^ 2 < 50 * d * (n - 2 * d) := by
    have hmul : 2 * (n / 2 - d) ≤ n - 2 * d := by omega
    nlinarith
  by_contra hle
  push Not at hle
  have h2z : 2 * (n : ℤ) ^ 2 < 50 * (d : ℤ) * ((n : ℤ) - 2 * (d : ℤ)) := by
    have hdn : 2 * d ≤ n := by omega
    have : ((n - 2 * d : ℕ) : ℤ) = (n : ℤ) - 2 * (d : ℤ) := by omega
    zify [hdn] at h2
    exact h2
  have hlez : 23 * (d : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
  have hdz : 0 ≤ (d : ℤ) := Nat.cast_nonneg d
  have ht : 0 ≤ (n : ℤ) - 23 * (d : ℤ) := by linarith
  have hmul_z : 2 * (23 : ℤ) ^ 2 * (n : ℤ) ^ 2 <
      50 * (23 * (d : ℤ)) * (23 * (n : ℤ) - 2 * (23 * (d : ℤ))) := by
    nlinarith [h2z]
  have hbound : 50 * (23 * (d : ℤ)) * (23 * (n : ℤ) - 2 * (23 * (d : ℤ))) ≤
      1050 * (n : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℤ) - 23 * (d : ℤ)), mul_nonneg hdz ht]
  nlinarith [sq_nonneg (n : ℤ)]

private lemma deg_sq_sum_lt_caseA {V : Type} [Fintype V] (G : SimpleGraph V)
    (hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard)
    (hhigh : 5 * G.edgeSet.ncard < Fintype.card V ^ 2) :
    14050 * (∑ v, (G.neighborSet v).ncard ^ 2) < 2377 * Fintype.card V ^ 3 := by
  have h1 : 56200 * (∑ v, (G.neighborSet v).ncard ^ 2) + 4655 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * (5 * G.edgeSet.ncard) := by nlinarith
  have h2 : 14163 * Fintype.card V * (5 * G.edgeSet.ncard) ≤
      14163 * Fintype.card V ^ 3 := by nlinarith
  omega

private lemma exists_c4_of_density {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn35 : 35 ≤ Fintype.card V)
    (h934 : 934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  by_contra hnoC4
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let N : V → Finset V := fun v => (univ : Finset V).filter (G.Adj v)
  have hd_eq : ∀ v : V, (G.neighborSet v).ncard = (N v).card := by
    intro v
    have hcoe : ((N v : Finset V) : Set V) = G.neighborSet v := by
      ext x; simp [N, SimpleGraph.mem_neighborSet]
    rw [← hcoe, Set.ncard_coe_finset]
  have hsum_d : ∑ v : V, (N v).card = 2 * e := by
    have h1 : e = #G.edgeFinset := by
      dsimp [e]; rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1; ext w; simp [N]
  have hinter_le : ∀ a c : V, a ≠ c → (N a ∩ N c).card ≤ 1 := by
    intro a c hac
    by_contra hgt
    push Not at hgt
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at hb hd
    exact hnoC4 ⟨a, b, c, d, hac, hbd,
      (Finset.mem_filter.mp hb.1).2,
      (Finset.mem_filter.mp hb.2).2.symm,
      (Finset.mem_filter.mp hd.2).2,
      (Finset.mem_filter.mp hd.1).2.symm⟩
  have hsum_inter_le : ∑ a : V, ∑ c : V, (N a ∩ N c).card ≤ n * (n - 1) + 2 * e := by
    have hsplit : ∀ a : V, ∑ c : V, (N a ∩ N c).card =
        (N a).card + ∑ c ∈ univ.erase a, (N a ∩ N c).card := by
      intro a
      rw [← Finset.add_sum_erase _ _ (mem_univ a), Finset.inter_self]
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_d]
    have hbound : ∑ a : V, ∑ c ∈ univ.erase a, (N a ∩ N c).card ≤ n * (n - 1) := by
      calc ∑ a : V, ∑ c ∈ univ.erase a, (N a ∩ N c).card
          ≤ ∑ a : V, ∑ _c ∈ univ.erase a, 1 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c hc => ?_
            exact hinter_le a c (Finset.ne_of_mem_erase hc).symm
        _ = ∑ _a : V, (n - 1) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, smul_eq_mul, mul_one]
        _ = n * (n - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hsum_inter_eq : ∑ a : V, ∑ c : V, (N a ∩ N c).card = ∑ v : V, (N v).card ^ 2 := by
    have hcard : ∀ a c : V, (N a ∩ N c).card =
        ∑ v : V, if G.Adj a v ∧ G.Adj c v then 1 else 0 := by
      intro a c
      have hset : N a ∩ N c = (univ : Finset V).filter (fun v => G.Adj a v ∧ G.Adj c v) := by
        ext v; simp [N]
      rw [hset, Finset.card_filter]
    simp_rw [hcard]
    calc ∑ a : V, ∑ c : V, ∑ v : V, (if G.Adj a v ∧ G.Adj c v then 1 else 0)
        = ∑ a : V, ∑ v : V, ∑ c : V, (if G.Adj a v ∧ G.Adj c v then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ v : V, ∑ a : V, ∑ c : V, (if G.Adj a v ∧ G.Adj c v then 1 else 0) := Finset.sum_comm
      _ = ∑ v : V, (N v).card ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hprod : (∑ a : V, ∑ c : V, if G.Adj a v ∧ G.Adj c v then 1 else 0) =
                (∑ a : V, if G.Adj v a then 1 else 0) * (∑ c : V, if G.Adj v c then 1 else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              have h1 : G.Adj a v ↔ G.Adj v a := G.adj_comm a v
              have h2 : G.Adj c v ↔ G.Adj v c := G.adj_comm c v
              simp only [h1, h2]
              by_cases ha : G.Adj v a <;> by_cases hc : G.Adj v c <;> simp [ha, hc]
            rw [hprod]
            have hNv : (∑ a : V, if G.Adj v a then 1 else 0) = (N v).card := by
              dsimp only [N]; rw [Finset.card_filter]
            rw [hNv, sq]
  have hcs : (2 * e) ^ 2 ≤ n * ∑ v : V, (N v).card ^ 2 := by
    have hcs_z : (∑ v : V, ((N v).card : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ v : V, ((N v).card : ℤ) ^ 2 := by
      have hnonneg : (0 : ℤ) ≤ ∑ u : V, ∑ v : V, (((N u).card : ℤ) - ((N v).card : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
      have hexp : ∑ u : V, ∑ v : V, (((N u).card : ℤ) - ((N v).card : ℤ)) ^ 2 =
          2 * (n : ℤ) * (∑ v : V, ((N v).card : ℤ) ^ 2) - 2 * (∑ v : V, ((N v).card : ℤ)) ^ 2 := by
        have h1 : ∀ u : V, ∑ v : V, (((N u).card : ℤ) - ((N v).card : ℤ)) ^ 2 =
            (n : ℤ) * ((N u).card : ℤ) ^ 2 - 2 * ((N u).card : ℤ) * (∑ v : V, ((N v).card : ℤ)) +
            (∑ v : V, ((N v).card : ℤ) ^ 2) := by
          intro u
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have h2 : ∑ x : V, 2 * ((N u).card : ℤ) * ((N x).card : ℤ) =
              2 * ((N u).card : ℤ) * ∑ x : V, ((N x).card : ℤ) := by
            rw [Finset.mul_sum]
          rw [h2]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        have h3 : ∑ u : V, 2 * ((N u).card : ℤ) * (∑ v : V, ((N v).card : ℤ)) =
            2 * (∑ u : V, ((N u).card : ℤ)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]
        rw [h3]
        dsimp [n]
        ring
      linarith
    have hsum_dz : (∑ v : V, ((N v).card : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
    rw [hsum_dz] at hcs_z
    exact_mod_cast hcs_z
  have hquad : 4 * e ^ 2 ≤ n * (n * (n - 1) + 2 * e) := by
    nlinarith [hcs, hsum_inter_eq, hsum_inter_le]
  have h934z : 934 * (n : ℤ) ^ 2 < 10000 * (e : ℤ) := by exact_mod_cast h934
  have hquadz : 4 * (e : ℤ) ^ 2 ≤ (n : ℤ) ^ 3 + 2 * (n : ℤ) * (e : ℤ) := by
    have hn1 : 1 ≤ n := by omega
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hqz : 4 * (e : ℤ) ^ 2 ≤ (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) + 2 * (e : ℤ)) := by
      exact_mod_cast hquad
    nlinarith
  have hn35z : (35 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn35
  nlinarith [sq_nonneg (10000 * (e : ℤ) - 934 * (n : ℤ) ^ 2)]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G n e deg d E hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 h14 hCaseA
    S hSk hES hES_bound hfew hstable htie
  obtain ⟨u, w, huw, hnuw, hcov, hcut1, hcut2, hinter⟩ := hCaseA
  have hdu23 : Fintype.card V < 23 * (G.neighborSet u).ncard := deg_gt_n_div_23 G u w hcut1
  have hdw23 : Fintype.card V < 23 * (G.neighborSet w).ncard := deg_gt_n_div_23 G w u hcut2
  have hsq : 14050 * (∑ v, (G.neighborSet v).ncard ^ 2) < 2377 * Fintype.card V ^ 3 :=
    deg_sq_sum_lt_caseA G hmom hhigh
  have hc4 : 35 ≤ Fintype.card V →
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
    fun hn35 => exists_c4_of_density G hn35 h934
  by_cases hthird : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard
  · exact h1 V G hcf hn12 h934 hhigh hmom hsq hc4 hbigI hC5 hAnd3 hthird h14
      ⟨u, w, huw, hnuw, hcov, hdu23, hdw23, hcut1, hcut2, hinter⟩
      S hSk hES hES_bound hfew hstable htie
  · push Not at hthird
    exact h2 V G hcf hn12 h934 hhigh hmom hsq hc4 hbigI hC5 hAnd3 hthird
      ⟨u, w, huw, hnuw, hcov, hdu23, hdw23, hcut1, hcut2, hinter⟩
      S hSk hES hES_bound hfew hstable htie

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
