import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H2.R1.H3` (Case B)

Proves:
- `deg_sq_sum_lt_caseB`: `27422 * (∑ v, deg v ^ 2) < 4853 * n ^ 3` by eliminating `n * e` between
  `hmom` (`11240 * ∑ d^2 + 931 * n^3 < 14163 * n * e`) and `hmomB` (`0 < ∑ (3d - n)(2d - n)`).
- `exists_c4_of_density`: `35 ≤ n → ∃ C_4` from `934 * n ^ 2 < 10000 * e` via Cauchy-Schwarz.

Splits Case B (`H3`) into:
- `H1`: `10 * e ≤ n ^ 2` (ultra-sparse sliver `0.0934 n^2 < e ≤ 0.1 n^2`, where `2 * E S ≤ e`).
- `H2`: `n ^ 2 < 10 * e` (denser range `0.1 n^2 < e < 0.2 n^2`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1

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
    G.CliqueFree 3 → 12 ≤ n → 934 * n ^ 2 < 10000 * e → 10 * e ≤ n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    27422 * (∑ v, deg v ^ 2) < 4853 * n ^ 3 →
    (35 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (0 < ∑ v : V, ((3 * deg v : ℤ) - n) * ((2 * deg v : ℤ) - n)) →
    (∃ v : V, 3 * deg v < n) →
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
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 10 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    27422 * (∑ v, deg v ^ 2) < 4853 * n ^ 3 →
    (35 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (0 < ∑ v : V, ((3 * deg v : ℤ) - n) * ((2 * deg v : ℤ) - n)) →
    (∃ v : V, 3 * deg v < n) →
    ∀ S : Finset V, S.card = n / 2 → n ^ 2 < 25 * E S →
    n * E S ≤ S.card * e →
    (∀ (A : Finset V) (p : ℕ), A.card + 3 = S.card → 25 * (E A + 6 * p) ≤ n ^ 2 →
      ((univ \ A).filter (fun x => d A x ≤ p)).card ≤ 5) →
    (∀ x ∈ S, ∀ y ∉ S, d S x ≤ d (S.erase x) y ∧
      (d S x = d (S.erase x) y → G.degree y ≤ G.degree x)) →
    (∃ x ∈ S, ∃ y ∉ S, d S x = d (S.erase x) y) →
    ∃ U : Finset V, U.card = S.card ∧ E U < E S

section Helpers

private lemma deg_sq_sum_lt_caseB {V : Type} [Fintype V] (G : SimpleGraph V)
    (hmom : 11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard)
    (hmomB : 0 < ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - Fintype.card V) *
      ((2 * (G.neighborSet v).ncard : ℤ) - Fintype.card V)) :
    27422 * (∑ v, (G.neighborSet v).ncard ^ 2) < 4853 * Fintype.card V ^ 3 := by
  classical
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hsum_d : ∑ v : V, (G.neighborSet v).ncard = 2 * e := by
    have h1 : e = #G.edgeFinset := by
      dsimp [e]; rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  have hexpand : ∑ v : V, ((3 * (G.neighborSet v).ncard : ℤ) - n) *
        ((2 * (G.neighborSet v).ncard : ℤ) - n) =
      6 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) - 10 * (n : ℤ) * (e : ℤ) + (n : ℤ) ^ 3 := by
    have hterm : ∀ v : V,
        ((3 * (G.neighborSet v).ncard : ℤ) - n) * ((2 * (G.neighborSet v).ncard : ℤ) - n) =
        6 * ((G.neighborSet v).ncard : ℤ) ^ 2 - 5 * (n : ℤ) * ((G.neighborSet v).ncard : ℤ) + (n : ℤ) ^ 2 := by
      intro v; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_dz : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum_d
    rw [hsum_dz]
    dsimp [n]
    ring
  have hmomBz : 10 * (n : ℤ) * (e : ℤ) <
      6 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) + (n : ℤ) ^ 3 := by
    linarith [hmomB, hexpand]
  have hmomz : 11240 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) + 931 * (n : ℤ) ^ 3 <
      14163 * (n : ℤ) * (e : ℤ) := by
    exact_mod_cast hmom
  have hres : 27422 * (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) < 4853 * (n : ℤ) ^ 3 := by
    linarith
  exact_mod_cast hres

private lemma exists_c4_of_density {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn35 : 35 ≤ Fintype.card V)
    (h934 : 934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  by_contra hnoC4
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let N : V → Finset V := fun v => (univ : Finset V).filter (G.Adj v)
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

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 V _ G n e deg d E hcf hn12 h934 hhigh hmom hbigI hC5 hAnd3 hCaseB hmomB hdeg3
    S hSk hES hES_bound hfew hstable htie
  have hsq : 27422 * (∑ v, (G.neighborSet v).ncard ^ 2) < 4853 * Fintype.card V ^ 3 :=
    deg_sq_sum_lt_caseB G hmom hmomB
  have hc4 : 35 ≤ Fintype.card V →
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
    fun hn35 => exists_c4_of_density G hn35 h934
  by_cases h10 : 10 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · exact h1 V G hcf hn12 h934 h10 hmom hsq hc4 hbigI hC5 hAnd3 hCaseB hmomB hdeg3
      S hSk hES hES_bound hfew hstable htie
  · push Not at h10
    exact h2 V G hcf hn12 h10 hhigh hmom hsq hc4 hbigI hC5 hAnd3 hCaseB hmomB hdeg3
      S hSk hES hES_bound hfew hstable htie

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1
