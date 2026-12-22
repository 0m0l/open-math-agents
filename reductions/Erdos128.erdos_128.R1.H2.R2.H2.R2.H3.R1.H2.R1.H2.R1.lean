import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1

open Finset SimpleGraph

private def cyclePair : Fin 9 → Fin 6 × Fin 6 :=
  ![(0, 2), (1, 3), (2, 4), (3, 5), (4, 0), (5, 1), (0, 3), (1, 4), (2, 5)]

-- One marked vertex meets three pairs. Two marked vertices meet at least five pairs.
private lemma cyclePair_coverage :
    ∀ b : Fin 6 → Bool, #(univ.filter fun i => b i) ≤ 2 →
      5 * #(univ.filter fun i => b i) ≤
        2 * #(univ.filter fun j => b (cyclePair j).1 || b (cyclePair j).2) := by
  decide +kernel

private lemma cycle_degree_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : Fin 6 → V)
    (hcap : ∀ u, {i | G.Adj u (w i)}.ncard ≤ 2)
    (h2 : ∀ i, 2 * (G.neighborSet (w i) ∪ G.neighborSet (w (i + 2))).ncard <
      Fintype.card V)
    (h3 : ∀ i, 2 * (G.neighborSet (w i) ∪ G.neighborSet (w (i + 3))).ncard <
      Fintype.card V) :
    5 * (∑ i, (G.neighborSet (w i)).ncard) < 9 * Fintype.card V := by
  classical
  let N := G.neighborSet
  let U := fun j => N (w (cyclePair j).1) ∪ N (w (cyclePair j).2)
  have hsmall : ∀ j, 2 * (U j).ncard < Fintype.card V := by
    intro j
    fin_cases j
    · exact h2 0
    · exact h2 1
    · exact h2 2
    · exact h2 3
    · exact h2 4
    · exact h2 5
    · exact h3 0
    · exact h3 1
    · exact h3 2
  have hlocal (u : V) :
      5 * #(univ.filter fun i => u ∈ N (w i)) ≤ 2 * #(univ.filter fun j => u ∈ U j) := by
    let b : Fin 6 → Bool := fun i => decide (u ∈ N (w i))
    have hc : #(univ.filter fun i => b i) ≤ 2 := by
      have heq : (univ.filter fun i => b i) = {i | G.Adj u (w i)}.toFinset := by
        ext i
        simp [b, N, G.adj_comm]
      rw [heq, ← Set.ncard_eq_toFinset_card']
      exact hcap u
    simpa [U, b] using cyclePair_coverage b hc
  have hcount {ι : Type} [Fintype ι] (S : ι → Set V) :
      (∑ i, (S i).ncard) = ∑ u : V, #(univ.filter fun i => u ∈ S i) := by
    have hc (i : ι) : (S i).toFinset = univ.filter (· ∈ S i) := by
      ext u
      simp
    simp_rw [Set.ncard_eq_toFinset_card', hc, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : 5 * (∑ i, (N (w i)).ncard) ≤ 2 * (∑ j, (U j).ncard) := by
    rw [hcount (fun i => N (w i)), hcount U, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    convert hlocal u using 1 <;> congr 1 <;> congr 1
    ext j
    simp
  have hupper := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 9))) (by simp)
    (fun j _ => hsmall j)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hupper
  exact hsum.trans_lt hupper

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (w : Fin 6 → V),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | c v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ u v, c u ≠ c v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z) →
    12 ≤ n → 3*n^2 < 25*e → 5*e < n^2 →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ S, (G.induce S).Colorable 2 → 5*S.ncard < 4*n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5*p 2 →
    (∀ v, c v = 2 → (∃ u, c u = 0 ∧ G.Adj u v) ∧ (∃ u, c u = 1 ∧ G.Adj u v)) →
    (∀ i j, i ≠ j → p j*n^2 < 25*(n-2*p i)*E (P i ∪ P j)) →
    n*p 2 < 5*(n-2*p 0)*(n-2*p 1) →
    n^3*(n-p 0) < 50*p 0*(n-2*p 0)*e →
    (∀ i, (c (w i)).val = i.val % 3) →
    (∀ i, G.Adj (w i) (w (i+1))) →
    (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) →
    (∀ u, {i | G.Adj u (w i)}.ncard ≤ 2) →
    (∀ u v, c u = c v → 2*(N u ∪ N v).ncard < n) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → n ≤ 2*(N u ∪ N v).ncard →
      50*(N u ∩ N v).ncard < 11*n) →
    (∑ i, d (w i)) ≤ 2*n →
    (∃ i, let u := w i; let v := w (i+2)
      n ≤ 2*(N u ∪ N v).ncard ∧
      0 < (N u ∩ N v).ncard ∧
      let A := N u \ N v
      let B := N v \ N u
      B.ncard*n^2 < 25*(n-2*d u)*E (A ∪ B) ∧
      A.ncard*n^2 < 25*(n-2*d v)*E (A ∪ B)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (w : Fin 6 → V),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | c v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ u v, c u ≠ c v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z) →
    12 ≤ n → 3*n^2 < 25*e → 5*e < n^2 →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ S, (G.induce S).Colorable 2 → 5*S.ncard < 4*n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5*p 2 →
    (∀ v, c v = 2 → (∃ u, c u = 0 ∧ G.Adj u v) ∧ (∃ u, c u = 1 ∧ G.Adj u v)) →
    (∀ i j, i ≠ j → p j*n^2 < 25*(n-2*p i)*E (P i ∪ P j)) →
    n*p 2 < 5*(n-2*p 0)*(n-2*p 1) →
    n^3*(n-p 0) < 50*p 0*(n-2*p 0)*e →
    (∀ i, (c (w i)).val = i.val % 3) →
    (∀ i, G.Adj (w i) (w (i+1))) →
    (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) →
    (∀ u, {i | G.Adj u (w i)}.ncard ≤ 2) →
    (∀ u v, c u = c v → 2*(N u ∪ N v).ncard < n) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → n ≤ 2*(N u ∪ N v).ncard →
      50*(N u ∩ N v).ncard < 11*n) →
    5*(∑ i, d (w i)) < 9*n →
    (∃ i, 10*d (w i) < 3*n) →
    (∀ i, 2*(N (w i) ∪ N (w (i+2))).ncard < n) →
    (∃ u v, c u ≠ c v ∧ ¬ G.Adj u v ∧ n ≤ 2*(N u ∪ N v).ncard ∧
      0 < (N u ∩ N v).ncard ∧
      let A := N u \ N v
      let B := N v \ N u
      B.ncard*n^2 < 25*(n-2*d u)*E (A ∪ B) ∧
      A.ncard*n^2 < 25*(n-2*d v)*E (A ∪ B)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 V _ G c
  dsimp only
  intro hTF hcol hmax hn helo hehi hind hbip h21 h10 hp2 hnb
    hfloor hc5 hpet hC6 hmono hwitness hcap11
  classical
  by_contra hno
  push Not at hno
  let n := Fintype.card V
  let N := G.neighborSet
  have hdense : ∀ S : Set V, n ≤ 2 * S.ncard + 1 →
      n ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    exact hno S hS
  have hcuts (u v : V) (hc : c u ≠ c v) (hna : ¬ G.Adj u v)
      (huv : n ≤ 2 * (N u ∪ N v).ncard) :
      0 < (N u ∩ N v).ncard ∧
      let A := N u \ N v
      let B := N v \ N u
      B.ncard * n ^ 2 < 25 * (n - 2 * (N u).ncard) * (G.induce (A ∪ B)).edgeSet.ncard ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * (N v).ncard) * (G.induce (A ∪ B)).edgeSet.ncard := by
    obtain ⟨z, huz, hvz⟩ := hmax u v hc hna
    have hcpos : 0 < (N u ∩ N v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, huz, hvz⟩
    have hne : u ≠ v := fun h => hc (congrArg c h)
    have hD (S : Set V) (hS : 2 * S.ncard + 1 ≥ Fintype.card V) :
        50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
      exact hdense S hS
    obtain ⟨_, ha, hb, _⟩ := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.caseA_four_part_cuts
      G hTF hD hind u v hne hna huv
    exact ⟨hcpos, ha, hb⟩
  suffices h : ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2 by
    obtain ⟨S, hS, hE⟩ := h
    have := hdense S hS
    omega
  obtain ⟨w, hwcol, hcycle, hchord, hcap, hsum⟩ := hC6
  by_cases hlarge : ∃ i : Fin 6, n ≤ 2 * (N (w i) ∪ N (w (i + 2))).ncard
  · obtain ⟨i, hi⟩ := hlarge
    have hdiff : c (w i) ≠ c (w (i + 2)) := by
      intro heq
      have hh := congrArg Fin.val heq
      rw [hwcol, hwcol] at hh
      exact (show ∀ j : Fin 6, j.val % 3 ≠ (j + 2).val % 3 by decide) i hh
    have hna : ¬ G.Adj (w i) (w (i + 2)) := by
      intro hadj
      exact (show ∀ j : Fin 6, ¬ ((j + 2) = j + 1 ∨ j = (j + 2) + 1) by decide)
        i (hchord i (i + 2) hadj)
    exact h1 V G c w hTF hcol hmax hn helo hehi hind hbip h21 h10 hp2 hnb hfloor hc5 hpet
      hwcol hcycle hchord hcap hmono hcap11 hsum
      ⟨i, hi, hcuts (w i) (w (i + 2)) hdiff hna hi⟩
  · push Not at hlarge
    have hopp (i : Fin 6) : 2 * (N (w i) ∪ N (w (i + 3))).ncard < n := by
      apply hmono
      apply Fin.ext
      rw [hwcol, hwcol]
      exact (show ∀ j : Fin 6, j.val % 3 = (j + 3).val % 3 by decide) i
    have hbound := cycle_degree_bound G w hcap hlarge hopp
    have hmin : ∃ i, 10 * (N (w i)).ncard < 3 * n := by
      by_contra hh
      push Not at hh
      have hsum' := Finset.sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ => hh i)
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hsum'
      change 5 * (∑ i, (N (w i)).ncard) < 9 * n at hbound
      omega
    obtain ⟨u, v, hc, hna, huv⟩ := hwitness
    exact h2 V G c w hTF hcol hmax hn helo hehi hind hbip h21 h10 hp2 hnb hfloor hc5 hpet
      hwcol hcycle hchord hcap hmono hcap11 hbound hmin hlarge
      ⟨u, v, hc, hna, huv, hcuts u v hc hna huv⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1
