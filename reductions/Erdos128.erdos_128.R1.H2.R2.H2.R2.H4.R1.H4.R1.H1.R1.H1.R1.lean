import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1

/-!
Separate orders below 26 from orders with a certified four-cycle.
Both cases use arbitrary vertex weights and the asymmetric cut bounds at the
maximal edge. The five-cycle has at most two incidences at each vertex and
none at the two endpoints of that edge.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1 (heavy_edge_bipartite_cut)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1

private lemma cycle_degree_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (f : ℕ → ↥(Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
    (hcap : ∀ x : V, #((range 5).filter fun i => G.Adj x (f i).1) ≤ 2) :
    (∑ i ∈ range 5, (G.neighborSet (f i).1).ncard) + 4 ≤ 2 * Fintype.card V := by
  let b (x : V) := #((range 5).filter fun i => G.Adj x (f i).1)
  have hcard (z : V) : (G.neighborSet z).ncard = #(univ.filter (G.Adj z)) := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp
  have hsum : (∑ i ∈ range 5, (G.neighborSet (f i).1).ncard) = ∑ x, b x := by
    simp only [hcard, b, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have hu : b u = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact (f i).property.2 (Or.inl hi)
  have hv : b v = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact (f i).property.2 (Or.inr hi)
  have huv' : v ∈ (univ : Finset V).erase u := by simp [huv.ne.symm]
  have hu' : u ∈ (univ : Finset V) := mem_univ u
  have hsplit := sum_erase_add (f := b) univ hu'
  have hsplit' := sum_erase_add (f := b) ((univ : Finset V).erase u) huv'
  have hrest : (∑ x ∈ (univ.erase u).erase v, b x) ≤ 2 * (#((univ.erase u).erase v)) := by
    simpa [mul_comm] using
      (sum_le_sum (s := (univ.erase u).erase v) fun x _ => hcap x)
  rw [card_erase_of_mem huv', card_erase_of_mem hu', card_univ] at hrest
  have hsize : 2 ≤ Fintype.card V := by
    have hc : #((univ : Finset V).erase u) + 1 = Fintype.card V := by
      simpa using card_erase_add_one hu'
    have hp := card_pos.mpr ⟨v, huv'⟩
    omega
  omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n ≤ 25 → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    ∀ f : ℕ → R, f 5 = f 0 → (∀ i < 5, G.Adj (f i).1 (f (i+1)).1) →
    (∀ i j, i < j → j < 5 → f i ≠ f j) →
    (∀ i j, i+2 ≤ j → j < 5 → j-i ≤ 3 → ¬ G.Adj (f i).1 (f j).1) →
    (∀ x : V, #((range 5).filter fun i => G.Adj x (f i).1) ≤ 2) →
    (∑ i ∈ range 5, d (f i).1) + 4 ≤ 2*n →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 26 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (∃ a b c t, a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    ∀ f : ℕ → R, f 5 = f 0 → (∀ i < 5, G.Adj (f i).1 (f (i+1)).1) →
    (∀ i j, i < j → j < 5 → f i ≠ f j) →
    (∀ i j, i+2 ≤ j → j < 5 → j-i ≤ 3 → ¬ G.Adj (f i).1 (f j).1) →
    (∀ x : V, #((range 5).filter fun i => G.Adj x (f i).1) ≤ 2) →
    (∑ i ∈ range 5, d (f i).1) + 4 ≤ 2*n →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1.H1 := by
  intro hSmall hLarge V _ G _ u v n e N d E R hTF hn hlo hhi hnot4 hmom hα hC5 hpair
    hquad hcub hcompl hΔ hδ hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hRnb hlight htriple hC4
    k f hloop hf hinj hchord hcap p _
  classical
  by_contra hno
  have hCut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0 :=
    lt_of_not_ge fun h => hno (fractional_sparse_half G w hw hm h)
  have hDense (S : Set V) (hS : n ≤ 2*S.ncard+1) : n^2 < 50*E S :=
    Nat.lt_of_not_ge fun hE => hno ⟨S, hS, hE⟩
  have hInt (S : Set V) (hS : n ≤ 2*S.ncard+1) : n^2/50 < E S := by
    have := hDense S hS
    omega
  have hα' (I : Set V) (hi : G.IsIndepSet I) : 5*I.ncard < 2*n := by
    have := hα I hi
    omega
  have hHeavy₁ := heavy_edge_bipartite_cut G hTF hDense hα' u v huv hheavy
  have hHeavy₂ := heavy_edge_bipartite_cut G hTF hDense hα' v u huv.symm (by
    simpa [add_comm] using hheavy)
  rw [Set.union_comm (G.neighborSet v) (G.neighborSet u)] at hHeavy₂
  have hCycle := cycle_degree_bound G huv f hcap
  by_cases h : n ≤ 25
  · exact hSmall V G u v hTF hn h hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hRnb hlight htriple ⟨hHeavy₁, hHeavy₂⟩ f hloop hf hinj
      hchord hcap hCycle hInt hCut
  · have hn26 : 26 ≤ n := by omega
    exact hLarge V G u v hTF hn26 hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hRnb hlight htriple (hC4 hn26) ⟨hHeavy₁, hHeavy₂⟩
      f hloop hf hinj hchord hcap hCycle hInt hCut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1
