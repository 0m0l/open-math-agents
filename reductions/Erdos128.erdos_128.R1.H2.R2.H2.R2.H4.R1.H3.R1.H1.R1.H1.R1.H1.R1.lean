import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
Choose the smaller side of the bipartite remainder. Count each remainder
edge from that side and select a vertex of maximum remainder degree there.
Keep the fractional cuts on all four colors refined by a neighborhood,
including the neighborhood of the selected vertex.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1

private lemma bipartite_edge_count {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R P : Set V) (hsub : P ⊆ R)
    (hP : G.IsIndepSet P) (hQ : G.IsIndepSet (R \ P)) :
    (G.induce R).edgeSet.ncard =
      ∑ x ∈ P.toFinite.toFinset, (G.neighborSet x ∩ (R \ P)).ncard := by
  classical
  let Q := R \ P
  let A := P.toFinite.toFinset
  let B := Q.toFinite.toFinset
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact ((Set.Finite.mem_toFinset _).mp hy).2 ((Set.Finite.mem_toFinset _).mp hx)
  have hu : A ∪ B = R.toFinite.toFinset := by
    ext x
    simp only [A, B, Q, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_sdiff]
    exact ⟨fun h => h.elim (fun hx => hsub hx) And.left, fun h => or_iff_not_imp_left.mpr fun hp => ⟨h,hp⟩⟩
  let C := fun X Y : Finset V => ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1 : ℕ) else 0
  have hsym : C B A = C A B := by
    dsimp [C]
    rw [Finset.sum_comm]
    simp_rw [G.adj_comm]
  have hzero (X : Set V) (hX : G.IsIndepSet X) : C X.toFinite.toFinset X.toFinite.toFinset = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    exact if_neg (fun h => hX ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy) h.ne h)
  have h := two_mul_induce_edgeSet_ncard G R.toFinite.toFinset
  rw [Set.Finite.coe_toFinset, ← hu] at h
  simp only [Finset.card_filter, Finset.sum_union hd, Finset.sum_add_distrib] at h
  change 2 * (G.induce R).edgeSet.ncard = C A A + C A B + (C B A + C B B) at h
  have hBB : C B B = 0 := hzero Q hQ
  rw [hsym, hzero P hP, hBB] at h
  have hcard (x : V) :
      (G.neighborSet x ∩ Q).ncard = ∑ y ∈ B, if G.Adj x y then (1 : ℕ) else 0 := by
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext y
    simp [B, and_comm]
  change (G.induce R).edgeSet.ncard = ∑ x ∈ A, (G.neighborSet x ∩ Q).ncard
  simp_rw [hcard]
  change (G.induce R).edgeSet.ncard = C A B
  omega

private lemma remainder_degree {V : Type} (G : SimpleGraph V) {R P : Set V}
    (hP : G.IsIndepSet P) {x : V} (hx : x ∈ P) :
    G.neighborSet x ∩ R = G.neighborSet x ∩ (R \ P) := by
  ext y
  exact ⟨fun ⟨hadj, hy⟩ => ⟨hadj, hy, fun hp => hP hx hp hadj.ne hadj⟩,
    fun ⟨hadj, hy, _⟩ => ⟨hadj, hy⟩⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V) (P : Set V) [DecidablePred (· ∈ P)],
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let M := fun k : ℕ => ∑ x, d x^k
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let Q := R \ P
    let r := fun x => (N x ∩ R).ncard
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*M 2 → 11240*M 2+931*n^3 < 14163*n*e →
    10*n*e < 6*M 2+n^3 → 3*n*M 2+8*e^2 < 2*n^2*e+6*M 3 →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n → 40*S.ncard ≤ 21*n →
    249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
    (∀ x ∈ R, d x+r x < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n+2*(r x+r y) < 4*R.ncard) →
    P ⊆ R → G.IsIndepSet P → G.IsIndepSet Q → P.ncard ≤ Q.ncard →
    E S = ∑ x ∈ (N u).toFinite.toFinset, (N x ∩ N v).ncard →
    E R = ∑ x ∈ P.toFinite.toFinset, (N x ∩ Q).ncard →
    (∑ x ∈ R.toFinite.toFinset, d x)+2*E R < R.ncard^2 →
    z ∈ P → (∀ x ∈ P, r x ≤ r z) → E R ≤ P.ncard*r z →
    (∀ t : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
          decide (x ∈ P), decide (G.Adj t x))
        ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
        ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
        (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V) (P : Set V) [DecidablePred (· ∈ P)],
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let M := fun k : ℕ => ∑ x, d x^k
    let E := fun X : Set V => (G.induce X).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let Q := R \ P
    let r := fun x => (N x ∩ R).ncard
    G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    n*e ≤ 2*M 2 → 11240*M 2+931*n^3 < 14163*n*e →
    10*n*e < 6*M 2+n^3 → 3*n*M 2+8*e^2 < 2*n^2*e+6*M 3 →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n → 21*n < 40*S.ncard →
    249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
    (∀ x ∈ R, d x+r x < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n+2*(r x+r y) < 4*R.ncard) →
    P ⊆ R → G.IsIndepSet P → G.IsIndepSet Q → P.ncard ≤ Q.ncard →
    E S = ∑ x ∈ (N u).toFinite.toFinset, (N x ∩ N v).ncard →
    E R = ∑ x ∈ P.toFinite.toFinset, (N x ∩ Q).ncard →
    (∑ x ∈ R.toFinite.toFinset, d x)+2*E R < R.ncard^2 →
    z ∈ P → (∀ x ∈ P, r x ≤ r z) → E R ≤ P.ncard*r z →
    (∀ t : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
          decide (x ∈ P), decide (G.Adj t x))
        ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
        ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
        (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    False

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ V _ G _ u v a b c P _
  dsimp only
  intro htf hn heLo heHi hmom hmom' hind _ hpair hquad hcub hcompl hdeg hmin
    huv hsum hS hsmall hRlo hRhi hES _ _ _ _ _ _ hlocal hinside hsub hP hQ hcut
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let S := N u ∪ N v
  let R := Set.univ \ S
  let r := fun x => (N x ∩ R).ncard
  have hnInd (w : V) : G.IsIndepSet (N w) := by
    intro x hx y hy _ hxy
    exact htf {w, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
  have hSdiff : S \ N u = N v := by
    ext x
    constructor
    · rintro ⟨hx | hx, hnux⟩
      · exact (hnux hx).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun hux => htf {u, v, x}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hux, hx⟩)⟩
  have hEScount : (G.induce S).edgeSet.ncard =
      ∑ x ∈ (N u).toFinite.toFinset, (N x ∩ N v).ncard := by
    have h := bipartite_edge_count G S (N u) Set.subset_union_left (hnInd u)
      (hSdiff.symm ▸ hnInd v)
    rwa [hSdiff] at h
  have hRlo' : 249*n^2 < 22000*(G.induce R).edgeSet.ncard := hRlo
  have hRpos : 0 < (G.induce R).edgeSet.ncard := by omega
  have hRne : R.toFinite.toFinset.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    have hcount := two_mul_induce_edgeSet_ncard G R.toFinite.toFinset
    rw [Set.Finite.coe_toFinset, hz, Finset.sum_empty] at hcount
    omega
  have hlocalSum : (∑ x ∈ R.toFinite.toFinset, (N x).ncard) + 2*(G.induce R).edgeSet.ncard <
      R.ncard^2 := by
    have hcount := two_mul_induce_edgeSet_ncard G R.toFinite.toFinset
    have hcard (x : V) : #(R.toFinite.toFinset.filter (G.Adj x)) = r x := by
      change #((R.toFinite.toFinset).filter (G.Adj x)) = (N x ∩ R).ncard
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext y
      simp [N, and_comm]
    rw [Set.Finite.coe_toFinset] at hcount
    simp_rw [hcard] at hcount
    rw [hcount, ← Finset.sum_add_distrib]
    calc
      _ < ∑ _x ∈ R.toFinite.toFinset, R.ncard :=
        Finset.sum_lt_sum_of_nonempty hRne fun x hx => hlocal x ((Set.Finite.mem_toFinset _).mp hx)
      _ = R.ncard^2 := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card R R.toFinite, pow_two]
  have core (A : Set V) [DecidablePred (· ∈ A)] (hAR : A ⊆ R)
      (hA : G.IsIndepSet A) (hB : G.IsIndepSet (R \ A))
      (hab : A.ncard ≤ (R \ A).ncard)
      (cut : ∀ t : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
            decide (x ∈ A), decide (G.Adj t x))
          ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
          ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
          (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) : False := by
    have he := bipartite_edge_count G R A hAR hA hB
    have hne : A.toFinite.toFinset.Nonempty := by
      by_contra hz
      rw [Finset.not_nonempty_iff_eq_empty.mp hz, Finset.sum_empty] at he
      omega
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image A.toFinite.toFinset r hne
    have hzA : z ∈ A := (Set.Finite.mem_toFinset _).mp hz
    have hmax' : ∀ x ∈ A, r x ≤ r z := fun x hx => hmax x ((Set.Finite.mem_toFinset _).mpr hx)
    have havg : (G.induce R).edgeSet.ncard ≤ A.ncard * r z := by
      rw [he]
      calc
        (∑ x ∈ A.toFinite.toFinset, (N x ∩ (R \ A)).ncard) ≤
            ∑ _x ∈ A.toFinite.toFinset, r z := by
          refine Finset.sum_le_sum fun x hx => ?_
          change (G.neighborSet x ∩ (R \ A)).ncard ≤ r z
          rw [← remainder_degree G hA ((Set.Finite.mem_toFinset _).mp hx)]
          exact hmax x hx
        _ = A.ncard * r z := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A A.toFinite]
    by_cases hsplit : 40*S.ncard ≤ 21*n
    · exact h₁ V G u v z A htf hn heLo heHi hmom hmom' hquad hcub hind hpair hcompl
        hdeg hmin huv hsum hS hsmall hsplit hRlo hRhi hES hlocal hinside hAR hA hB
        hab hEScount he hlocalSum hzA hmax' havg cut
    · exact h₂ V G u v z A htf hn heLo heHi hmom hmom' hquad hcub hind hpair hcompl
        hdeg hmin huv hsum hS hsmall (lt_of_not_ge hsplit) hRlo hRhi hES hlocal hinside
        hAR hA hB hab hEScount he hlocalSum hzA hmax' havg cut
  by_cases hsmallP : P.ncard ≤ (R \ P).ncard
  · exact core P hsub hP hQ hsmallP hcut
  let Q := R \ P
  have hQP : R \ Q = P := by
    ext x
    simp only [Q, Set.mem_sdiff, not_and_or, not_not]
    exact ⟨fun ⟨hx, h⟩ => h.resolve_left (not_not_intro hx), fun hx => ⟨hsub hx, Or.inr hx⟩⟩
  refine core Q Set.sdiff_subset hQ (hQP.symm ▸ hP) (by rw [hQP]; exact Nat.le_of_lt (Nat.lt_of_not_ge hsmallP)) ?_
  intro t
  dsimp only
  intro w hw hm
  let W : Bool × Bool × Bool × Bool → ℚ :=
    fun (i,j,k,l) => w (i,j,!i && !j && !k,l)
  have hweight (x : V) :
      W (decide (G.Adj u x), decide (G.Adj v x), decide (x ∈ P), decide (G.Adj t x)) =
      w (decide (G.Adj u x), decide (G.Adj v x), decide (x ∈ Q), decide (G.Adj t x)) := by
    have hq : x ∈ Q ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x ∧ x ∉ P := by
      simp [Q, R, S, N, not_or, and_assoc]
    simp [W, hq, Bool.and_assoc]
  have h := hcut t W (fun _ => hw _)
  simp only [hweight] at h
  exact h hm

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
