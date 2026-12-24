import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1

/-!
For a shortest odd cycle in the remainder, two neighbors of any remainder vertex
have cyclic distance two. The length-seven case has a fixed adjacency pattern.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d x := (N x).ncard
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let A := G.Adj
    let D := ∑ x, d x^2
    G.CliqueFree 3 → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 4 →
    11240*D + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*D + n^3 →
    3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, A x y → 125*(d x+d y) < 89*n) →
    A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, A x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 →
    (∀ x y, ¬ (G.induce (Set.univ \ (N x ∪ N y))).Colorable 2) →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    (∃ x y, A x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
    let k := 7
    2*k < n → k + d u + d v ≤ n → R.ncard + d u + d v = n →
    ∀ f : ℕ → R, f k = f 0 → (∀ i < k, A (f i).1 (f (i+1)).1) →
    (∀ i j, i < j → j < k → f i ≠ f j) →
    (∀ i j, i+2 ≤ j → j < k → j-i ≤ k-2 → ¬ A (f i).1 (f j).1) →
    (∀ x : R, ((range k).filter fun i => A x.1 (f i).1).card ≤ 2) →
    (∀ (x : R) i j, i < j → j < k → A x.1 (f i).1 → A x.1 (f j).1 →
      j-i = 2 ∨ j-i = k-2) →
    (∑ i ∈ range k, (N (f i).1 ∩ R).ncard) ≤ 2*R.ncard →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d x := (N x).ncard
    let E (S : Set V) := (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let A := G.Adj
    let D := ∑ x, d x^2
    G.CliqueFree 3 → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 4 →
    11240*D + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*D + n^3 →
    3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, A x y → 125*(d x+d y) < 89*n) →
    A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, A x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 →
    (∀ x y, ¬ (G.induce (Set.univ \ (N x ∪ N y))).Colorable 2) →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    (∃ x y, A x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
    ∀ k : ℕ, 9 ≤ k → Odd k →
    2*k < n → k + d u + d v ≤ n → R.ncard + d u + d v = n →
    ∀ f : ℕ → R, f k = f 0 → (∀ i < k, A (f i).1 (f (i+1)).1) →
    (∀ i j, i < j → j < k → f i ≠ f j) →
    (∀ i j, i+2 ≤ j → j < k → j-i ≤ k-2 → ¬ A (f i).1 (f j).1) →
    (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, g l = g 0 ∧ ∀ i < l, A (g i).1 (g (i+1)).1) →
    (∀ x : R, ((range k).filter fun i => A x.1 (f i).1).card ≤ 2) →
    (∀ (x : R) i j, i < j → j < k → A x.1 (f i).1 → A x.1 (f j).1 →
      j-i = 2 ∨ j-i = k-2) →
    (∑ i ∈ range k, (N (f i).1 ∩ R).ncard) ≤ 2*R.ncard →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
    False


section Helpers

private lemma cycle_neighbor_distance {V : Type} (G : SimpleGraph V) {L : ℕ}
    (hL_odd : Odd L)
    (hL_min : ∀ l < L, Odd l →
      ¬ ∃ g : ℕ → V, g l = g 0 ∧ ∀ i < l, G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0)
    (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1))) (w : V) (i j : ℕ)
    (hij : i < j) (hjL : j < L) (hwi : G.Adj w (f i)) (hwj : G.Adj w (f j)) :
    j-i = 2 ∨ j-i = L-2 := by
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  by_cases ho : Odd (j-i)
  · right
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hL_odd
    by_contra h
    exact harc_short i j hij hjL ⟨a, ha⟩ (by omega) hwi hwj
  · left
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp ho
    have ho' : Odd (L - (j-i) + 2) := by
      obtain ⟨b, hb⟩ := hL_odd
      exact ⟨b-a+1, by omega⟩
    by_contra h
    apply hL_min (L - (j-i) + 2) (by omega) ho'
    refine ⟨fun t =>
      if t = 0 then w
      else if t ≤ L - j + 1 then f (j + (t - 1))
      else if t ≤ L - (j - i) + 1 then f (t - (L - j + 1))
      else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwj
      · by_cases ht1 : t + 1 ≤ L - j + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show j + (t + 1 - 1) = (j + (t - 1)) + 1 by omega]
          exact hf_adj (j + (t - 1)) (by omega)
        · by_cases ht2 : t ≤ L - j + 1
          · have hteq : t = L - j + 1 := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), show j + (L - j + 1 - 1) = L by omega, hf_loop]
              exact hwi.symm
            · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                if_pos (by omega), show j + (L - j + 1 - 1) = L by omega, hf_loop,
                show L - j + 1 + 1 - (L - j + 1) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht3 : t + 1 ≤ L - (j - i) + 1
            · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                show t + 1 - (L - j + 1) = (t - (L - j + 1)) + 1 by omega]
              exact hf_adj (t - (L - j + 1)) (by omega)
            · have hteq : t = L - (j - i) + 1 := by omega
              subst hteq
              rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                show L - (j - i) + 1 - (L - j + 1) = i by omega]
              exact hwi.symm

private lemma cycle_degree_sum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Set V) (k : ℕ) (f : ℕ → R)
    (hdeg : ∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) :
    (∑ i ∈ range k, (G.neighborSet (f i).1 ∩ R).ncard) ≤ 2*R.ncard := by
  classical
  have count (i : ℕ) : (G.neighborSet (f i).1 ∩ R).ncard =
      ∑ x ∈ R.toFinset, if G.Adj x (f i).1 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [SimpleGraph.adj_comm, and_comm]
  simp_rw [count]
  rw [Finset.sum_comm]
  calc
    (∑ x ∈ R.toFinset, ∑ i ∈ range k, if G.Adj x (f i).1 then 1 else 0) ≤
        ∑ _x ∈ R.toFinset, 2 := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [← Finset.sum_filter] using hdeg ⟨x, Set.mem_toFinset.mp hx⟩
    _ = 2*R.ncard := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Set.ncard_eq_toFinset_card', Nat.mul_comm]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 V _ G _ u v n e N d E R hTF _ hlo hhi h4 hmom hα hC5 hpair
    hquad hcub hcompl hδ hdsum huv huvdeg hsum hdu hmax hRhi hnb hcuts hlight htriple hC4
    k h7 hk hfit f hloop hf hinj hchord hmin hdeg hw
  have hdist (x : R) (i j : ℕ) (hij : i < j) (hj : j < k)
      (hi : G.Adj x.1 (f i).1) (hj' : G.Adj x.1 (f j).1) :
      j-i = 2 ∨ j-i = k-2 :=
    cycle_neighbor_distance (G.induce R) hk hmin hloop hf x i j hij hj hi hj'
  have hsize : 2*k < n := by omega
  have hcard : R.ncard + d u + d v = n := by
    have hdisj : Disjoint (N u) (N v) := by
      rw [Set.disjoint_left]
      intro z huz hvz
      exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
        hTF huv hvz huz
    have h := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card] at h
    have htotal : d u + d v + R.ncard = n := by
      simpa only [Set.compl_eq_univ_sdiff] using h
    omega
  have htot := cycle_degree_sum G R k f hdeg
  by_cases h : k = 7
  · subst k
    exact (h1 V G u v hTF hlo hhi h4 hmom hα hC5 hpair hquad hcub hcompl
      hδ hdsum huv huvdeg hsum hdu hmax hRhi hnb hcuts hlight htriple hC4
      hsize hfit hcard f hloop hf hinj hchord hdeg hdist htot hw).elim
  · have h9 : 9 ≤ k := by obtain ⟨t, ht⟩ := hk; omega
    exact (h2 V G u v hTF hlo hhi h4 hmom hα hC5 hpair hquad hcub hcompl
      hδ hdsum huv huvdeg hsum hdu hmax hRhi hnb hcuts hlight htriple hC4
      k h9 hk hsize hfit hcard f hloop hf hinj hchord hmin hdeg hdist htot hw).elim

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
