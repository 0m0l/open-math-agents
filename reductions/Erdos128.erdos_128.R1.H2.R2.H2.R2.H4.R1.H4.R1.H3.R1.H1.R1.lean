import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1

/-!
Split by the endpoint in the smallest color class. For a vertex outside
both root neighborhoods, the two nonedge union bounds give a bound on
its degree plus its degree inside the common residual set.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let R := Set.univ \ (N u ∪ N v)
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let a i := ({x | c x = i} : Set V).ncard
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    c u = 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E R < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard + d u + d v ≤ 2 * ((n - 1) / 2)) →
    (∀ w : V → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (↑(n / 2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let R := Set.univ \ (N u ∪ N v)
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let a i := ({x | c x = i} : Set V).ncard
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    c v = 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E R < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard + d u + d v ≤ 2 * ((n - 1) / 2)) →
    (∀ w : V → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (↑(n / 2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v n e N d E a p hTF hn hlo hhi hm hind hc h21 h10
    h0 h2s hEnd hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hR hlight htriple hC4 _
  have hdis : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro x hux hvx
    have hu : G.Adj u x := hux
    have hv : G.Adj v x := hvx
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF x) hu.symm hv.symm huv.ne huv
  have hres (x : V) (hx : x ∈ Set.univ \ (N u ∪ N v)) :
      d x + (N x ∩ (Set.univ \ (N u ∪ N v))).ncard + d u + d v ≤
        2 * ((n - 1) / 2) := by
    have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
    have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
    have hU := hpair x u hxu
    have hV := hpair x v hxv
    have hcountU := Set.ncard_union_add_ncard_inter (N x) (N u)
    have hcountV := Set.ncard_union_add_ncard_inter (N x) (N v)
    have hsplit : (N x ∩ N u).ncard + (N x ∩ N v).ncard +
        (N x ∩ (Set.univ \ (N u ∪ N v))).ncard = (N x).ncard := by
      have hsplit' := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x) (N u ∪ N v)
      rw [Set.inter_union_distrib_left, Set.ncard_union_eq
          (hdis.mono Set.inter_subset_right Set.inter_subset_right)] at hsplit'
      have hset : N x ∩ (Set.univ \ (N u ∪ N v)) = N x \ (N u ∪ N v) := by
        ext y
        simp
      rwa [hset]
    change 2 * (N x ∪ N u).ncard < n at hU
    change 2 * (N x ∪ N v).ncard < n at hV
    change (N x).ncard + _ + (N u).ncard + (N v).ncard ≤ _
    omega
  by_contra hno
  have hwcut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hmass : (↑(n / 2) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) := by
    apply lt_of_not_ge
    intro hcost
    exact hno (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half
      G w hw hmass hcost)
  apply hno
  rcases hEnd with hEnd | hEnd
  · exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2s hEnd hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hR hlight htriple hC4 hres hwcut
  · exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2s hEnd hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu hmax hR hlight htriple hC4 hres hwcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H1_R1
