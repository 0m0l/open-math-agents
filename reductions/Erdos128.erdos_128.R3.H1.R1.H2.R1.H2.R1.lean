import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H2
-- Credit: @minimumnz

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1

-- Sample a half by taking all of one colour and the cheapest possible
-- vertices from another. Sum the inequalities for both directions of
-- the opposite pair to get a bound depending on just one colour size.
-- Uses the degree-sum identities of @iskamag imported through R3.
open Finset OMA.R_Erdos128_erdos_128_R3

lemma cheap {V : Type} [DecidableEq V] (w : V → ℕ) (k : ℕ)
    (B : Finset V) (hk : k ≤ B.card) :
    ∃ S ⊆ B, S.card = k ∧ B.card * (∑ x ∈ S, w x) ≤ k * (∑ x ∈ B, w x) := by
  by_cases h : k = B.card
  · exact ⟨B,Subset.rfl,h.symm,by rw [h]⟩
  by_cases hz : k = 0
  · exact ⟨∅,empty_subset _,hz.symm,by simp⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image B w (card_pos.mp (by omega))
  have hcx := card_erase_of_mem hx
  obtain ⟨S,hs,hc,hl⟩ := cheap w k (B.erase x) (by omega)
  have hm : (∑ y ∈ S, w y) ≤ k*w x := by
    simpa [hc] using sum_le_card_nsmul S w (w x) (fun y hy => hmax y (mem_erase.mp (hs hy)).2)
  refine ⟨S,hs.trans (erase_subset _ _),hc,?_⟩
  rw [← sum_erase_add B w hx,mul_add]
  calc
    _ = ((B.erase x).card+1) * ∑ y ∈ S, w y := by rw [show (B.erase x).card+1=B.card by omega]
    _ ≤ _ := by rw [add_mul,one_mul];omega
termination_by B.card
decreasing_by have := card_erase_of_mem hx;omega

lemma independent_union {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hd : Disjoint A B)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hb : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (G.induce (↑(A ∪ B) : Set V)).edgeSet.ncard = ∑ w ∈ B, #(A.filter (G.Adj w)) := by
  have he := two_mul_induce_edgeSet_ncard G (A ∪ B)
  rw [sum_adj_union_indep G hd ha] at he
  have hz : (∑ u ∈ B, #(B.filter (G.Adj u))) = 0 := by
    apply sum_eq_zero
    intro u hu
    rw [card_eq_zero,filter_eq_empty_iff]
    exact hb u hu
  rw [hz] at he
  omega

lemma obstruction {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card V = n) (he : 4 ∣ n)
    (fail : ∀ S : Set V, 2*S.ncard + 1 ≥ n → n^2 < 50*(G.induce S).edgeSet.ncard)
    {A B : Finset V} (hd : Disjoint A B)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hb : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (h₁ : 2*A.card < n) (h₂ : n ≤ 2*(A.card+B.card)) :
    n^2*B.card < 25*(n-2*A.card)*(G.induce (↑(A ∪ B) : Set V)).edgeSet.ncard := by
  let k := n/2-A.card
  have hk : 0 < k := by unfold k;omega
  obtain ⟨S,hS,hc,hcheap⟩ := cheap (fun w => #(A.filter (G.Adj w))) k B (by unfold k;omega)
  have ht : n^2 < 50 * (G.induce (↑(A ∪ S) : Set V)).edgeSet.ncard := by
    apply fail
    rw [Set.ncard_coe_finset,card_union_of_disjoint (hd.mono_right hS),hc]
    unfold k;omega
  rw [independent_union G (hd.mono_right hS) ha (fun x hx y hy => hb x (hS hx) y (hS hy))] at ht
  rw [independent_union G hd ha hb,show n-2*A.card=2*k by unfold k;omega]
  have hpos : 0 < B.card := by omega
  nlinarith only [Nat.mul_lt_mul_of_pos_right ht hpos,hcheap]

lemma sums {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (full : A ∪ B ∪ C = univ)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (ib : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (ic : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    (G.induce (↑(A ∪ B) : Set V)).edgeSet.ncard +
    (G.induce (↑(A ∪ C) : Set V)).edgeSet.ncard +
    (G.induce (↑(B ∪ C) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  have all : 2*G.edgeSet.ncard =
      ∑ u ∈ A ∪ (B ∪ C), #((A ∪ (B ∪ C)).filter (G.Adj u)) := by
    rw [← union_assoc,full]
    have he : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [he,← G.sum_degrees_eq_twice_card_edges]
    simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  rw [sum_adj_union_indep G (disjoint_union_right.mpr ⟨hab,hac⟩) ia,
      sum_union hbc,← two_mul_induce_edgeSet_ncard G] at all
  rw [independent_union G hab ia ib,independent_union G hac ia ic]
  omega

lemma arithmetic {n a b c x y z : ℕ} (hn : 0 < n) (parts : a+b+c=n)
    (ha : 2*a<n) (hb : 2*b<n) (hc : 2*c<n)
    (up : 8*(x+y+z)<n^2)
    (h₁ : n^2*b < 25*(n-2*a)*x) (h₂ : n^2*c < 25*(n-2*a)*y)
    (h₃ : n^2*c < 25*(n-2*b)*z) (h₄ : n^2*b < 25*(n-2*c)*z) :
    50*a^2 + 4*n^2 < 29*n*a ∧ (n ≤ 3*a → 3*n^2 < 25*(x+y+z)) := by
  have hpa : 0 < a := by omega
  have hna : a ≤ n := by omega
  have hg : n^3*(n-a) < 50*a*(n-2*a)*(x+y+z) := by
    have hxy : n^2*(n-a) < 25*(n-2*a)*(x+y) := by
      rw [show n-a=b+c by omega]
      nlinarith only [h₁,h₂]
    have hz : n^2*(n-a) < 50*a*z := by
      rw [show n-a=b+c by omega]
      have hh := Nat.add_lt_add h₃ h₄
      rw [← Nat.add_mul,← Nat.mul_add 25,show n-2*b+(n-2*c)=2*a by omega] at hh
      nlinarith only [hh]
    have hh := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hxy (show 0 < 2*a by omega))
      (Nat.mul_lt_mul_of_pos_left hz (show 0 < n-2*a by omega))
    rw [← Nat.add_mul,show 2*a+(n-2*a)=n by omega] at hh
    nlinarith only [hh]
  have hpos : 0 < 50*a*(n-2*a) := by
    have h : 0 < n-2*a := by omega
    positivity
  constructor
  · have he := Nat.mul_lt_mul_of_pos_left up hpos
    have hlt : 8*n*(n-a) < 50*a*(n-2*a) := by
      apply lt_of_mul_lt_mul_left (a:=n^2) _ (Nat.zero_le _)
      nlinarith only [he,hg]
    zify [ha.le,hna] at hlt ⊢
    nlinarith only [hlt]
  intro hmax
  have hlow : 6*a*(n-2*a) ≤ n*(n-a) := by
    zify [ha.le,hna] at *
    nlinarith only [mul_nonneg (show (0:ℤ) ≤ 3*a-n by omega) (show (0:ℤ) ≤ 4*a-n by omega)]
  have hp : 0 < a*(n-2*a) := by
    have h : 0 < n-2*a := by omega
    positivity
  apply lt_of_mul_lt_mul_left (a:=a*(n-2*a)) _ hp.le
  nlinarith only [Nat.mul_le_mul_left (n^2) hlow,hg]

lemma partitionInfo {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : Fintype.card V = n) (he : 4 ∣ n)
    (hup : 8*G.edgeSet.ncard < n^2)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → n ≤ 4 * I.card →
      n ^ 2 < 25 * I.card * (n - 2 * I.card))
    (fail : ∀ S : Set V, 2*S.ncard + 1 ≥ n → n^2 < 50*(G.induce S).edgeSet.ncard)
    (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (full : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (ib : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (ic : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    50*A.card^2 + 4*n^2 < 29*n*A.card ∧
    (n ≤ 3*A.card → 3*n^2 < 25*G.edgeSet.ncard) ∧ A.card+B.card+C.card=n := by
  classical
  have hu : A ∪ B ∪ C = univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true,or_assoc]
    exact full v
  have parts : A.card+B.card+C.card=n := by
    have hh := congrArg Finset.card hu
    rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),
      card_union_of_disjoint hab,card_univ,hn] at hh
  have small (I : Finset V) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : 2*I.card<n := by
    by_contra! hl
    have h := hind I (by intro x hx y hy _; exact hi x hx y hy) (by omega)
    rw [Nat.sub_eq_zero_of_le hl,mul_zero] at h
    omega
  have ha := small A ia
  have hb := small B ib
  have hc := small C ic
  have hh := obstruction G hn he fail hbc.symm ic ib hc (by omega)
  rw [union_comm C B] at hh
  rw [← sums G A B C hab hac hbc hu ia ib ic] at hup ⊢
  have h := arithmetic (by omega) parts ha hb hc hup
    (obstruction G hn he fail hab ia ib ha (by omega))
    (obstruction G hn he fail hac ia ic ha (by omega))
    (obstruction G hn he fail hbc ib ic hb (by omega)) hh
  exact ⟨h.1,h.2,parts⟩

lemma colour {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : Fintype.card V = n) (he : 4 ∣ n)
    (hup : 8*G.edgeSet.ncard < n^2)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → n ≤ 4 * I.card →
      n ^ 2 < 25 * I.card * (n - 2 * I.card))
    (fail : ∀ S : Set V, 2*S.ncard + 1 ≥ n → n^2 < 50*(G.induce S).edgeSet.ncard)
    (c : G.Coloring (Fin 3)) :
    3*n^2 < 25*G.edgeSet.ncard ∧ ∀ t : Fin 3,
      50*(c.colorClass t).ncard^2 + 4*n^2 < 29*n*(c.colorClass t).ncard := by
  classical
  let X := fun t : Fin 3 => univ.filter (fun v => c v = t)
  have xi (t) : ∀ x ∈ X t, ∀ y ∈ X t, ¬ G.Adj x y :=
    fun _ hx _ hy hadj => c.valid hadj (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
  have xd (i j : Fin 3) (h:i≠j) : Disjoint (X i) (X j) :=
    disjoint_left.mpr fun _ hx hy => h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have full (v) : v ∈ X 0 ∨ v ∈ X 1 ∨ v ∈ X 2 := by
    have ht : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
    simpa [X] using ht (c v)
  have p := partitionInfo G hn he hup hind fail
  have p₀ := p (X 0) (X 1) (X 2) (xd _ _ (by decide)) (xd _ _ (by decide))
    (xd _ _ (by decide)) full (xi _) (xi _) (xi _)
  have p₁ := p (X 1) (X 2) (X 0) (xd _ _ (by decide)) (xd _ _ (by decide))
    (xd _ _ (by decide)) (fun v => by specialize full v; tauto) (xi _) (xi _) (xi _)
  have p₂ := p (X 2) (X 0) (X 1) (xd _ _ (by decide)) (xd _ _ (by decide))
    (xd _ _ (by decide)) (fun v => by specialize full v; tauto) (xi _) (xi _) (xi _)
  constructor
  · have hs := p₀.2.2
    by_cases h : n ≤ 3*(X 0).card
    · exact p₀.2.1 h
    by_cases h' : n ≤ 3*(X 1).card
    · exact p₁.2.1 h'
    exact p₂.2.1 (by omega)
  intro t
  have hc : (c.colorClass t).ncard=(X t).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [X, SimpleGraph.Coloring.colorClass]
  rw [hc]
  fin_cases t
  · exact p₀.1
  · exact p₁.1
  · exact p₂.1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ x y : V, x ≠ y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) →
    (8 * G.edgeSet.ncard < Fintype.card V ^ 2) →
    (∀ (c : G.Coloring (Fin 3)) (t : Fin 3),
      50 * (c.colorClass t).ncard ^ 2 + 4 * Fintype.card V ^ 2 <
        29 * Fintype.card V * (c.colorClass t).ncard) →
    (∃ c : G.Coloring (Fin 3), ∀ i j, (c.colorClass i).ncard ≤ (c.colorClass j).ncard + 1) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ x y : V, x ≠ y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) →
    (8 * G.edgeSet.ncard < Fintype.card V ^ 2) →
    (∀ (c : G.Coloring (Fin 3)) (t : Fin 3),
      50 * (c.colorClass t).ncard ^ 2 + 4 * Fintype.card V ^ 2 <
        29 * Fintype.card V * (c.colorClass t).ncard) →
    ¬ (∃ c : G.Coloring (Fin 3), ∀ i j, (c.colorClass i).ncard ≤ (c.colorClass j).ncard + 1) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ G hcf h4 hcol hC5 hAnd3 hdeg _ hind hexp hmatch hdel hB h8
  by_contra! hf
  have info := colour G rfl h4 h8 hind hf
  have ht := (info (Classical.choice hcol)).1
  have hs : (∀ (c : G.Coloring (Fin 3)) (t : Fin 3),
      50 * (c.colorClass t).ncard ^ 2 + 4 * Fintype.card V ^ 2 <
        29 * Fintype.card V * (c.colorClass t).ncard) := fun c => (info c).2
  have ok : ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    by_cases h : (∃ c : G.Coloring (Fin 3), ∀ i j, (c.colorClass i).ncard ≤ (c.colorClass j).ncard + 1)
    · exact h₁ V G hcf h4 hcol hC5 hAnd3 hdeg ht hind hexp hmatch hdel hB h8 hs h
    · exact h₂ V G hcf h4 hcol hC5 hAnd3 hdeg ht hind hexp hmatch hdel hB h8 hs h
  obtain ⟨S,hS,he⟩ := ok
  exact (hf S hS).not_ge he

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1
