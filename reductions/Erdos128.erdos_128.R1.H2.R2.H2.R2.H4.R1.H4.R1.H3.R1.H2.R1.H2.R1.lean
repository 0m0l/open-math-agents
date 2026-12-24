import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1

/-!
Keep all of color 1. If the color-0 neighbors of `u` can complete the
half, fill from those neighbors. Otherwise keep them all and complete the
half from the color-2 neighbors. The two cuts give separate edge bounds.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

private lemma ordered_count {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (∑ x : V, ∑ y : V, if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then (1 : ℚ) else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℚ) := by
  classical
  let F := S.toFinset
  have hF : (F : Set V) = S := Set.coe_toFinset S
  rw [← hF]
  have hrow (x : V) : (∑ y : V, if x ∈ F ∧ (y ∈ F ∧ G.Adj x y) then (1 : ℚ) else 0) =
      if x ∈ F then ((F.filter (G.Adj x)).card : ℚ) else 0 := by
    by_cases hx : x ∈ F
    · simp only [hx, true_and, if_true]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y => y ∈ F ∧ G.Adj x y) = F.filter (G.Adj x) := by
        ext y
        simp
      rw [hf]
      simp
    · simp [hx]
  simp_rw [Finset.mem_coe, hrow]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast (two_mul_induce_edgeSet_ncard G F).symm

private lemma extend_half {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Set V)
    (hd : Disjoint S T) (hT : G.IsIndepSet T)
    (hS : S.ncard ≤ Fintype.card V / 2)
    (hST : Fintype.card V / 2 ≤ S.ncard + T.ncard)
    (hpos : 0 < T.ncard)
    (hdense : ∀ U : Set V, Fintype.card V / 2 ≤ U.ncard →
      (Fintype.card V)^2 < 50*(G.induce U).edgeSet.ncard) :
    let n := Fintype.card V
    let k := n / 2
    let E U := (G.induce U).edgeSet.ncard
    n^2*T.ncard < 50*((S.ncard+T.ncard-k)*E S + (k-S.ncard)*E (S∪T)) := by
  classical
  dsimp only
  let n := Fintype.card V
  let k := n / 2
  let a := S.ncard
  let b := T.ncard
  let E U := (G.induce U).edgeSet.ncard
  let t : ℚ := ((k-a : ℕ) : ℚ)/b
  have hb : (0 : ℚ) < b := by exact_mod_cast hpos
  have ht₀ : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hb.le
  have ht₁ : t ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast (show k-a ≤ b by omega))
  have htb : t * (b : ℚ) = ((k-a : ℕ) : ℚ) := div_mul_cancel₀ _ hb.ne'
  let w (x : V) : ℚ := if x ∈ S then 1 else if x ∈ T then t else 0
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    split_ifs <;> constructor <;> linarith
  have hmass : (k : ℚ) ≤ ∑ x, w x := by
    have hsplit (x : V) : w x = (if x ∈ S then 1 else 0) + (if x ∈ T then t else 0) := by
      by_cases hx : x ∈ S
      · have hxt := (Set.disjoint_left.mp hd hx : x ∉ T)
        simp [w, hx, hxt]
      · simp [w, hx]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [← Set.toFinset_ofPred, Set.ofPred_mem_eq, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← Set.ncard_eq_toFinset_card' S, ← Set.ncard_eq_toFinset_card' T]
    change (k : ℚ) ≤ a + b*t
    rw [mul_comm (b : ℚ), htb]
    exact_mod_cast (show k ≤ a+(k-a) by omega)
  have hterm (x y : V) :
      (if G.Adj x y then w x*w y else 0) =
        (1-t)*(if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then 1 else 0) +
        t*(if x ∈ S∪T ∧ (y ∈ S∪T ∧ G.Adj x y) then 1 else 0) := by
    by_cases hxy : G.Adj x y
    · have hnot : ¬ (x ∈ T ∧ y ∈ T) := fun h => hT h.1 h.2 hxy.ne hxy
      by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;>
        by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T <;>
        simp_all [w]
    · simp [hxy]
  have hcost : (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0) := by
    apply lt_of_not_ge
    intro hle
    obtain ⟨U, hU, hE⟩ := fractional_sparse_half G w hbox hmass hle
    have hH := hdense U (by omega)
    omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hcost
  rw [ordered_count G S] at hcost
  have hUnion := ordered_count G (S ∪ T)
  simp only [Set.mem_union] at hUnion hcost
  rw [hUnion] at hcost
  have hdiff : (1-t)*(b : ℚ) = ((a+b-k : ℕ) : ℚ) := by
    have hcalc : (a+b-k : ℕ) + (k-a) = b := by omega
    have hcast : ((a+b-k : ℕ) : ℚ) + ((k-a : ℕ) : ℚ) = b := by exact_mod_cast hcalc
    linarith
  have hh := mul_lt_mul_of_pos_right hcost hb
  have heq : 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) =
      50*(((a+b-k : ℕ) : ℚ)*E S + ((k-a : ℕ) : ℚ)*E (S∪T)) := by
    rw [← hdiff, ← htb]
    ring
  change (n : ℚ)^2*b < 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) at hh
  rw [heq] at hh
  exact_mod_cast hh

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let k := n / 2
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let A := N u ∩ C 0
    let S := C 1 ∪ A
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    c u = 1 → c v = 0 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ ({u,v} : Set V), n ^ 2 * d x < 50 * (k - a (c x)) * E (C (c x) ∪ N x)) →
    (∀ U, k ≤ U.ncard → n ^ 2 < 50 * E U) →
    k ≤ S.ncard → n ^ 2 * A.ncard < 50 * (k - a 1) * E S → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let k := n / 2
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let A := N u ∩ C 0
    let B := N u ∩ C 2
    let S := C 1 ∪ A
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    c u = 1 → c v = 0 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x ∈ ({u,v} : Set V), n ^ 2 * d x < 50 * (k - a (c x)) * E (C (c x) ∪ N x)) →
    (∀ U, k ≤ U.ncard → n ^ 2 < 50 * E U) →
    S.ncard < k → n ^ 2 * B.ncard <
      50 * ((S.ncard + B.ncard - k) * E S + (k - S.ncard) * E (S ∪ B)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G c u v n k N d E e C a p
    hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle hpair hm2 hm3
    hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4 _ hEnd
  let A := N u ∩ C 0
  let B := N u ∩ C 2
  let S := C 1 ∪ A
  by_contra hno
  have hdense (U : Set V) (hU : k ≤ U.ncard) : n^2 < 50*E U := by
    apply Nat.lt_of_not_ge
    intro h
    exact hno ⟨U, by omega, h⟩
  have hleft : a 1 < k := by
    have ha : 5*a 1 < 2*n := by omega
    omega
  have hdA : Disjoint (C 1) A := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hx' : c x = 1 := hx
    have hy' : c x = 0 := hy.2
    exact (by decide : (1 : Fin 3) ≠ 0) (hx'.symm.trans hy')
  have hs : S.ncard = a 1 + A.ncard := Set.ncard_union_eq hdA
  have hinB : G.IsIndepSet B := by
    intro x hx y hy _ hxy
    exact hc x y hxy (hx.2.trans hy.2.symm)
  have hdB : Disjoint S B := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h2 : c x = 2 := hy.2
    rcases hx with hx | hx
    · have h1 : c x = 1 := hx
      exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
    · have h0 : c x = 0 := hx.2
      exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans h2)
  have hzero : E (C 1) = 0 := by
    have hG : G.induce (C 1) = ⊥ := by
      ext x y
      simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      exact fun h => hc x y h (x.property.trans y.property.symm)
    change (G.induce (C 1)).edgeSet.ncard = 0
    simp [hG]
  by_cases hcase : k ≤ S.ncard
  · have hpos : 0 < A.ncard := by omega
    have hA : G.IsIndepSet A := by
      intro x hx y hy _ hxy
      exact hc x y hxy (hx.2.trans hy.2.symm)
    have hbound := extend_half G (C 1) A hdA hA (by omega : a 1 ≤ k)
      (by omega : k ≤ a 1 + A.ncard) hpos hdense
    dsimp only at hbound
    change n^2*A.ncard <
      50*((a 1+A.ncard-k)*E (C 1) + (k-a 1)*E S) at hbound
    rw [hzero, mul_zero, zero_add] at hbound
    exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4
      hEnd hdense hcase (by simpa only [Nat.mul_assoc] using hbound)
  · have hsplit : A ∪ B = N u := by
      ext x
      constructor
      · rintro (hx | hx) <;> exact hx.1
      · intro hx
        have hnot : c x ≠ 1 := fun heq => hc u x hx (hu.trans heq.symm)
        generalize hh : c x = i at hnot
        fin_cases i
        · exact Or.inl ⟨hx, hh⟩
        · exact (hnot rfl).elim
        · exact Or.inr ⟨hx, hh⟩
    have hAB : Disjoint A B := hdB.mono Set.subset_union_right (fun _ h => h)
    have hcount := Set.ncard_union_eq hAB
    rw [hsplit] at hcount
    change d u = A.ncard + B.ncard at hcount
    have htot : a 0 + a 1 + a 2 = n := by
      let Q : Fin 3 → Finset V := fun i => Finset.univ.filter (fun x => c x = i)
      have hQ (i : Fin 3) : a i = (Q i).card := by
        have heq : C i = (Q i : Set V) := by ext x; simp [C, Q]
        change (C i).ncard = _
        rw [heq, Set.ncard_coe_finset]
      simp only [hQ]
      have hsumQ := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset V) (Finset.univ : Finset (Fin 3)) c
      simpa [Q, Fin.sum_univ_three, n] using hsumQ
    have hcover : k ≤ S.ncard+B.ncard := by omega
    have hpos : 0 < B.ncard := by omega
    have hbound := extend_half G S B hdB hinB (by omega : S.ncard ≤ k) hcover hpos hdense
    exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight htriple hC4
      hEnd hdense (lt_of_not_ge hcase) hbound

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
