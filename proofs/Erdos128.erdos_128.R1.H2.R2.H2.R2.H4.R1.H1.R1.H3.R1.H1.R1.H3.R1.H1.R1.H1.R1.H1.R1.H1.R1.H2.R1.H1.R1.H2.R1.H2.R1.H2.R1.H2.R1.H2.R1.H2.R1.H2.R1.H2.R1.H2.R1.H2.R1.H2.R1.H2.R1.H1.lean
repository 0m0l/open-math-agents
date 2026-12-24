import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the edges out of the shared color class and count its edges into the complement. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have sharpen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : G.Coloring (Fin 3)) (u v : V),
    let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
    ∀ (g : Fin 5 → R),
    let n := Fintype.card V; let d z := (N z).ncard
    let B := {z | c z = c u}
    let M i := N (g i).1
    let A := B ∩ N v; let L := (B ∩ (M 1 ∩ M 4)) \ N v
    let Y := (B ∩ (M 1 ∩ M 3)) \ N v
    let Z := (B ∩ (M 2 ∩ M 4)) \ N v
    (∀ a z, G.Adj a z → d a+d z ≤ d u+d v) → (∀ z, 10*d z < 3*n) →
    (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
    (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
    let K := 3*(n:ℚ)/10
    ∑ z ∈ B.toFinite.toFinset, (d z:ℚ) ≤
      K*B.ncard - (K-d u)*A.ncard - (K-d (g 0).1)*L.ncard -
        (K-d (g 2).1)*Y.ncard - (K-d (g 3).1)*Z.ncard := by
    intro V _ G _ c u v N R g n d B M A L Y Z hmax hdeg hreplace hfilter K
    classical
    let F := B.toFinite.toFinset
    let T := A.toFinite.toFinset
    let S := L.toFinite.toFinset
    let J := Y.toFinite.toFinset
    let I := Z.toFinite.toFinset
    have hT (z : V) : z ∈ T ↔ z ∈ A := Set.Finite.mem_toFinset _
    have hS (z : V) : z ∈ S ↔ z ∈ L := Set.Finite.mem_toFinset _
    have hJ (z : V) : z ∈ J ↔ z ∈ Y := Set.Finite.mem_toFinset _
    have hI (z : V) : z ∈ I ↔ z ∈ Z := Set.Finite.mem_toFinset _
    have hF (z : V) : z ∈ F ↔ z ∈ B := Set.Finite.mem_toFinset _
    have forbid (z : V) (i j k : Fin 5) (hc : ({i,j,k} : Finset (Fin 5)).card = 3)
        (hi : G.Adj (g i).1 z) (hj : G.Adj (g j).1 z) (hk : G.Adj (g k).1 z) : False := by
      have sub : ({i,j,k} : Finset (Fin 5)) ⊆ univ.filter (fun r => G.Adj z (g r).1) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hr with rfl | rfl | rfl
        · exact hi.symm
        · exact hj.symm
        · exact hk.symm
      have hi := Finset.card_le_card sub
      rw [hc] at hi
      have hcap := hfilter z
      exact (by omega : False)
    have replacement (z : V) (hz : z ∈ B) (hv : z ∉ N v) (i : Fin 5)
        (ha : G.Adj (g (i-1)).1 z) (hb : G.Adj (g (i+1)).1 z) : (d z:ℚ) ≤ d (g i).1 := by
      have hnu : z ∉ N u := fun hAdj => c.valid hAdj hz.symm
      have hr : z ∈ R := ⟨Set.mem_univ _, fun h' => h'.elim hnu hv⟩
      exact_mod_cast hreplace ⟨z, hr⟩ i ha hb
    have pointwise (z : V) : (d z:ℚ) ≤
        K - (if z ∈ T then K-(d u:ℚ) else 0) - (if z ∈ S then K-(d (g 0).1:ℚ) else 0) -
          (if z ∈ J then K-(d (g 2).1:ℚ) else 0) - (if z ∈ I then K-(d (g 3).1:ℚ) else 0) := by
      by_cases hz : z ∈ T
      · have ha := (hT z).mp hz
        have hs : z ∉ S := fun h => ((hS z).mp h).2 ha.2
        have hj : z ∉ J := fun h => ((hJ z).mp h).2 ha.2
        have hi : z ∉ I := fun h => ((hI z).mp h).2 ha.2
        have h := hmax v z ha.2
        have hd : d z ≤ d u := by omega
        simpa [hz, hs, hj, hi] using (show (d z:ℚ) ≤ d u by exact_mod_cast hd)
      · by_cases hs : z ∈ S
        · have ha := (hS z).mp hs
          have hj : z ∉ J := fun h => forbid z 1 3 4 (by decide) ha.1.2.1 ((hJ z).mp h).1.2.2 ha.1.2.2
          have hi : z ∉ I := fun h => forbid z 1 2 4 (by decide) ha.1.2.1 ((hI z).mp h).1.2.1 ha.1.2.2
          have h4 : (0:Fin 5)-1=4 := by decide
          have h1 : (0:Fin 5)+1=1 := by decide
          have hd := replacement z ha.1.1 ha.2 0 (by rw [h4]; exact ha.1.2.2) (by rw [h1]; exact ha.1.2.1)
          simpa [hz, hs, hj, hi] using hd
        · by_cases hj : z ∈ J
          · have ha := (hJ z).mp hj
            have hi : z ∉ I := fun h => forbid z 1 2 3 (by decide) ha.1.2.1 ((hI z).mp h).1.2.1 ha.1.2.2
            have h1 : (2:Fin 5)-1=1 := by decide
            have h3 : (2:Fin 5)+1=3 := by decide
            have hd := replacement z ha.1.1 ha.2 2 (by rw [h1]; exact ha.1.2.1) (by rw [h3]; exact ha.1.2.2)
            simpa [hz, hs, hj, hi] using hd
          · by_cases hi : z ∈ I
            · have ha := (hI z).mp hi
              have h2 : (3:Fin 5)-1=2 := by decide
              have h4 : (3:Fin 5)+1=4 := by decide
              have hd := replacement z ha.1.1 ha.2 3 (by rw [h2]; exact ha.1.2.1) (by rw [h4]; exact ha.1.2.2)
              simpa [hz, hs, hj, hi] using hd
            · have hq : (10:ℚ)*d z < 3*n := by exact_mod_cast hdeg z
              simp only [hz, hs, hj, hi, if_false, sub_zero, K]
              linarith only [hq]
    have total := Finset.sum_le_sum (s := F) (fun z _ => pointwise z)
    simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at total
    have filtered (J' : Finset V) (h : J' ⊆ F) : F.filter (· ∈ J') = J' := by
      ext z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hz => h hz
    rw [filtered T (fun z hz => (hF z).mpr ((hT z).mp hz).1),
      filtered S (fun z hz => (hF z).mpr ((hS z).mp hz).1.1),
      filtered J (fun z hz => (hF z).mpr ((hJ z).mp hz).1.1),
      filtered I (fun z hz => (hF z).mpr ((hI z).mp hz).1.1)] at total
    have cards (S' : Set V) : S'.toFinite.toFinset.card = S'.ncard :=
      (Set.ncard_eq_toFinset_card S' S'.toFinite).symm
    dsimp only [F, T, S, J, I] at total
    rw [cards B, cards A, cards L, cards Y, cards Z] at total
    linarith only [total]

  have classBound : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : G.Coloring (Fin 3)) (i j k : Fin 3),
    let n := Fintype.card V
    let C r : Set V := {z | c z = r}
    let D := ∑ z ∈ (C i).toFinite.toFinset, ((G.neighborSet z).ncard:ℚ)
    i ≠ j → i ≠ k → j ≠ k →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
      (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
    (n:ℚ)^2/50*((C k).ncard/((n:ℚ)/2-(C j).ncard)) < (G.edgeSet.ncard:ℚ)-D := by
    clear sharpen
    have cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) :
      ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

    have cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
      ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun y hy hxy => hA hx hy hxy.ne hxy

    have weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
          ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t := by
      have step (x y : V) :
          (if G.Adj x y then (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
          (if x ∈ A then if y ∈ B then if G.Adj x y then s * t else 0 else 0 else 0) := by
        split_ifs <;> simp_all
      calc
        _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then s * t else 0 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [step]
          by_cases hx : x ∈ A
          · simp only [hx, if_true]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hx]
        _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = _ := by
          simp only [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

    have weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
      let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
      (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
        ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * s ^ 2 +
          2 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t +
          ((∑ x ∈ B, #(B.filter (G.Adj x)) : ℕ) : ℚ) * t ^ 2 := by
      intro w
      dsimp only [w]
      simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term, cross_comm G B A]
      ring

    have cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
      ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
        ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
      Finset.sum_union h

    have cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
      ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
        ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
      rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

    have partition_edges {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
        (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
        (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
        (hC : G.IsIndepSet (C : Set V)) (hu : (A ∪ B) ∪ C = univ) :
        G.edgeSet.ncard = ∑ x ∈ A, #(B.filter (G.Adj x)) +
          ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) := by
      have hd : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
      have h : ∑ x ∈ (univ : Finset V), #((univ : Finset V).filter (G.Adj x)) = 2 * G.edgeSet.ncard := by
        rw [two_mul_edgeSet_ncard G]
        exact Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm
      rw [← hu, cross_union_left G _ _ _ hd, cross_union_left G A B _ hAB,
        cross_union_right G A _ _ hd, cross_union_right G B _ _ hd,
        cross_union_right G C _ _ hd, cross_union_right G A A B hAB,
        cross_union_right G B A B hAB, cross_union_right G C A B hAB,
        cross_zero G A hA, cross_zero G B hB, cross_zero G C hC,
        cross_comm G B A, cross_comm G C A, cross_comm G C B] at h
      omega

    intro V _ G _ c i j k n C D hij hik hjk hind cut
    classical
    let F (r : Fin 3) := (C r).toFinite.toFinset
    let T := F i
    let A := F j
    let B := F k
    have hF (r : Fin 3) : (F r : Set V) = C r := Set.Finite.coe_toFinset _
    have hcard (r : Fin 3) : (F r).card = (C r).ncard := by
      rw [← Set.ncard_coe_finset, hF]
    have hm (z : V) (r : Fin 3) : z ∈ F r ↔ c z = r := by
      change z ∈ (F r : Set V) ↔ _
      rw [hF]
      rfl
    have hd {r s : Fin 3} (h : r ≠ s) : Disjoint (F r) (F s) :=
      Finset.disjoint_left.mpr fun z hr hs => h (((hm z r).mp hr).symm.trans ((hm z s).mp hs))
    have hi (r : Fin 3) : G.IsIndepSet (F r : Set V) := by
      rw [hF]
      exact fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
    have covers : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ r, r = i ∨ r = j ∨ r = k := by
      decide
    have cover : (T ∪ A) ∪ B = univ := by
      ext z
      simpa only [Finset.mem_union, Finset.mem_univ, iff_true, T, A, B, hm, or_assoc] using
        covers i j k hij hik hjk (c z)
    have sizes : T.card + A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint (show Disjoint T A from hd hij),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd hik, hd hjk⟩),
        cover, Finset.card_univ]
    have small (r : Fin 3) : (8:ℚ) * (F r).card < 3*n := by
      have h := hind (F r) (hi r)
      rw [Set.ncard_coe_finset] at h
      exact_mod_cast h
    have sq : (T.card:ℚ) + A.card + B.card = n := by exact_mod_cast sizes
    have ha : (A.card:ℚ) < (n:ℚ)/2 := by
      have h : (0:ℚ) ≤ n := by positivity
      linarith only [small j, h]
    have ht : (T.card:ℚ) < (n:ℚ)/2 := by
      have h : (0:ℚ) ≤ n := by positivity
      linarith only [small i, h]
    have hb : (0:ℚ) < B.card := by linarith only [ha, ht, sq]
    let s : ℚ := ((n:ℚ)/2-A.card)/B.card
    have hs : 0 < s ∧ s ≤ 1 :=
      ⟨div_pos (sub_pos.mpr ha) hb, (div_le_one hb).mpr (by linarith only [sq, ht])⟩
    let w : V → ℚ := fun z => (if z ∈ A then 1 else 0) + (if z ∈ B then s else 0)
    have box (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
      dsimp [w]
      by_cases hz : z ∈ A
      · have hn : z ∉ B := fun h => Finset.disjoint_left.mp (hd hjk) hz h
        simp [hz, hn]
      · by_cases hn : z ∈ B <;> simp [hz, hn, hs.1.le, hs.2]
    have mass : (∑ z, w z) = (n:ℚ)/2 := by
      have coverMass : (B.card:ℚ) * s = (n:ℚ)/2-A.card := by
        dsimp only [s]
        exact mul_div_cancel₀ _ hb.ne'
      simp [w, Finset.sum_add_distrib, coverMass]
    have floor : ((n/2:ℕ):ℚ) ≤ (n:ℚ)/2 := by
      have hn : (2:ℚ)*((n/2:ℕ):ℚ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      linarith only [hn]
    let L := ∑ z ∈ A, #(B.filter (G.Adj z))
    have hc := cut w box (mass ▸ floor)
    rw [weighted_pair G A B 1 s, cross_zero G A (hi j), cross_zero G B (hi k)] at hc
    have hcross : (n:ℚ)^2 / 50 * ((B.card:ℚ)/((n:ℚ)/2-A.card)) < L := by
      have hs' : 0 < (n:ℚ)/2-A.card := sub_pos.mpr ha
      rw [mul_comm, div_mul_eq_mul_div, div_lt_iff₀ hs']
      change (n:ℚ)^2 < 25*(0*1^2+2*(L:ℚ)*1*s+0*s^2) at hc
      have h := mul_lt_mul_of_pos_right hc hb
      have hsB : s * (B.card:ℚ) = (n:ℚ)/2-A.card := div_mul_cancel₀ _ hb.ne'
      have hr : 25*(0*1^2+2*(L:ℚ)*1*s+0*s^2)*(B.card:ℚ) =
          50*(L:ℚ)*((n:ℚ)/2-A.card) := by
        calc
          _ = 50*(L:ℚ)*(s*(B.card:ℚ)) := by ring
          _ = _ := by rw [hsB]
      rw [hr] at h
      linarith only [h]
    have part := partition_edges G T A B (hd hij) (hd hik) (hd hjk) (hi i) (hi j) (hi k) cover
    have degreeN : (∑ z ∈ T, (G.neighborSet z).ncard) =
        (∑ z ∈ T, #(A.filter (G.Adj z))) + (∑ z ∈ T, #(B.filter (G.Adj z))) := by
      have h : (∑ z ∈ T, (G.neighborSet z).ncard) = ∑ z ∈ T, #(univ.filter (G.Adj z)) :=
        Finset.sum_congr rfl fun z _ => ncard_neighborSet_eq_card_filter G z
      rw [h, ← cover, cross_union_right G _ _ _ (Finset.disjoint_union_left.mpr ⟨hd hik, hd hjk⟩),
        cross_union_right G _ _ _ (hd hij), cross_zero G T (hi i), zero_add]
    have hdegree : D = ((∑ z ∈ T, (G.neighborSet z).ncard : ℕ):ℚ) := by
      dsimp only [D, T, F]
      rw [Nat.cast_sum]
    have hL : (L:ℚ) = (G.edgeSet.ncard:ℚ)-D := by
      rw [hdegree]
      have h : (∑ z ∈ T, (G.neighborSet z).ncard) + L = G.edgeSet.ncard := by
        rw [degreeN, part]
      have hh : ((∑ z ∈ T, (G.neighborSet z).ncard : ℕ):ℚ)+(L:ℚ) = G.edgeSet.ncard := by
        exact_mod_cast h
      linarith only [hh]
    rw [← hcard j, ← hcard k]
    exact hcross.trans_eq hL

  intro V _ G _ c u v N R g ζ o n size e d _E _C P Q B p q b m x y
    huv hc0 hc2u hc2v iP iQ dPQ hmax hdeg hind hfilter hreplace hcut U s h j k D K M Wcap Y Z
  classical
  have iB : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have dPB : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have dQB : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hc0.trans hb.symm)
  let degSum := ∑ z ∈ B.toFinite.toFinset, (d z:ℚ)
  have hdegSum : degSum ≤ Wcap-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard :=
    sharpen V G c u v g hmax hdeg hreplace hfilter
  have hleft : size^2/50*(k/(n/2-j)) < (e:ℚ)-degSum :=
    classBound V G c (c u) (c v) o (c.valid huv) hc2u.symm hc2v.symm hind hcut
  have hright : size^2/50*(j/(n/2-k)) < (e:ℚ)-degSum :=
    classBound V G c (c u) o (c v) hc2u.symm (c.valid huv) hc2v hind hcut
  have hcolor : degSum ≤ D := by
    dsimp only [D]
    rcases le_total (k/(n/2-j)) (j/(n/2-k)) with hk | hk
    · rw [max_eq_right hk]
      linarith only [hright]
    · rw [max_eq_left hk]
      linarith only [hleft]
  let E (T : Set V) : ℚ := (G.induce T).edgeSet.ncard
  have cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

  have cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hxy => hA hx hy hxy.ne hxy

  have cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
    Finset.sum_union h

  have cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
      ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
    rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

  let F (T : Set V) := T.toFinite.toFinset
  have coeF (T : Set V) : (F T : Set V) = T := Set.Finite.coe_toFinset _
  have cardF (T : Set V) : (F T).card = T.ncard := by rw [← Set.ncard_coe_finset, coeF]
  let A := F P
  let C := F Q
  let I := F B
  let S := (A ∪ C) ∪ I
  let W := univ \ S
  have d_fin {T U : Set V} (h : Disjoint T U) : Disjoint (F T) (F U) := by
    rw [← Finset.disjoint_coe, coeF, coeF]; exact h
  have dAC : Disjoint A C := d_fin dPQ
  have dAI : Disjoint A I := d_fin dPB
  have dCI : Disjoint C I := d_fin dQB
  have dACI : Disjoint (A ∪ C) I := Finset.disjoint_union_left.mpr ⟨dAI, dCI⟩
  have dSW : Disjoint S W := Finset.disjoint_sdiff
  have dIW : Disjoint I W := dSW.mono_left Finset.subset_union_right
  have un : S ∪ W = univ := by ext z; by_cases h : z ∈ S <;> simp [W, h]
  let L (T U : Finset V) : ℕ := ∑ z ∈ T, #(U.filter (G.Adj z))
  have lcomm (T U : Finset V) : L T U = L U T := cross_comm G T U
  have luL (T U Y : Finset V) (h : Disjoint T U) :
      L (T ∪ U) Y = L T Y + L U Y := cross_union_left G T U Y h
  have luR (T U Y : Finset V) (h : Disjoint U Y) :
      L T (U ∪ Y) = L T U + L T Y := cross_union_right G T U Y h
  have lA : L A A = 0 := cross_zero G A (by change G.IsIndepSet (F P : Set V); rwa [coeF])
  have lC : L C C = 0 := cross_zero G C (by change G.IsIndepSet (F Q : Set V); rwa [coeF])
  have lI : L I I = 0 := cross_zero G I (by change G.IsIndepSet (F B : Set V); rwa [coeF])
  have lE (T : Finset V) : L T T = 2*(G.induce (T : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G T).symm
  have lpair (T U : Finset V) (h : Disjoint T U) (hT : L T T = 0) (hU : L U U = 0) :
      L T U = (G.induce ((T : Set V) ∪ (U : Set V))).edgeSet.ncard := by
    have he := lE (T ∪ U)
    rw [Finset.coe_union, luL _ _ _ h, luR _ _ _ h, luR _ _ _ h, hT, hU, lcomm U T] at he
    omega
  have lm : (L A C:ℚ) = m := by
    rw [lpair A C dAC lA lC]
    change ((G.induce ((F P : Set V) ∪ (F Q : Set V))).edgeSet.ncard:ℚ) = m
    rw [coeF, coeF]
  have lx : (L A I:ℚ) = x := by
    rw [lpair A I dAI lA lI]
    change ((G.induce ((F P : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = x
    rw [coeF, coeF]
  have ly : (L C I:ℚ) = y := by
    rw [lpair C I dCI lC lI]
    change ((G.induce ((F Q : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = y
    rw [coeF, coeF]
  have ll : L S S = 2*(L A C + L A I + L C I) := by
    dsimp only [S]
    simp only [luL _ _ _ dACI, luR _ _ _ dACI, luL _ _ _ dAC, luR _ _ _ dAC,
      lA, lC, lI, lcomm C A, lcomm I A, lcomm I C]
    omega
  have lglobal : L univ univ = 2*G.edgeSet.ncard := by
    dsimp only [L]
    rw [two_mul_edgeSet_ncard G]
    exact Finset.sum_congr rfl fun z _ => (ncard_neighborSet_eq_card_filter G z).symm
  let T := A ∪ C
  have hpart : L univ univ = 2*(L A C+L A I+L C I)+2*(L T W+L I W)+L W W := by
    rw [← un, luL _ _ _ dSW, luR _ _ _ dSW, luR _ _ _ dSW, lcomm W S, ll]
    have hx : L S W = L T W+L I W := luL _ _ _ dACI
    rw [hx]
    omega
  have he : 2*(m+x+y)+2*((L T W:ℚ)+(L I W:ℚ))+(L W W:ℚ) =
      2*(G.edgeSet.ncard:ℚ) := by
    have h := congrArg (fun k : ℕ => (k:ℚ)) (hpart.symm.trans lglobal)
    push_cast at h
    linarith only [h, lm, lx, ly]
  have coeW : (W : Set V) = U := by
    simp only [U, W, S, A, C, I, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_union, coeF]
  have hUedge : (L W W:ℚ) = 2*E U := by
    rw [lE W, coeW, Nat.cast_mul, Nat.cast_ofNat]
  have hBU : (L I W:ℚ) = E (B ∪ U)-E U := by
    have h := lE (I ∪ W)
    rw [Finset.coe_union, show (I : Set V) = B from coeF B, coeW,
      luL _ _ _ dIW, luR _ _ _ dIW, luR _ _ _ dIW, lI, lcomm W I] at h
    have h' := congrArg (fun j : ℕ => (j:ℚ)) h
    push_cast at h'
    change _ = 2*E (B ∪ U) at h'
    linarith only [h', hUedge]
  have hTU : (L T W:ℚ) = (G.edgeSet.ncard:ℚ)-m-x-y-E (B ∪ U) := by
    linarith only [he, hUedge, hBU]
  have ldu : L I univ = L A I + L C I + L I W := by
    rw [← un, luR _ _ _ dSW]
    dsimp only [S]
    rw [luR _ _ _ dACI, luR _ _ _ dAC, lI, add_zero, lcomm I A, lcomm I C]
  have ld : (L I univ:ℚ) = degSum := by
    dsimp only [L, degSum, I, F]
    push_cast
    exact Finset.sum_congr rfl fun z _ => by
      change (↑(#(univ.filter (G.Adj z))) : ℚ) = ↑((G.neighborSet z).ncard)
      rw [ncard_neighborSet_eq_card_filter G z]
  have hsum : degSum = x+y+(L I W:ℚ) := by
    have hh : (L I univ:ℚ) = (L A I:ℚ)+(L C I:ℚ)+(L I W:ℚ) := by exact_mod_cast ldu
    rw [ld, lx, ly] at hh
    exact hh
  have hpos : 0 ≤ (L I W:ℚ) := Nat.cast_nonneg _
  have hrest : 0 ≤ (L T W:ℚ) := Nat.cast_nonneg _
  change 0 ≤ E (B∪U)-E U ∧
    E (B∪U)-E U ≤ min D (Wcap-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard)-x-y ∧
    E (B∪U) ≤ (e:ℚ)-m-x-y
  have hmin := le_min hcolor hdegSum
  constructor
  · linarith only [hBU, hpos]
  constructor
  · linarith only [hBU, hsum, hmin]
  · linarith only [hTU, hrest]
