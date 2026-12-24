import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Weight the two cut inequalities so that edges into the complement have the same coefficient. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P Q B n E p q b t m x y iP iQ iB dPQ dPB dQB hb hpq cut
  classical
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
  have ha : (A.card:ℚ) = p := by
    change ((F P).card:ℚ) = (P.ncard:ℚ)
    rw [cardF]
  have hc : (C.card:ℚ) = q := by
    change ((F Q).card:ℚ) = (Q.ncard:ℚ)
    rw [cardF]
  have hi : (I.card:ℚ) = b := by
    change ((F B).card:ℚ) = (B.ncard:ℚ)
    rw [cardF]
  have hw : (W.card:ℚ) = n-(p+q+b) := by
    have hs : S.card + W.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint dSW, un, Finset.card_univ]
    have hS : S.card = A.card + C.card + I.card := by
      rw [Finset.card_union_of_disjoint dACI, Finset.card_union_of_disjoint dAC]
    have h : (S.card:ℚ) + W.card = n := by exact_mod_cast hs
    have h' : (S.card:ℚ) = A.card+C.card+I.card := by exact_mod_cast hS
    linarith
  have hwpos : (0:ℚ) < W.card := by linarith
  have htw : t * W.card = (n:ℚ)/2-b := by
    dsimp only [t]
    rw [← hw, div_mul_cancel₀ _ hwpos.ne']
  have ht0 : 0 ≤ t := by
    exact div_nonneg (by linarith) (hw ▸ hwpos.le)
  have ht1 : t ≤ 1 := by
    apply (div_le_one (show 0 < (n:ℚ)-(p+q+b) from hw ▸ hwpos)).mpr
    linarith
  have hhalf : ((n/2:ℕ):ℚ) ≤ (n:ℚ)/2 := by
    have h : 2 * (n/2) ≤ n := by omega
    have h' : (2:ℚ) * ((n/2:ℕ):ℚ) ≤ n := by exact_mod_cast h
    linarith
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
  have dTW : Disjoint T W := dSW.mono_left Finset.subset_union_left
  have hTcard : (T.card:ℚ) = p+q := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint dAC, Nat.cast_add, ha, hc]
  have hTedges : (L T T:ℚ) = 2*m := by
    have h : L T T = 2*L A C := by
      dsimp only [T]
      rw [luL _ _ _ dAC, luR _ _ _ dAC, luR _ _ _ dAC, lA, lC, lcomm C A]
      omega
    rw [h, Nat.cast_mul, Nat.cast_ofNat, lm]
  let r := 1-t
  have hr0 : 0 < r := by
    have ht : t < 1 := (div_lt_one (show 0 < (n:ℚ)-(p+q+b) from hw ▸ hwpos)).mpr (by linarith)
    dsimp only [r]
    linarith
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  have htpos : 0 < t := div_pos (sub_pos.mpr hb) (hw ▸ hwpos)
  have hrw : r * W.card = (n:ℚ)/2-(p+q) := by
    dsimp only [r]
    rw [sub_mul, one_mul, htw, hw]
    ring
  have pin (J : Finset V) (s : ℚ) (hd : Disjoint J W) (hs : 0 ≤ s) (hs1 : s ≤ 1)
      (hfill : (J.card:ℚ)+s*W.card = n/2) :
      (n:ℚ)^2 < 25*((L J J:ℚ)+2*(L J W:ℚ)*s+(L W W:ℚ)*s^2) := by
    let w : V → ℚ := fun z => (if z ∈ J then 1 else 0) + (if z ∈ W then s else 0)
    have hbox (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
      by_cases hz : z ∈ J
      · simp [w, hz, Finset.disjoint_left.mp hd hz]
      · by_cases hz' : z ∈ W <;> simp [w, hz, hz', hs, hs1]
    have hmass : ∑ z, w z = (n:ℚ)/2 := by
      simpa [w, Finset.sum_add_distrib, mul_comm (W.card:ℚ) s] using hfill
    have hcut := cut w hbox (hmass ▸ hhalf)
    rw [weighted_pair G J W 1 s] at hcut
    simpa only [L, one_pow, mul_one] using hcut
  have hbcut := pin I t dIW ht0 ht1 (by rw [hi, htw]; ring)
  have hacut := pin T r dTW hr0.le hr1 (by rw [hTcard, hrw]; ring)
  rw [lI, Nat.cast_zero, zero_add] at hbcut
  rw [hTedges] at hacut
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
  have hwtd := add_lt_add (mul_lt_mul_of_pos_left hbcut hr0)
    (mul_lt_mul_of_pos_left hacut htpos)
  have hrs : r+t = 1 := by dsimp only [r]; ring
  rw [← add_mul, hrs, one_mul] at hwtd
  refine hwtd.trans_le (le_of_eq ?_)
  calc
    _ = 50*t*m+25*t*r*(2*(L T W:ℚ)+2*(L I W:ℚ)+(L W W:ℚ)*(r+t)) := by ring
    _ = 50*t*(m+(1-t)*((G.edgeSet.ncard:ℚ)-m-x-y)) := by
      rw [hrs, mul_one, show 2*(L T W:ℚ)+2*(L I W:ℚ)+(L W W:ℚ) =
        2*((G.edgeSet.ncard:ℚ)-m-x-y) by linarith only [he]]
      dsimp only [r]
      ring
