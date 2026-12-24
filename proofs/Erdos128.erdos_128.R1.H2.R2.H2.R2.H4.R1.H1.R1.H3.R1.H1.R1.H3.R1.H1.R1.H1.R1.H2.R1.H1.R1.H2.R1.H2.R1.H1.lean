import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Count the edges across the complement partition and add the two padding inequalities. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  have combine (k b t s e x y z : ℚ)
      (ht : 0 ≤ t) (hz : 0 ≤ z) (hm : k/2 ≤ b+t)
      (hsum : s+x+y+z=e)
      (hB : k^2*b < 50*(s*b+(b+t-k/2)*x))
      (hT : k^2*t < 50*(s*t+(b+t-k/2)*y))
      (hfloor : k^2*t < 50*z*(k/2-b)) :
      k^2*(b+t) < 50*(k/2*s+(b+t-k/2)*(e-z)) ∧
      k^2*((b+t)*(k/2-b)+(b+t-k/2)*t) < 50*(k/2-b)*(k/2*s+(b+t-k/2)*e) := by
    have hjoint : k^2*(b+t) < 50*(k/2*s+(b+t-k/2)*(e-z)) := by
      rw [← hsum]
      nlinarith only [hB, hT]
    have hpos : 0 < k/2-b := by
      by_contra! hn
      have hle := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (50:ℚ)*z by positivity) hn
      exact (not_lt_of_ge (mul_nonneg (sq_nonneg k) ht)) (hfloor.trans_le hle)
    refine ⟨hjoint, ?_⟩
    have hleft := mul_lt_mul_of_pos_left hjoint hpos
    have hright := mul_le_mul_of_nonneg_left hfloor.le (sub_nonneg.mpr hm)
    calc
      _ = (k/2-b)*(k^2*(b+t))+(b+t-k/2)*(k^2*t) := by ring
      _ < (k/2-b)*(50*(k/2*s+(b+t-k/2)*(e-z))) +
          (b+t-k/2)*(50*z*(k/2-b)) := add_lt_add_of_lt_of_le hleft hright
      _ = _ := by ring
  intro V _ G _ B T S k b t m e s F hBT hB hT hm hpadB hpadT hfloor
  let P := B.toFinset
  let Q := T.toFinset
  let U := S.toFinset
  let f (X Y : Finset V) : ℕ := ∑ x ∈ X, #(Y.filter (G.Adj x))
  have hPQ : Disjoint P Q := by
    simpa only [P, Q, ← Finset.disjoint_coe, Set.coe_toFinset] using hBT
  have hPQU : Disjoint (P ∪ Q) U := by
    rw [← Set.toFinset_union]
    simpa only [U, S, ← Finset.disjoint_coe, Set.coe_toFinset] using
      (disjoint_compl_right : Disjoint (B ∪ T) ((B ∪ T)ᶜ))
  have hpart : (P ∪ Q) ∪ U = univ := by
    apply Finset.eq_univ_of_forall
    intro x
    simp only [P, Q, U, S, Finset.mem_union, Set.mem_toFinset, Set.mem_compl_iff, Set.mem_union]
    tauto
  have hmassNat : B.ncard + T.ncard + S.ncard = Fintype.card V := by
    have h := Finset.card_union_of_disjoint hPQU
    rw [hpart, Finset.card_univ, Finset.card_union_of_disjoint hPQ] at h
    simpa only [P, Q, U, ← Set.ncard_eq_toFinset_card'] using h.symm
  have hmass : (S.ncard : ℚ) = k - m := by
    have h : (B.ncard : ℚ) + T.ncard + S.ncard = Fintype.card V := by exact_mod_cast hmassNat
    change (S.ncard : ℚ) = (Fintype.card V : ℚ) - ((B.ncard : ℚ) + T.ncard)
    linarith only [h]
  have flip (X Y : Finset V) : f X Y = f Y X := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [G.adj_comm]
  have unionL (X Y Z : Finset V) (hd : Disjoint X Y) :
      f (X ∪ Y) Z = f X Z + f Y Z :=
    Finset.sum_union hd
  have unionR (X Y Z : Finset V) (hd : Disjoint Y Z) :
      f X (Y ∪ Z) = f X Y + f X Z := by
    rw [flip X, unionL _ _ _ hd, flip Y X, flip Z X]
  have zero (X : Finset V) (hi : G.IsIndepSet (X : Set V)) : f X X = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hxy => hi hx hy hxy.ne hxy
  have hPP := zero P (by simpa only [P, Set.coe_toFinset] using hB)
  have hQQ := zero Q (by simpa only [Q, Set.coe_toFinset] using hT)
  have hUU : f U U = 2*(G.induce S).edgeSet.ncard := by
    have h := (two_mul_induce_edgeSet_ncard G U).symm
    change f U U = 2*(G.induce (U : Set V)).edgeSet.ncard at h
    rw [show (U : Set V) = S from Set.coe_toFinset S] at h
    exact h
  have htot : f univ univ = 2*G.edgeSet.ncard := by
    simp only [f, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
  rw [← hpart, unionL _ _ _ hPQU, unionL _ _ _ hPQ] at htot
  simp only [unionR _ _ _ hPQU, unionR _ _ _ hPQ, hPP, hQQ, hUU,
    flip P U, flip Q U, flip Q P] at htot
  have hsumNat :
      (G.induce S).edgeSet.ncard + f U P + f U Q + f P Q = G.edgeSet.ncard := by
    omega
  have hsum : s + F S B + F S T + F B T = e := by
    have hF (X Y : Set V) (L M : Finset V) (hL : (L : Set V) = X) (hM : (M : Set V) = Y) :
        F X Y = (f L M : ℚ) := by
      have hX : X.toFinset = L := by
        ext x
        simp only [Set.mem_toFinset, ← hL, Finset.mem_coe]
      have hY : Y.toFinset = M := by
        ext y
        simp only [Set.mem_toFinset, ← hM, Finset.mem_coe]
      simpa only [F, ← hX, ← hY, f] using
        (rfl : (f X.toFinset Y.toFinset : ℚ) = f X.toFinset Y.toFinset)
    have hU : (U : Set V) = S := Set.coe_toFinset S
    have hP : (P : Set V) = B := Set.coe_toFinset B
    have hQ : (Q : Set V) = T := Set.coe_toFinset T
    rw [hF S B U P hU hP, hF S T U Q hU hQ, hF B T P Q hP hQ]
    dsimp only [s, e]
    have h := congrArg (fun v : ℕ => (v : ℚ)) hsumNat
    push_cast at h
    exact h
  rw [hmass] at hpadB hpadT
  exact ⟨hsum, combine k b t s e (F S B) (F S T) (F B T)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm hsum
    (by rw [show b + t - k/2 = k/2 - (k-m) by dsimp only [m]; ring]; exact hpadB)
    (by rw [show b + t - k/2 = k/2 - (k-m) by dsimp only [m]; ring]; exact hpadT) hfloor⟩
