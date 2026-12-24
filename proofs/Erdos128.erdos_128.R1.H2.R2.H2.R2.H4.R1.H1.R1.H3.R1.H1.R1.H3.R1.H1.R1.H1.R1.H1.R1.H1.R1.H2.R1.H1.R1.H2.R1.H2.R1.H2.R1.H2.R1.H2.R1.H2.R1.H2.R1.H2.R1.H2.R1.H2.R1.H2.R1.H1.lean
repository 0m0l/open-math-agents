import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Average the two shifts separately for each pinned block. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P Q B J n E p q b t U ac fc Ac Fc m x y iP iQ iB iU0 iU1 dPQ dPB dQB hb hpq cut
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
  have htpos : 0 < t := div_pos (sub_pos.mpr hb) (hw ▸ hwpos)
  have hrw : r * W.card = (n:ℚ)/2-(p+q) := by
    dsimp only [r]
    rw [sub_mul, one_mul, htw, hw]
    ring
  let W₀ := W ∩ F J
  let W₁ := W \ F J
  have dw : Disjoint W₀ W₁ := by
    exact Finset.disjoint_left.mpr fun z hz hz' =>
      (Finset.mem_sdiff.mp hz').2 (Finset.mem_inter.mp hz).2
  have uw : W₀ ∪ W₁ = W := by
    ext z
    by_cases hz : z ∈ F J <;> simp [W₀, W₁, hz]
  have coeW : (W : Set V) = U := by
    simp only [W, S, A, C, I, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_union, coeF]
    rfl
  have l₀ : L W₀ W₀ = 0 := cross_zero G W₀ (by
    simpa only [W₀, Finset.coe_inter, coeW, coeF] using iU0)
  have l₁ : L W₁ W₁ = 0 := cross_zero G W₁ (by
    simpa only [W₁, Finset.coe_sdiff, coeW, coeF] using iU1)
  have ledge : (L W₀ W₁ : ℚ) = E U := by
    rw [lpair W₀ W₁ dw l₀ l₁, ← Finset.coe_union, uw, coeW]
  have lww : L W W = 2 * L W₀ W₁ := by
    rw [← uw, luL _ _ _ dw, luR _ _ _ dw, luR _ _ _ dw, l₀, l₁, lcomm W₁ W₀]
    omega
  let a : ℚ := W₁.card
  let f : ℚ := W₀.card
  let A₀ := max 1 a
  let F₀ := max 1 f
  have hA : 0 < A₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < F₀ := zero_lt_one.trans_le (le_max_left _ _)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  let pshift (s : ℚ) := min ((1-s)/A₀) (s/F₀)
  let mshift (s : ℚ) := min (s/A₀) ((1-s)/F₀)
  have pin (H : Finset V) (s : ℚ) (hd : Disjoint H W) (hlo : 0 < s) (hhi : 0 < 1-s)
      (hfill : (H.card:ℚ)+s*W.card = n/2) :
      (n:ℚ)^2 < 25*((L H H:ℚ)+2*(L H W:ℚ)*s+(L W W:ℚ)*s^2-
        2*(L W₀ W₁:ℚ)*a*f*(pshift s*mshift s)) := by
    have wd0 : Disjoint H W₀ := hd.mono_right (by rw [← uw]; exact Finset.subset_union_left)
    have wd1 : Disjoint H W₁ := hd.mono_right (by rw [← uw]; exact Finset.subset_union_right)
    have massW : (W.card:ℚ) = W₀.card + W₁.card := by
      exact_mod_cast (uw ▸ Finset.card_union_of_disjoint dw)
    have sumcut (α β : ℚ) (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
        (hm : α*W₀.card+β*W₁.card=s*W.card) :
        (n:ℚ)^2 < 25*((L H H:ℚ)+2*(L H W₀:ℚ)*α+2*(L H W₁:ℚ)*β+
            2*(L W₀ W₁:ℚ)*α*β) := by
      let w : V → ℚ := fun z =>
        (if z ∈ H then 1 else 0) + (if z ∈ W₀ then α else 0) + (if z ∈ W₁ then β else 0)
      have hbox (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
        by_cases hz : z ∈ H
        · simp [w, hz, Finset.disjoint_left.mp wd0 hz, Finset.disjoint_left.mp wd1 hz]
        by_cases hz₀ : z ∈ W₀
        · simp [w, hz, hz₀, Finset.disjoint_left.mp dw hz₀, ha0, ha1]
        by_cases hz₁ : z ∈ W₁ <;> simp [w, hz, hz₀, hz₁, hb0, hb1]
      have hmass : ∑ z, w z = (n:ℚ)/2 := by
        simp only [w, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [mul_one, mul_comm (W₀.card:ℚ) α, mul_comm (W₁.card:ℚ) β, add_assoc, hm, hfill]
      have hcut := cut w hbox (hmass ▸ hhalf)
      dsimp only [w] at hcut
      simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term] at hcut
      change (n:ℚ)^2 < _ at hcut
      simp only [← show ∀ X Y, L X Y = ∑ z ∈ X, #(Y.filter (G.Adj z)) from fun _ _ => rfl,
        lcomm W₀ H, lcomm W₁ H, lcomm W₁ W₀, l₀, l₁, Nat.cast_zero,
        zero_mul, mul_one, add_zero] at hcut
      linarith only [hcut]
    have hmass (k : ℚ) : (s+k*a)*W₀.card+(s-k*f)*W₁.card=s*W.card := by
      rw [massW]
      calc
        _ = s*((W₀.card:ℚ)+W₁.card)+k*(a*W₀.card-f*W₁.card) := by ring
        _ = _ := by dsimp only [a,f]; ring
    let P₀ := pshift s
    let M₀ := mshift s
    have hp0 : 0 < P₀ := lt_min (div_pos hhi hA) (div_pos hlo hF)
    have hm0 : 0 < M₀ := lt_min (div_pos hlo hA) (div_pos hhi hF)
    have cap (k z Z u : ℚ) (hk : 0 ≤ k) (hz : z ≤ Z) (hZ : 0 < Z)
        (h : k ≤ u/Z) : k*z ≤ u :=
      (mul_le_mul_of_nonneg_left hz hk).trans ((le_div_iff₀ hZ).mp h)
    have hpA : P₀*a ≤ 1-s := cap _ _ _ _ hp0.le (le_max_right _ _) hA (min_le_left _ _)
    have hpF : P₀*f ≤ s := cap _ _ _ _ hp0.le (le_max_right _ _) hF (min_le_right _ _)
    have hmA : M₀*a ≤ s := cap _ _ _ _ hm0.le (le_max_right _ _) hA (min_le_left _ _)
    have hmF : M₀*f ≤ 1-s := cap _ _ _ _ hm0.le (le_max_right _ _) hF (min_le_right _ _)
    have hpa := mul_nonneg hp0.le ha0
    have hpf := mul_nonneg hp0.le hf0
    have hma := mul_nonneg hm0.le ha0
    have hmf := mul_nonneg hm0.le hf0
    have plus := sumcut (s+P₀*a) (s-P₀*f)
      (by linarith) (by linarith) (by linarith) (by linarith) (hmass P₀)
    have minus := sumcut (s-M₀*a) (s+M₀*f)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by convert hmass (-M₀) using 2 <;> ring)
    have hcross : (L H W:ℚ) = (L H W₀:ℚ)+(L H W₁:ℚ) := by
      rw [← uw, luR _ _ _ dw, Nat.cast_add]
    have havg := add_lt_add (mul_lt_mul_of_pos_left plus hm0) (mul_lt_mul_of_pos_left minus hp0)
    rw [← add_mul] at havg
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ M₀+P₀ from by positivity)
    refine havg.trans_le (le_of_eq ?_)
    rw [hcross, lww, Nat.cast_mul, Nat.cast_ofNat]
    change _ = (M₀+P₀)* (25*((L H H:ℚ)+2*((L H W₀:ℚ)+(L H W₁:ℚ))*s+
      (2*(L W₀ W₁:ℚ))*s^2-2*(L W₀ W₁:ℚ)*a*f*(P₀*M₀)))
    ring
  have hbcut := pin I t dIW htpos hr0 (by rw [hi, htw]; ring)
  have hacut := pin T r dTW hr0 (by simpa only [r, sub_sub_cancel] using htpos)
    (by rw [hTcard, hrw]; ring)
  have hswap : pshift r*mshift r = pshift t*mshift t := by
    simp only [pshift, mshift, r, sub_sub_cancel]
    ac_rfl
  rw [hswap] at hacut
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
  have hUedge : (L W W:ℚ) = 2*E U := by
    rw [lww, Nat.cast_mul, Nat.cast_ofNat, ledge]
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
  rw [hUedge, hBU, ledge] at hbcut
  rw [hUedge, hTU, ledge] at hacut
  have haU : (W₀.card:ℚ) = ac := by
    dsimp only [ac]
    rw [← Set.ncard_coe_finset W₀]
    simp only [W₀, Finset.coe_inter, coeW, coeF]
  have hfU : (W₁.card:ℚ) = fc := by
    dsimp only [fc]
    rw [← Set.ncard_coe_finset W₁]
    simp only [W₁, Finset.coe_sdiff, coeW, coeF]
  dsimp only [pshift, mshift, A₀, F₀, a, f] at hbcut hacut
  rw [haU, hfU] at hbcut hacut
  dsimp only
  by_cases hb : t*(E (B ∪ U)-r*E U) ≤
      m+r*((G.edgeSet.ncard:ℚ)-m-x-y-E (B ∪ U)+r*E U)
  · rw [min_eq_left hb]
    refine hbcut.trans_le (le_of_eq ?_)
    dsimp only [r, Ac, Fc]
    rw [min_comm ((1-t)/max 1 fc), min_comm (t/max 1 fc)]
    ring
  · rw [min_eq_right (le_of_not_ge hb)]
    refine hacut.trans_le (le_of_eq ?_)
    dsimp only [r, Ac, Fc]
    rw [min_comm ((1-t)/max 1 fc), min_comm (t/max 1 fc)]
    ring
