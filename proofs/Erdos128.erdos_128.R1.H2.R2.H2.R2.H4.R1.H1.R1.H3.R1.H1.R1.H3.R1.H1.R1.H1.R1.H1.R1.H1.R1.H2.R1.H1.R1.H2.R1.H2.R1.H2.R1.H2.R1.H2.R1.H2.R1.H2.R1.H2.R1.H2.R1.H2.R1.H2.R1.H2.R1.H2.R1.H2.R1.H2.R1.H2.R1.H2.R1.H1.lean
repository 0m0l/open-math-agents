import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the cut from two neighborhoods using degree sums and a cap outside the first neighborhood. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ c i j k P Q dP DQ n size B Jset U E p q b t r0 ac fc s
    hij hik hjk iP iQ dPQ dPB dQB hb hpq capP capQ capOutside cut m w Z
  classical
  have other {h : Fin 3} (hi : h ≠ i) (hj : h ≠ j) : h = k := by
    by_contra hk
    have val_ne {r s : Fin 3} (hne : r ≠ s) : r.val ≠ s.val :=
      fun eq => hne (Fin.ext eq)
    have h₁ := val_ne hi
    have h₂ := val_ne hj
    have h₃ := val_ne hk
    have h₄ := val_ne hij
    have h₅ := val_ne hik
    have h₆ := val_ne hjk
    omega
  have otherU {z : V} (hz : z ∈ U \ Jset) : c z = k :=
    other (fun he => hz.1.2 (Or.inr he)) hz.2
  have iU0 : G.IsIndepSet (U ∩ Jset) :=
    fun _ ha _ hz _ haz => c.valid haz (ha.2.trans hz.2.symm)
  have iU1 : G.IsIndepSet (U \ Jset) :=
    fun _ ha _ hz _ haz => c.valid haz ((otherU ha).trans (otherU hz).symm)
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
  let W₀ := W ∩ F Jset
  let W₁ := W \ F Jset
  have dw : Disjoint W₀ W₁ := by
    exact Finset.disjoint_left.mpr fun z hz hz' =>
      (Finset.mem_sdiff.mp hz').2 (Finset.mem_inter.mp hz).2
  have uw : W₀ ∪ W₁ = W := by
    ext z
    by_cases hz : z ∈ F Jset <;> simp [W₀, W₁, hz]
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
  have hacut := pin T r dTW hr0 (by simpa only [r, sub_sub_cancel] using htpos)
    (by rw [hTcard, hrw]; ring)
  have hswap : pshift r*mshift r = pshift t*mshift t := by
    simp only [pshift, mshift, r, sub_sub_cancel]
    ac_rfl
  rw [hswap] at hacut
  rw [hTedges] at hacut
  have card0 : (W₀.card:ℚ) = ac := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, coeW, coeF]
  have card1 : (W₁.card:ℚ) = fc := by
    rw [← Set.ncard_coe_finset, Finset.coe_sdiff, coeW, coeF]
  have iB : G.IsIndepSet B := fun _ hz _ hz' _ h =>
    c.valid h (hz.trans hz'.symm)
  have lI : L I I = 0 := cross_zero G I (by
    change G.IsIndepSet (F B : Set V)
    rw [coeF]
    exact iB)
  have lPI : (L A I:ℚ) = E (P ∪ B) := by
    rw [lpair A I dAI lA lI]
    change ((G.induce ((F P : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = _
    rw [coeF, coeF]
  have lQI : (L C I:ℚ) = E (Q ∪ B) := by
    rw [lpair C I dCI lC lI]
    change ((G.induce ((F Q : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = _
    rw [coeF, coeF]
  have ld (J : Finset V) (D : ℚ) (h : ∀ z ∈ J, ((G.neighborSet z).ncard:ℚ) ≤ D) :
      (L J univ:ℚ) ≤ J.card*D := by
    dsimp only [L]
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _z ∈ J, D := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hN : ((univ : Finset V).filter (G.Adj z) : Set V) = G.neighborSet z := by
          ext y
          simp
        rw [← Set.ncard_coe_finset, hN]
        exact h z hz
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have ldP : (L A univ:ℚ) ≤ p*dP := by
    rw [← ha]
    exact ld A dP (fun z hz => capP z (by
      change z ∈ (F P : Set V) at hz
      rwa [coeF] at hz))
  have ldQ : (L C univ:ℚ) ≤ DQ := by
    change (L (F Q) univ:ℚ) ≤ DQ
    dsimp only [L]
    rw [Nat.cast_sum]
    convert capQ using 1
    apply Finset.sum_congr rfl
    intro z _
    have hN : ((univ : Finset V).filter (G.Adj z) : Set V) = G.neighborSet z := by
      ext y
      simp
    rw [← Set.ncard_coe_finset, hN]
  have outside : (L C (I ∪ W):ℚ) ≤ q*(size/2-p) := by
    rw [← hc]
    dsimp only [L]
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    have hzQ : z ∈ Q := by simpa only [C, F, Set.Finite.mem_toFinset] using hz
    have sub : ((I ∪ W).filter (G.Adj z) : Set V) ⊆ G.neighborSet z \ P := by
      intro y hy
      have hy' : y ∈ (I ∪ W).filter (G.Adj z) := hy
      obtain ⟨hIW, hadj⟩ := Finset.mem_filter.mp hy'
      refine ⟨hadj, fun hyP => ?_⟩
      have hyA : y ∈ A := by simpa only [A, F, Set.Finite.mem_toFinset] using hyP
      rcases Finset.mem_union.mp hIW with hyI | hyW
      · exact Finset.disjoint_left.mp dAI hyA hyI
      · exact (Finset.mem_sdiff.mp hyW).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ hyA))
    have hcard := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at hcard
    have hcast : ((I ∪ W).filter (G.Adj z)).card ≤ (G.neighborSet z \ P).ncard := hcard
    exact (Nat.cast_le.mpr hcast : (_:ℚ) ≤ _).trans (capOutside z hzQ)
  have hIW : Disjoint I W := disjoint_of_subset_left (Finset.subset_union_right (s₁ := A ∪ C)) dSW
  have hQpart : (L C univ:ℚ) = m + E (Q∪B) + (L C W:ℚ) := by
    rw [← un, luR C S W dSW, luR C (A ∪ C) I dACI, luR C A C dAC, lC, lcomm C A]
    push_cast
    rw [lm, lQI]
    ring
  have hOutsidePart : (L C (I ∪ W):ℚ) = E (Q∪B)+(L C W:ℚ) := by
    rw [luR C I W hIW, Nat.cast_add, lQI]
  have ldQ' : (L C univ:ℚ) ≤ Z := by
    apply le_min ldQ
    rw [hQpart]
    linarith only [outside, hOutsidePart]
  have hmy : m + E (Q∪B) ≤ Z := by
    rw [hQpart] at ldQ'
    have hn : (0:ℚ) ≤ L C W := Nat.cast_nonneg _
    linarith only [ldQ', hn]
  refine ⟨hmy, ?_⟩
  have hdTotal : (L T univ:ℚ) ≤ p*dP+Z := by
    change (L (A ∪ C) univ:ℚ) ≤ _
    rw [luL A C _ dAC, Nat.cast_add]
    linarith only [ldP, ldQ']
  have lpart : (L T univ:ℚ) = 2*m + E (P ∪ B)+E (Q ∪ B)+(L T W:ℚ) := by
    rw [← un, luR T S W dSW, luR T T I dACI, luL A C I dAC]
    push_cast
    rw [hTedges, lPI, lQI]
    ring
  have hcap : (L T W:ℚ) ≤ p*dP+Z-2*m-E (P ∪ B)-E (Q ∪ B) := by
    rw [lpart] at hdTotal
    linarith only [hdTotal]
  have hcut' : size^2 < 50*(m+r*((L T W:ℚ)+r*w)-w*ac*fc*(s r t*s t r)) := by
    rw [lww, Nat.cast_mul, Nat.cast_ofNat, ledge] at hacut
    dsimp only [pshift, mshift, A₀, F₀, a, f] at hacut
    rw [card0, card1] at hacut
    refine hacut.trans_le (le_of_eq ?_)
    change _ = 50*(m+r*((L T W:ℚ)+r*(E U))-E U*ac*fc*(s r t*s t r))
    dsimp only [s]
    rw [min_comm (r/max 1 fc), min_comm (t/max 1 fc)]
    ring
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hcap (r*w)) hr0.le
  linarith only [hcut', hmul]
