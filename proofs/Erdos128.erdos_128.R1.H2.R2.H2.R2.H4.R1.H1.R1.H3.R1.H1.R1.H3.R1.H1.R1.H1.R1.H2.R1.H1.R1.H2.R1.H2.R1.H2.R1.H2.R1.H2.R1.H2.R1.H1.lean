import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Prove the two-block cut and average the two balanced three-block cuts. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have weighted_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A C T : Finset V) (a r : ℚ) :
      let w := fun z => (if z ∈ A then 1 else 0) +
        (if z ∈ C then a else 0) + (if z ∈ T then r else 0)
      let F (X Y : Finset V) := ((∑ z ∈ X, #(Y.filter (G.Adj z)) : ℕ) : ℚ)
      (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
        F A A + F C C*a^2 + F T T*r^2 +
          2*(F A C*a + F A T*r + F C T*a*r) := by
    dsimp only
    simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term]
    rw [cross_comm G C A, cross_comm G T A, cross_comm G T C]
    ring
  constructor
  · intro V _ G _ B D s t k L f hi hd hs0 hs1 ht0 ht1 hm cut
    classical
    have hB : G.IsIndepSet (B.toFinset : Set V) := by simpa only [Set.coe_toFinset] using hi
    have hDB : Disjoint D.toFinset B.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd.symm
    let w (x : V) := (if x∈D.toFinset then s else 0)+(if x∈B.toFinset then t else 0)
    have hbox (x : V) : 0≤w x ∧ w x≤1 := by
      dsimp only [w]
      by_cases hx : x∈D.toFinset
      · have hn : x∉B.toFinset := fun hy => Finset.disjoint_left.mp hDB hx hy
        simpa [hx,hn] using And.intro hs0 hs1
      · by_cases hy : x∈B.toFinset
        · simpa [hx,hy] using And.intro ht0 ht1
        · simp [hx,hy]
    have hmass : (∑ x,w x)=s*D.ncard+t*B.ncard := by
      dsimp only [w]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      ring
    have hfloor : ((Fintype.card V/2 : ℕ):ℚ)≤k/2 := by
      have hn : 2*(Fintype.card V/2)≤Fintype.card V := by omega
      have hn' : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤k := by
        dsimp only [k]
        exact_mod_cast hn
      linarith only [hn']
    have h := cut w hbox (hfloor.trans (hmass ▸ hm))
    rw [weighted_pair G D.toFinset B.toFinset s t, cross_zero G B.toFinset hB] at h
    have hedge := (two_mul_induce_edgeSet_ncard G D.toFinset).symm
    rw [Set.coe_toFinset] at hedge
    have hedgeq : ((∑ x∈D.toFinset,#(D.toFinset.filter (G.Adj x)) : ℕ):ℚ)=2*L := by
      dsimp only [L]
      exact_mod_cast hedge
    rw [hedgeq] at h
    change k^2<25*(2*L*s^2+2*f*s*t+((0:ℕ):ℚ)*t^2) at h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    linear_combination h
  · intro V _ G _ B C T D k r q s l h hB hC hT hBC hBT hCT hpart hq hqr cut
    classical
    let f (X Y : Finset V) := ∑ x ∈ X, #(Y.filter (G.Adj x))
    let F (X Y : Finset V) : ℚ := f X Y
    let a := B.toFinset
    let p := C.toFinset
    let v := T.toFinset
    have hA : G.IsIndepSet (a:Set V) := by simpa [a] using hB
    have hP : G.IsIndepSet (p:Set V) := by simpa [p] using hC
    have hV : G.IsIndepSet (v:Set V) := by simpa [v] using hT
    have hap : Disjoint a p := by simpa [a,p,← Finset.disjoint_coe] using hBC
    have hav : Disjoint a v := by simpa [a,v,← Finset.disjoint_coe] using hBT
    have hpv : Disjoint p v := by simpa [p,v,← Finset.disjoint_coe] using hCT
    have hD : D.toFinset=p∪v := by
      ext x
      simp only [p,v,Finset.mem_union,Set.mem_toFinset,← Set.mem_union,hpart]
    have hr : 0<r := hq.trans_le hqr
    have hsz : (p.card:ℚ)+v.card=r := by
      have hc := Finset.card_union_of_disjoint hpv
      rw [← hD, ← Set.ncard_eq_toFinset_card'] at hc
      dsimp only [r]
      exact_mod_cast hc.symm
    have hsr : s*r=q := div_mul_cancel₀ q hr.ne'
    have hlr : l*r=p.card := by
      dsimp only [l,p]
      rw [div_mul_cancel₀ _ hr.ne', Set.ncard_eq_toFinset_card']
    have hs : 0≤ s := div_nonneg hq.le hr.le
    have hs1 : s≤1 := (div_le_one hr).mpr hqr
    have hv0 : 0≤(v.card:ℚ) := Nat.cast_nonneg _
    have hl : 0≤l := div_nonneg (Nat.cast_nonneg _) hr.le
    have hl1 : l≤1 := (div_le_one hr).mpr (by
      rw [Set.ncard_eq_toFinset_card']
      change (p.card:ℚ)≤r
      linarith only [hsz,hv0])
    let d := s*(1-s)
    have hd : 0≤d := mul_nonneg hs (sub_nonneg.mpr hs1)
    have hds : d≤ s := by dsimp only [d]; nlinarith only [sq_nonneg s]
    have hd1 : d≤1-s := by dsimp only [d]; nlinarith only [sq_nonneg (1-s)]
    have hdl : 0≤d*l := mul_nonneg hd hl
    have hdm : 0≤d*(1-l) := mul_nonneg hd (sub_nonneg.mpr hl1)
    have hdl' : d*l≤d := mul_le_of_le_one_right hd hl1
    have hdm' : d*(1-l)≤d := mul_le_of_le_one_right hd (by linarith only [hl])
    have hbal : (1-l)*(p.card:ℚ)=l*v.card := by
      linear_combination -hlr - l*hsz
    have hm : (a.card:ℚ)+s*p.card+s*v.card=k/2 := by
      have ha : (a.card:ℚ)+q=k/2 := by
        dsimp only [a,q]
        rw [← Set.ncard_eq_toFinset_card']
        ring
      linear_combination ha + hsr + s*hsz
    have hfloor : ((Fintype.card V/2:ℕ):ℚ)≤k/2 := by
      have hn : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ) ≤ Fintype.card V := by
        exact_mod_cast (show 2*(Fintype.card V/2) ≤ Fintype.card V by omega)
      dsimp only [k]
      linarith only [hn]
    have bound (b t : ℚ) (hb : 0≤b) (hb' : b≤1) (ht : 0≤t) (ht' : t≤1)
        (hmass : (a.card:ℚ)+b*p.card+t*v.card=k/2) :
        k^2<50*(F a p*b+F a v*t+F p v*b*t) := by
      let w (x : V) := (if x∈a then 1 else 0)+(if x∈p then b else 0)+(if x∈v then t else 0)
      have hbox (x : V) : 0≤w x∧w x≤1 := by
        by_cases hx : x∈a
        · simp [w,hx,Finset.disjoint_left.mp hap hx,Finset.disjoint_left.mp hav hx]
        · by_cases hy : x∈p
          · simp [w,hx,hy,Finset.disjoint_left.mp hpv hy,hb,hb']
          · by_cases hz : x∈v <;> simp [w,hx,hy,hz,ht,ht']
      have hwMass : (∑ x,w x)=k/2 := by
        simpa [w,Finset.sum_add_distrib,mul_comm] using hmass
      have hw := cut w hbox (hwMass ▸ hfloor)
      rw [weighted_three G a p v b t] at hw
      simp only [cross_zero G a hA,cross_zero G p hP,cross_zero G v hV,
        Nat.cast_zero,zero_mul,zero_add] at hw
      change k^2<25*(2*(F a p*b+F a v*t+F p v*b*t)) at hw
      linarith only [hw]
    have hplus := bound (s+d*(1-l)) (s-d*l) (by linarith only [hs,hdm])
      (by linarith only [hdm',hd1]) (by linarith only [hdl',hds])
      (by linarith only [hs1,hdl]) (by linear_combination hm + d*hbal)
    have hminus := bound (s-d*(1-l)) (s+d*l) (by linarith only [hdm',hds])
      (by linarith only [hs1,hdm]) (by linarith only [hs,hdl])
      (by linarith only [hdl',hd1]) (by linear_combination hm - d*hbal)
    have hcross : F a p+F a v=F D.toFinset B.toFinset := by
      dsimp only [F,f]
      rw [cross_comm G a p,cross_comm G a v,hD,Finset.sum_union hpv,Nat.cast_add]
    have hE : ((G.induce D).edgeSet.ncard:ℚ)=F p v := by
      have he := two_mul_induce_edgeSet_ncard G D.toFinset
      rw [Set.coe_toFinset] at he
      change 2*(G.induce D).edgeSet.ncard=f D.toFinset D.toFinset at he
      have addLeft (X : Finset V) : f (p∪v) X=f p X+f v X := Finset.sum_union hpv
      have flip (X Y : Finset V) : f X Y=f Y X := cross_comm G X Y
      rw [hD,addLeft,flip p (p∪v),flip v (p∪v),addLeft,addLeft,
        flip v p] at he
      have hpp : f p p=0 := cross_zero G p hP
      have hvv : f v v=0 := cross_zero G v hV
      rw [hpp,hvv] at he
      have : (G.induce D).edgeSet.ncard=f p v := by omega
      exact congrArg (fun e : ℕ => (e:ℚ)) this
    have havg : k^2<50*s*((s-h)*((G.induce D).edgeSet.ncard:ℚ)+F D.toFinset B.toFinset) := by
      rw [hE,← hcross]
      dsimp only [d,h] at hplus hminus ⊢
      linarith only [hplus,hminus]
    have hfinal := mul_lt_mul_of_pos_right havg hr
    change k^2*r<50*q*((s-h)*(G.induce D).edgeSet.ncard+F D.toFinset B.toFinset)
    linear_combination hfinal + 50*((s-h)*(G.induce D).edgeSet.ncard+F D.toFinset B.toFinset)*hsr
