import OMAReductions.R_oeis_a094087_R1_H1_R1

-- Credit: @billylubanski with Codex. Parent reductions by @Hiphex.
/-!
An interruption budget for A094087. Reuses our 11 by 11 mask proof
from receipt 128161. The new argument counts actual uncovered horizontal
positions and charges their compulsory vertical neighbors on BOTH axes.

Write b for the deviation of a row size from r and e for its excess
above r+1. Its score is 5-b for nonpositive b, zero otherwise, less
three times the sum of adjacent e's. Only rows of size r can profit.
The two scores below double the profit on perfect and imperfect rows
respectively, both retaining every negative interruption cost.
Even in the presence of arbitrarily many deficient rows, a counterexample
forces a net score of at least 2r+29 on one axis in one family.
-/

namespace OMA.TorusEleven
open Finset OMA.S_oeis_a094087

private abbrev W := BitVec 11
private def shadow (x : W) := x ||| x.rotateLeft 1 ||| x.rotateRight 1
private def hit (x y z : W) := (x ||| shadow y ||| z) == 2047
private def miss (y z : W) := ~~~(shadow y ||| z)
private def count (x : W) := x.cpop.toNat
private def two : List W := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768,1025,1026,1028,1032,1040,1056,1088,1152,1280,1536]
private def pairs := two.flatMap fun a => (two.filter fun b =>
    count (miss a b) == 3 && count (miss b a) == 3).map (fun b => (a,b))
private def left (p : W × W) := miss p.1 p.2
private def right (p : W × W) := miss p.2 p.1
private def edge (p q : W × W) :=
  right p == left q && hit p.2 (right p) q.1
private def links := pairs.flatMap fun p => (pairs.filter (edge p)).map (fun q => (p,q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem all2 : ((List.range 2048).all fun i =>
    count (BitVec.ofNat 11 i) != 2 || two.contains (BitVec.ofNat 11 i)) = true := by
  decide +kernel

private theorem inTwo (x : W) (h : count x = 2) : x ∈ two := by
  have he := List.all_eq_true.mp all2 x.toNat (List.mem_range.mpr x.isLt)
  simpa [h] using he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem need3 :
    (two.all fun a => two.all fun b => decide (3 ≤ count (miss a b))) = true := by
  decide +kernel

private theorem mass (x : W) : count x = ∑ i ∈ range 11, (x.getLsbD i).toNat := by
  rw [count,BitVec.toNat_cpop]
  suffices h : ∀ n : ℕ, x.cpopNatRec n 0 = ∑ i ∈ range n, (x.getLsbD i).toNat from h 11
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq,ih,zero_add]

private theorem allBit (i : ℕ) (hi : i < 11) : (2047 : W)[i] = true := by
  rw [← BitVec.getLsbD_eq_getElem]
  interval_cases i <;> decide

private theorem exactFill (x y z : W) (hx : count x = 3) (hy : y ∈ two) (hz : z ∈ two)
    (h : hit x y z) : x = miss y z := by
  have hm : 3 ≤ count (miss y z) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp need3 y hy) z hz)
  have he : x ||| shadow y ||| z = (2047:W) := eq_of_beq h
  have hb (i : ℕ) (hi : i < 11) : (miss y z)[i] = true → x[i] = true := by
    have hs := congrArg (fun a : W => a[i]) he
    simp only [BitVec.getElem_or,allBit] at hs
    simp only [miss,BitVec.getElem_not,BitVec.getElem_or]
    cases ha : x[i] <;> cases hy : (shadow y)[i] <;> cases hz : z[i] <;> simp_all
  have hle (i : ℕ) (hi : i ∈ range 11) :
      ((miss y z).getLsbD i).toNat ≤ (x.getLsbD i).toNat := by
    rw [BitVec.getLsbD_eq_getElem (mem_range.mp hi),BitVec.getLsbD_eq_getElem (mem_range.mp hi)]
    have := hb i (mem_range.mp hi)
    cases ha : (miss y z)[i]'(mem_range.mp hi)
    · exact Nat.zero_le _
    · rw [this ha]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_contra hne
  have hlt : ((miss y z).getLsbD i).toNat < (x.getLsbD i).toNat := by
    rw [BitVec.getLsbD_eq_getElem hi,BitVec.getLsbD_eq_getElem hi]
    have := hb i hi
    cases ha : (miss y z)[i] <;> cases hx : x[i] <;> simp_all
  rw [mass] at hm hx
  have hh := sum_lt_sum hle ⟨i,mem_range.mpr hi,hlt⟩
  omega

private theorem block (x y z t : W) (hx : count x = 3) (hy : count y = 2)
    (hz : count z = 2) (ht : count t = 3) (h1 : hit x y z) (h2 : hit y z t) :
    (y,z) ∈ pairs ∧ left (y,z) = x ∧ right (y,z) = t := by
  have ay := inTwo _ hy
  have az := inTwo _ hz
  have X := exactFill _ _ _ hx ay az h1
  have T := exactFill _ _ _ ht az ay (by simpa [hit, show t ||| shadow z ||| y = y ||| shadow z ||| t by ac_rfl] using h2)
  refine ⟨List.mem_flatMap.mpr ⟨y,ay,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨az,?_⟩,rfl⟩⟩,X.symm,T.symm⟩
  simp [← X,← T,hx,ht]

private abbrev Z := ZMod 11
private def mask (D : Finset (Z × Z)) (i : Z) : W :=
  let c (j : Z) := decide ((i,j) ∈ D)
  BitVec.ofBoolListLE [c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8,c 9,c 10]

private theorem maskCard (D : Finset (Z × Z)) (i : Z) :
    count (mask D i) = (D.filter fun d => d.1 = i).card := by
  have he : (D.filter fun d => d.1 = i).card = #{j : Z | (i,j) ∈ D} := by
    apply card_bij (fun d _ => d.2)
    · intro d hd
      obtain ⟨h,e⟩ := mem_filter.mp hd
      rw [mem_filter,← e,Prod.mk.eta]
      exact ⟨mem_univ _,h⟩
    · intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
    · intro j hj
      exact ⟨(i,j),mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩,rfl⟩
  let xs : List Z := [0,1,2,3,4,5,6,7,8,9,10]
  rw [he,card_filter, show (univ : Finset Z) = xs.toFinset by decide,
    List.sum_toFinset _ (by decide : xs.Nodup)]
  have hv (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases h : p <;> simp [h]
  simp only [count,mask,BitVec.ofBoolListLE,BitVec.toNat_cpop_concat,xs,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hv]
  rfl

private theorem maskHit (D : Finset (Z × Z)) (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i : Z) :
    hit (mask D (i-1)) (mask D i) (mask D (i+1)) = true := by
  have bit (r : Z) (j : ℕ) (hj : j < 11) :
      (mask D r)[j] = decide ((r,(j:Z)) ∈ D) := by
    rw [← BitVec.getLsbD_eq_getElem]
    simp only [mask,BitVec.getLsbD_ofBoolListLE]
    interval_cases j <;> rfl
  have leftBit (j : ℕ) (hj : j < 11) :
      ((mask D i).rotateLeft 1)[j] = decide ((i,(j:Z)-1) ∈ D) := by
    rw [BitVec.getElem_rotateLeft]
    interval_cases j <;> simp only [Nat.reduceMod,Nat.reduceSub,Nat.reduceAdd,Nat.reduceLT,
      ↓reduceDIte,bit] <;> rfl
  have rightBit (j : ℕ) (hj : j < 11) :
      ((mask D i).rotateRight 1)[j] = decide ((i,(j:Z)+1) ∈ D) := by
    rw [BitVec.getElem_rotateRight]
    interval_cases j <;> simp only [Nat.reduceMod,Nat.reduceSub,Nat.reduceAdd,Nat.reduceLT,
      ↓reduceDIte,bit] <;> rfl
  unfold hit
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [shadow,BitVec.getElem_or,bit,leftBit,rightBit,allBit,Bool.or_eq_true,
    decide_eq_true_eq]
  obtain ⟨⟨x,y⟩,hd,hv⟩ := hD (i,j)
  simp only [Adj,Prod.mk.injEq] at hv
  rcases hv with ⟨rfl,rfl⟩ | (⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> tauto

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem impossible :
    (links.all fun e => links.all fun f => e.2 != f.1 ||
       two.all fun x => !(hit f.2.2 (right f.2) x &&
         hit (right f.2) x (left e.1) && hit x (left e.1) e.1.1)) = true := by
  decide +kernel

private theorem link (p q : W × W) (hp : p ∈ pairs) (hq : q ∈ pairs)
    (h : right p = left q) (hc : hit p.2 (right p) q.1) :
    (p,q) ∈ links := by
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,
    List.mem_filter.mpr ⟨hq,by simp only [edge,hc,Bool.and_true,beq_iff_eq]; exact h⟩,rfl⟩⟩

private theorem forbid (x : Z → W)
    (hc : ∀ i : Z, hit (x (i-1)) (x i) (x (i+1)))
    (h0 : count (x 0) = 2) (h1 : count (x 1) = 3) (h2 : count (x 2) = 2)
    (h3 : count (x 3) = 2) (h4 : count (x 4) = 3) (h5 : count (x 5) = 2)
    (h6 : count (x 6) = 2) (h7 : count (x 7) = 3) (h8 : count (x 8) = 2)
    (h9 : count (x 9) = 2) (h10 : count (x 10) = 3) : False := by
  obtain ⟨hp,hpl,hpr⟩ := block _ _ _ _ h1 h2 h3 h4 (hc 2) (hc 3)
  obtain ⟨hq,hql,hqr⟩ := block _ _ _ _ h4 h5 h6 h7 (hc 5) (hc 6)
  obtain ⟨hr,hrl,hrr⟩ := block _ _ _ _ h7 h8 h9 h10 (hc 8) (hc 9)
  have e := link _ _ hp hq (hpr.trans hql.symm) (by rw [hpr]; exact hc 4)
  have f := link _ _ hq hr (hqr.trans hrl.symm) (by rw [hqr]; exact hc 7)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp impossible _ e) _ f
  simp only [bne_self_eq_false,Bool.false_or] at hh
  have hb := List.all_eq_true.mp hh _ (inTwo _ h0)
  rw [hrr,hpl] at hb
  have hc10 : hit (x 9) (x 10) (x 0) := hc 10
  have hc0 : hit (x 10) (x 0) (x 1) := hc 0
  have hc1 : hit (x 0) (x 1) (x 2) := hc 1
  simp [hc10,hc0,hc1] at hb

private theorem cyclicSum (a b c : Z → ℤ) :
    ∑ i, (a (i-1) + b i + c (i+1)) = (∑ i, a i) + (∑ i, b i) + ∑ i, c i := by
  let e : Z ≃ Z := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  change ∑ i, (a (e.symm i) + b i + c (e i)) = _
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e.symm a, Equiv.sum_comp e c]

private theorem localSlack (x y z : ℤ) (h : 1 ≤ x+3*y+z) :
    let w := max (3*x-1) 0 + 2 * min (3*y-1) 0 + max (3*z-1) 0
    0 ≤ w ∧ (2 ≤ x ∨ 2 ≤ z → 2 ≤ w) := by
  dsimp
  omega

private theorem profile (b : Z → ℤ) (hb : ∀ i, 1 ≤ b (i-1) + 3*b i + b (i+1))
    (ht : ∑ i, b i ≤ 4) :
    ∃ j : Z, ∀ i : Z, b (i-1) + b i + b (i+1) = if i = j then 2 else 1 := by
  let v (i : Z) := max (3*b i-1) 0
  let u (i : Z) := 2 * min (3*b i-1) 0
  let w (i : Z) := v (i-1) + u i + v (i+1)
  have hw : ∑ i, w i ≤ 2 := by
    unfold w
    rw [cyclicSum]
    have he : ∑ i, (v i + u i + v i) = 6 * ∑ i, b i - 22 := by
      have hh (i : Z) : v i + u i + v i = 6 * b i - 2 := by dsimp [u,v]; omega
      simp only [hh,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      norm_num
    rw [sum_add_distrib,sum_add_distrib] at he
    omega
  have hlow (i : Z) : 0 ≤ w i := (localSlack _ _ _ (hb i)).1
  have hb1 (i : Z) : b i ≤ 1 := by
    by_contra! h
    have hl : 2 ≤ w (i-1) := (localSlack _ _ _ (hb (i-1))).2 (Or.inr (by simpa using (show 2 ≤ b i by omega)))
    have hr : 2 ≤ w (i+1) := (localSlack _ _ _ (hb (i+1))).2 (Or.inl (by simpa using (show 2 ≤ b i by omega)))
    have he : i-1 ≠ i+1 := (by decide : ∀ i : Z, i-1 ≠ i+1) i
    have hs : ∑ j ∈ ({i-1,i+1} : Finset Z), w j ≤ ∑ j, w j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hlow j
    rw [sum_pair he] at hs
    omega
  have hb0 (i : Z) : 0 ≤ b i := by
    have := hb i
    have := hb1 (i-1)
    have := hb1 (i+1)
    omega
  let t (i : Z) := b (i-1) + b i + b (i+1)
  have ht1 (i : Z) : 1 ≤ t i := by
    unfold t
    have := hb i
    have := hb0 (i-1)
    have := hb0 (i+1)
    omega
  have ht2 : ∑ i, t i = 3 * ∑ i, b i := by unfold t; rw [cyclicSum]; ring
  have hex : ∃ j, 2 ≤ t j := by
    by_contra! hn
    have hh : ∑ i, t i = ∑ _i : Z, (1:ℤ) := sum_congr rfl fun i _ => by
      have := hn i
      have := ht1 i
      omega
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
    omega
  obtain ⟨j,hj⟩ := hex
  refine ⟨j,?_⟩
  have h1 (i : Z) : (if i = j then 2 else 1) ≤ t i := by split <;> first | subst i; exact hj | exact ht1 i
  have h2 : ∑ i : Z, (if i = j then 2 else (1:ℤ)) = 12 := by
    have he (i : Z) : (if i = j then 2 else (1:ℤ)) = 1 + if i = j then 1 else 0 := by split <;> norm_num
    rw [sum_congr rfl fun i _ => he i,sum_add_distrib]
    simp [ZMod.card]
  intro i
  by_contra hne
  have hh := sum_lt_sum (s := (univ : Finset Z)) (fun i _ => h1 i)
    ⟨i,mem_univ _,lt_of_le_of_ne (h1 i) (Ne.symm hne)⟩
  omega
end OMA.TorusEleven

open OMA.TorusEleven OMA.S_oeis_a094087 Finset

set_option maxHeartbeats 1000000 in
private theorem elevenBound :
    ∀ D : Finset (ZMod 11 × ZMod 11), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) → 27 ≤ D.card := by
  intro D hD
  by_contra! hbad
  let b (i : Z) := ((D.filter fun d => d.1 = i).card : ℤ) - 2
  have hb (i : Z) : 1 ≤ b (i-1) + 3*b i + b (i+1) := by
    have h := A094087Rows.card_le_three_rows D hD i
    dsimp [b] at *
    omega
  have ht : ∑ i, b i ≤ 4 := by
    have hcard : D.card = ∑ i : Z, (D.filter fun d => d.1 = i).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)
    simp only [b, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Nat.cast_sum, ← hcard]
    omega
  obtain ⟨j,hj⟩ := profile b hb ht
  let x (i : Z) := mask D (j+i)
  have hitRows (i : Z) : hit (x (i-1)) (x i) (x (i+1)) := by
    dsimp [x]
    rw [← add_sub_assoc,← add_assoc]
    exact maskHit D hD _
  let c (i : Z) := count (x i)
  have tri (i : Z) : c (i-1) + c i + c (i+1) = if i = 0 then 8 else 7 := by
    have hr := hj (j+i)
    have hv (k : Z) : b (j+k) = (c k : ℤ) - 2 := by
      unfold b c x
      rw [maskCard]
    rw [add_sub_assoc j i 1,add_assoc j i 1,hv,hv,hv] at hr
    simp only [add_eq_left] at hr
    split_ifs at * <;> omega
  have t0 : c 10 + c 0 + c 1 = 8 := tri 0
  have t1 : c 0 + c 1 + c 2 = 7 := tri 1
  have t2 : c 1 + c 2 + c 3 = 7 := tri 2
  have t3 : c 2 + c 3 + c 4 = 7 := tri 3
  have t4 : c 3 + c 4 + c 5 = 7 := tri 4
  have t5 : c 4 + c 5 + c 6 = 7 := tri 5
  have t6 : c 5 + c 6 + c 7 = 7 := tri 6
  have t7 : c 6 + c 7 + c 8 = 7 := tri 7
  have t8 : c 7 + c 8 + c 9 = 7 := tri 8
  have t9 : c 8 + c 9 + c 10 = 7 := tri 9
  have t10 : c 9 + c 10 + c 0 = 7 := tri 10
  apply forbid x hitRows
  · change c 0 = 2; omega
  · change c 1 = 3; omega
  · change c 2 = 2; omega
  · change c 3 = 2; omega
  · change c 4 = 3; omega
  · change c 5 = 2; omega
  · change c 6 = 2; omega
  · change c 7 = 3; omega
  · change c 8 = 2; omega
  · change c 9 = 2; omega
  · change c 10 = 3; omega

namespace BreakCost
open Finset

private def sh {m : ℕ} [NeZero m] (S : Finset (ZMod m)) : Finset (ZMod m) :=
  univ.filter fun j => j ∈ S ∨ j - 1 ∈ S ∨ j + 1 ∈ S

private def row {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m)) (i : ZMod m) :=
  univ.filter fun j => (i,j) ∈ D

private theorem axis_count {m : ℕ} [NeZero m] (S : Finset (ZMod m)) :
    (∑ j : ZMod m, if j ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [← sum_filter]
  simp

theorem row_sum {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m)) :
    (∑ i, ((row D i).card : ℤ)) = D.card := by
  calc
    _ = ∑ i : ZMod m, ∑ j : ZMod m, if (i,j) ∈ D then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [row]
    _ = ∑ p : ZMod m × ZMod m, if p ∈ D then (1 : ℤ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = _ := by rw [← sum_filter]; simp

theorem axes {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m))
    (h : ∀ i j, j ∈ sh (row D i) ∨ i ∈ sh (row (D.image Prod.swap) j)) :
    (m:ℤ)^2 + D.card ≤ (∑ i, ((sh (row D i)).card : ℤ)) +
      ∑ i, ((sh (row (D.image Prod.swap) i)).card : ℤ) := by
  have cell (i j : ZMod m) :
      1 + (if j ∈ row D i then (1 : ℤ) else 0) ≤
        (if j ∈ sh (row D i) then (1 : ℤ) else 0) +
        (if i ∈ sh (row (D.image Prod.swap) j) then (1 : ℤ) else 0) := by
    by_cases hj : j ∈ row D i
    · have ha : j ∈ sh (row D i) := mem_filter.mpr ⟨mem_univ _, Or.inl hj⟩
      have hb : i ∈ sh (row (D.image Prod.swap) j) := by
        have hij : (i,j) ∈ D := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mpr
          ⟨mem_univ _, mem_image.mpr ⟨(i,j), hij, rfl⟩⟩)⟩
      simp [hj, ha, hb]
    · rw [if_neg hj]
      rcases h i j with hi | hi
      · rw [if_pos hi]; split <;> decide
      · rw [if_pos hi]; split <;> decide
  have H := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cell i j
  simp only [sum_add_distrib, axis_count, row_sum] at H
  rw [sum_comm (f := fun i j => if i ∈ sh (row (D.image Prod.swap) j) then (1 : ℤ) else 0)] at H
  simpa [axis_count, ZMod.card, sq] using H


variable {m : ℕ} [NeZero m]

private def mark (S : Finset (ZMod m)) (j : ZMod m) : ℤ := if j ∈ S then 1 else 0
private def tri (S : Finset (ZMod m)) (j : ZMod m) : ℤ :=
  mark S j + mark S (j-1) + mark S (j+1)

private theorem sumMark (S : Finset (ZMod m)) : ∑ j, mark S j = (S.card : ℤ) := by
  simp [mark]

private theorem sumTri (S : Finset (ZMod m)) : ∑ j, tri S j = 3 * (S.card : ℤ) := by
  let e : ZMod m ≃ ZMod m := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  change (∑ j, (mark S j + mark S (e.symm j) + mark S (e j))) = _
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e.symm, Equiv.sum_comp e, sumMark]
  ring

private theorem shPoint (B : Finset (ZMod m)) (j : ZMod m) :
    mark (sh B) j ≤ tri B j := by
  simp only [tri, mark, sh, mem_filter, mem_univ, true_and]
  split_ifs <;> first | omega | tauto

theorem sh_le (B : Finset (ZMod m)) : (sh B).card ≤ 3 * B.card := by
  have hh := sum_le_sum (s := univ) (fun j _ => shPoint B j)
  rw [sumMark, sumTri] at hh
  exact_mod_cast hh

private theorem holePoint (L B R U : Finset (ZMod m))
    (hU : ∀ j, j ∈ U ↔ j ∉ sh B)
    (cover : ∀ j, j ∈ sh B ∨ j ∈ L ∨ j ∈ R) (j : ZMod m) :
    tri U j - 1 - mark U j + mark B j ≤
    (tri L j - mark (sh L) j) + (tri R j - mark (sh R) j) := by
  have vert (x : ZMod m) : mark U x ≤ mark L x + mark R x := by
    have hx := cover x
    simp only [mark, hU]
    split_ifs <;> first | omega | tauto
  have hu : tri U j ≤ tri L j + tri R j := by
    have hu1 := vert j
    have hu2 := vert (j-1)
    have hu3 := vert (j+1)
    unfold tri
    omega
  have hL := shPoint L j
  have hR := shPoint R j
  by_cases hj : j ∈ U
  · have nb : j ∉ B := by
      have hx := (hU j).mp hj
      simp [sh] at hx
      exact hx.1
    have l : mark (sh L) j ≤ 1 := by unfold mark; split <;> omega
    have r : mark (sh R) j ≤ 1 := by unfold mark; split <;> omega
    rw [show mark U j = 1 by simp [mark, hj], show mark B j = 0 by simp [mark, nb]]
    omega
  · have h0 : tri U j - 1 - mark U j + mark B j ≤ 0 := by
      have hs : j ∈ sh B := by simpa only [hU, not_not] using hj
      have ha : j-1 ∈ U → j-1 ∉ B ∧ j ∉ B := by
        intro h
        have h' := (hU _).mp h
        simp [sh] at h'
        exact ⟨h'.1,h'.2.2⟩
      have hb : j+1 ∈ U → j+1 ∉ B ∧ j ∉ B := by
        intro h
        have h' := (hU _).mp h
        simp [sh] at h'
        exact ⟨h'.1,h'.2.1⟩
      simp only [sh, mem_filter, mem_univ, true_and] at hs
      simp only [tri, mark, if_neg hj]
      split_ifs <;> first | omega | tauto
    omega

theorem holes (L B R : Finset (ZMod m)) (cover : ∀ j, j ∈ sh B ∨ j ∈ L ∨ j ∈ R) :
    (m : ℤ) - 5 * B.card ≤ (3 * (L.card : ℤ) - (sh L).card) +
      (3 * (R.card : ℤ) - (sh R).card) := by
  let U := univ \ sh B
  have hU (j : ZMod m) : j ∈ U ↔ j ∉ sh B := by simp [U]
  have hcard : U.card + (sh B).card = m := by
    rw [show U.card + (sh B).card = (univ : Finset (ZMod m)).card from
      card_sdiff_add_card_eq_card (subset_univ (sh B)), card_univ, ZMod.card]
  have hs := sum_le_sum (s := univ) (fun j _ => holePoint L B R U hU cover j)
  simp only [sum_add_distrib, sum_sub_distrib, sumTri, sumMark, sum_const,
    nsmul_eq_mul, mul_one, card_univ, ZMod.card] at hs
  have hb := sh_le B
  omega


open OMA.S_oeis_a094087
private theorem row_card (D : Finset (ZMod m × ZMod m)) (i : ZMod m) :
    (row D i).card = (D.filter fun d => d.1 = i).card := by
  have he : (row D i).image (fun j => (i,j)) = D.filter (fun d => d.1 = i) := by
    ext ⟨x,y⟩
    simp only [row, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j,h, rfl, rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨y,h,rfl,rfl⟩
  rw [← he, card_image_of_injective _ (by
    intro x y e
    exact congrArg Prod.snd e)]

private theorem cov (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i j : ZMod m) :
    j ∈ sh (row D i) ∨ j ∈ row D (i-1) ∨ j ∈ row D (i+1) := by
  obtain ⟨⟨x,y⟩, hxy, ha⟩ := hd (i,j)
  simp only [sh, row, mem_filter, mem_univ, true_and]
  simp only [Adj, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl, hy | hy⟩ | ⟨rfl, hx | hx⟩
  · exact Or.inl (Or.inl hxy)
  · exact Or.inl (Or.inr (Or.inr (hy ▸ hxy)))
  · exact Or.inl (Or.inr (Or.inl (hy ▸ hxy)))
  · exact Or.inr (Or.inr (hx ▸ hxy))
  · exact Or.inr (Or.inl (hx ▸ hxy))

private theorem covAxes (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i j : ZMod m) :
    j ∈ sh (row D i) ∨ i ∈ sh (row (D.image Prod.swap) j) := by
  have tr (k : ZMod m) (hk : j ∈ row D k) : k ∈ row (D.image Prod.swap) j := by
    have hkj : (k,j) ∈ D := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(k,j), hkj, rfl⟩⟩
  rcases cov D hd i j with h | h | h
  · exact Or.inl h
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (tr _ h))⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (tr _ h))⟩)

private def score (x y z : ℤ) :=
  (if y ≤ 0 then 5 - y else 0) - 3 * (max (x-1) 0 + max (z-1) 0)

private theorem score_split (x y z : ℤ) (h : 1 ≤ x + 3*y + z) :
    let f := score x y z
    2*f ≤ (min f 0 + if y = 0 ∧ x+z = 1 then 2 * max f 0 else 0) +
      (min f 0 + if y = 0 ∧ x+z ≥ 2 then 2 * max f 0 else 0) := by
  dsimp only [score]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private theorem axisBudget (r : ℕ) (hm : m = 5*r+1) (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    6*((m:ℤ) - ((D.card:ℤ) - (m:ℤ)*r)) ≤
      2*(3*(D.card:ℤ) - ∑ i, ((sh (row D i)).card : ℤ)) +
        ∑ i, score (b (i-1)) (b i) (b (i+1)) := by
  intro b
  let E (i : ZMod m) := max (b i - 1) 0
  let H (i : ZMod m) := 3*((row D i).card : ℤ) - (sh (row D i)).card
  let e : ZMod m ≃ ZMod m := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  have nn (i : ZMod m) : 0 ≤ H i := by
    have h := sh_le (row D i)
    dsimp [H]
    omega
  have aux (i : ZMod m) :
      6*(1-b i) + 6*E i ≤ H (e.symm i) + H (e i) +
        3*(E (e.symm i) + E (e i)) + score (b (i-1)) (b i) (b (i+1)) := by
    have h : (m:ℤ) - 5 * (row D i).card ≤ H (i-1) + H (i+1) :=
      holes _ _ _ (cov D hd i)
    rw [row_card] at h
    have l := nn (i-1)
    have u := nn (i+1)
    change _ ≤ H (i-1) + H (i+1) + 3*(E (i-1)+E (i+1)) + _
    dsimp [score, E, b]
    split <;> omega
  have ha := sum_le_sum (s := univ) fun i _ => aux i
  have hb : ∑ i, b i = (D.card:ℤ) - (m:ℤ)*r := by
    simp only [b, ← row_card, sum_sub_distrib, row_sum, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
  have hh : ∑ i, H i = 3*(D.card:ℤ) - ∑ i, ((sh (row D i)).card : ℤ) := by
    simp only [H, sum_sub_distrib, ← mul_sum, row_sum]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, Equiv.sum_comp e.symm H,
    Equiv.sum_comp e H, Equiv.sum_comp e.symm E, Equiv.sum_comp e E, hh, hb,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at ha
  linarith only [ha]

end BreakCost

namespace OMA.R_oeis_a094087_R1_H1_R1_H2_R1
open BreakCost Finset OMA.S_oeis_a094087

/-- Net gains on rows covered exactly once. -/
def H1 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m], 3 ≤ r → ¬ 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    let f (i : ZMod m) := (if b i ≤ 0 then 5 - b i else 0) -
      3 * (max (b (i-1) - 1) 0 + max (b (i+1) - 1) 0)
    (2*(r:ℤ)+29 ≤ ∑ i : ZMod m, (min (f i) 0 +
      if b i = 0 ∧ b (i-1) + b (i+1) = 1 then 2 * max (f i) 0 else 0)) →
    5*r^2+4*r-1 ≤ D.card

/-- Net gains on rows with overlapping coverage. -/
def H2 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m], 3 ≤ r → ¬ 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    let f (i : ZMod m) := (if b i ≤ 0 then 5 - b i else 0) -
      3 * (max (b (i-1) - 1) 0 + max (b (i+1) - 1) 0)
    (2*(r:ℤ)+29 ≤ ∑ i : ZMod m, (min (f i) 0 +
      if b i = 0 ∧ b (i-1) + b (i+1) ≥ 2 then 2 * max (f i) 0 else 0)) →
    5*r^2+4*r-1 ≤ D.card

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a094087_R1_H1_R1.H2 := by
  intro h1 h2 r m inst hl hthree D hd _
  have hm : m = 5*r+1 := rfl
  by_cases hr : 3 ≤ r
  · by_contra hbad
    have bound (E : Finset (ZMod m × ZMod m)) (he : ∀ v, ∃ d∈E, d=v ∨ Adj d v)
        (hcard : E.card = D.card) :
        6*((m:ℤ) - ((E.card:ℤ) - (m:ℤ)*r)) ≤
          2*(3*(E.card:ℤ) - ∑ i, ((sh (row E i)).card : ℤ)) + (2*(r:ℤ)+28) := by
      let b (i : ZMod m) := ((E.filter fun d => d.1 = i).card : ℤ) - r
      have hc (i : ZMod m) : 1 ≤ b (i-1) + 3*b i + b (i+1) := by
        have h := A094087Rows.card_le_three_rows E he i
        dsimp [b] at *
        omega
      have bad : ¬ 5*r^2+4*r-1 ≤ E.card := by rwa [hcard]
      have p1 := mt (h1 r hr hthree E he) bad
      have p2 := mt (h2 r hr hthree E he) bad
      have hx := sum_le_sum (s:=univ) fun i _ => score_split _ _ _ (hc i)
      have g := axisBudget r hm E he
      dsimp only [score,b] at hx g p1 p2
      rw [sum_add_distrib, ← mul_sum] at hx
      have hu := lt_of_le_of_lt hx (add_lt_add (lt_of_not_ge p1) (lt_of_not_ge p2))
      clear p1 p2 hx
      omega
    have hs : ∀ v, ∃ d∈D.image Prod.swap, d=v ∨ Adj d v := by
      intro v
      obtain ⟨d,hd',h⟩ := hd v.swap
      refine ⟨d.swap,mem_image_of_mem _ hd',?_⟩
      rcases h with h|h
      · rw [h,Prod.swap_swap]; exact Or.inl rfl
      · exact Or.inr (Or.symm h)
    have sw : (D.image Prod.swap).card = D.card := card_image_of_injective _ Prod.swap_injective
    have x := bound D hd rfl
    have y := bound _ hs sw
    rw [sw] at y
    have xy := axes D (covAxes D hd)
    have bd : (D.card : ℤ) + 2 ≤ 5*(r:ℤ)^2+4*r := by
      exact_mod_cast (show D.card + 2 ≤ 5*r^2+4*r by omega)
    have hm' : (m:ℤ)=5*(r:ℤ)+1 := by omega
    rw [hm'] at x y xy
    nlinarith only [x,y,xy,bd]
  · have hr2 : r = 2 := by omega
    subst r
    exact elevenBound D hd

end OMA.R_oeis_a094087_R1_H1_R1_H2_R1
