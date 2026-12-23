import OMAReductions.R_oeis_a094087_R1

-- Credit: @billylubanski, with Codex. Uses the parent row lemma (PR #125935).

/-!
Discharging across three rows at a time. A putative counterexample has
at least 26 units of positive charge in each orientation. Only six exact
row-count triples can have positive charge. We group them according to
whether they are two consecutive small rows, a small row between two
larger ones, or a row with fewer than r centers. The first and third
types have no spare capacity in the middle row.
-/

/-!
A 26-center cover would force row sizes 2,3,2,2,3,2,2,3,2,2,3 up to rotation.
The last ten rows consist of three overlapping blocks of sizes 3,2,2,3.
In each block, the rows with two centers force both neighboring rows.
Check the possible adjacent blocks by 11-bit masks, then rule out closing
a chain of three blocks with the one remaining row. All finite tests
are reduced by the kernel.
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

namespace OMA.R_oeis_a094087_R1_H1_R2
open Finset OMA.S_oeis_a094087

/-- At least four middle rows in a (1,0,0) or (0,0,1) triple
of deviations from r, in each orientation. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → let m := 5*r+1; ∀ [NeZero m],
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    (∀ E ∈ [D,D.image Prod.swap],
      let b (i : ZMod m) := ((E.filter fun d => d.1 = i).card : ℤ) - r
      4 ≤ #{i | b i = 0 ∧ 0 ≤ b (i-1) ∧ 0 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 1}) →
    5*r^2+4*r-1 ≤ D.card

/-- At least four (1,0,1) triples. Their middle rows have just one
unit of spare capacity. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → let m := 5*r+1; ∀ [NeZero m],
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    4 ≤ #{i | b i = 0 ∧ b (i-1) = 1 ∧ b (i+1) = 1} →
    5*r^2+4*r-1 ≤ D.card

/-- At least four perfect middle rows with r−1 centers, between
neighboring rows with strictly positive deviations summing to four. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → let m := 5*r+1; ∀ [NeZero m],
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    4 ≤ #{i | b i = -1 ∧ 1 ≤ b (i-1) ∧ 1 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 4} →
    5*r^2+4*r-1 ≤ D.card

section Discharging

private theorem localCharge (x y z : ℤ) (h : 1 ≤ x + 3*y + z) :
    let q := 2 * max (3-5*y) 0 - max (5*x-3) 0 - max (5*z-3) 0
    q ≤ 4 ∧ q ≤
      (if y = 0 ∧ 0 ≤ x ∧ 0 ≤ z ∧ x+z = 1 then 4 else 0) +
      (if y = 0 ∧ x = 1 ∧ z = 1 then 2 else 0) +
      (if y = -1 ∧ 1 ≤ x ∧ 1 ≤ z ∧ x+z = 4 then 2 else 0) := by
  dsimp
  split_ifs <;> omega

private theorem charged {r m : ℕ} [NeZero m] (hm : m = 5*r+1)
    (D : Finset (ZMod m × ZMod m)) (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v)
    (hbad : D.card < 5*r^2+4*r-1) :
    let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
    (3 ≤ r ∨ r = 2) ∧
      (4 ≤ #{i | b i = 0 ∧ 0 ≤ b (i-1) ∧ 0 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 1} ∨
       4 ≤ #{i | b i = 0 ∧ b (i-1) = 1 ∧ b (i+1) = 1} ∨
       4 ≤ #{i | b i = -1 ∧ 1 ≤ b (i-1) ∧ 1 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 4}) := by
  let b (i : ZMod m) := ((D.filter fun d => d.1 = i).card : ℤ) - r
  let e : ZMod m ≃ ZMod m := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  let u (i : ZMod m) := max (3-5*b i) 0
  let v (i : ZMod m) := max (5*b i-3) 0
  let q (i : ZMod m) := 2*u i - v (e.symm i) - v (e i)
  have hc (i : ZMod m) : 1 ≤ b (i-1) + 3*b i + b (i+1) := by
    have h := A094087Rows.card_le_three_rows D hD i
    dsimp [b] at *
    omega
  have hs : (∑ i, b i) = (D.card : ℤ) - (m:ℤ)*r := by
    have hcard : D.card = ∑ i : ZMod m, (D.filter fun d => d.1 = i).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)
    simp only [b, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Nat.cast_sum, ← hcard]
  have hsum : 26 ≤ ∑ i, q i := by
    have hv : (∑ i, u i) - ∑ i, v i = (m:ℤ)*3 - 5 * ∑ i, b i := by
      have heq (i : ZMod m) : u i - v i = 3 - 5*b i := by dsimp [u,v]; omega
      rw [← sum_sub_distrib]
      simp only [heq,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_sum]
    simp only [q,sum_sub_distrib,← mul_sum,Equiv.sum_comp e.symm v,Equiv.sum_comp e v]
    have hnat : D.card + 2 ≤ m*r + 3*r := by
      rw [show m*r + 3*r = 5*r^2+4*r by rw [hm]; ring]
      omega
    have hint : (D.card : ℤ) + 2 ≤ (m:ℤ)*r + 3*r := by exact_mod_cast hnat
    omega
  have hq (i : ZMod m) := localCharge _ _ _ (hc i)
  have hbound : ∑ i, q i ≤ ∑ _i : ZMod m, (4 : ℤ) :=
    sum_le_sum fun i _ => (hq i).1
  simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] at hbound
  have hr : 3 ≤ r ∨ r = 2 := by omega
  let P (i : ZMod m) := b i = 0 ∧ 0 ≤ b (i-1) ∧ 0 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 1
  let S (i : ZMod m) := b i = 0 ∧ b (i-1) = 1 ∧ b (i+1) = 1
  let Z (i : ZMod m) := b i = -1 ∧ 1 ≤ b (i-1) ∧ 1 ≤ b (i+1) ∧ b (i-1) + b (i+1) = 4
  have hsplit : ∑ i, q i ≤ ∑ i : ZMod m,
      ((if P i then (4:ℤ) else 0) + (if S i then 2 else 0) + (if Z i then 2 else 0)) :=
    sum_le_sum fun i _ => (hq i).2
  simp only [sum_add_distrib,← sum_filter, sum_const,nsmul_eq_mul] at hsplit
  refine ⟨hr,?_⟩
  change 4 ≤ #{i | P i} ∨ 4 ≤ #{i | S i} ∨ 4 ≤ #{i | Z i}
  omega

end Discharging

theorem main : H1 → H2 → H3 → OMA.R_oeis_a094087_R1.H1 := by
  intro h2 h3 h4 r _
  let m := 5*r+1
  have hm : m = 5*r+1 := rfl
  let _ : NeZero m := ⟨by omega⟩
  change 5*r^2 + 4*r-1 ≤ a m
  unfold a
  apply le_csInf
  · exact ⟨(univ : Finset (ZMod m × ZMod m)).card, univ, rfl,
      fun v => ⟨v,mem_univ _,Or.inl rfl⟩⟩
  rintro _ ⟨D,rfl,hD⟩
  by_contra! hbad
  rcases (charged hm D hD hbad).1 with hr | hr
  · apply hbad.not_ge
    apply h2 r hr D hD
    intro E hE
    have hswap : ∀ v, ∃ d ∈ E, d = v ∨ Adj d v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
      rcases hE with rfl | rfl
      · exact hD
      intro v
      obtain ⟨d,hd,hdv⟩ := hD v.swap
      refine ⟨d.swap,mem_image_of_mem _ hd,?_⟩
      rcases hdv with h|h
      · rw [h,Prod.swap_swap]; exact Or.inl rfl
      · exact Or.inr (Or.symm h)
    have he : E.card = D.card := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
      rcases hE with rfl|rfl
      · rfl
      · exact card_image_of_injective _ Prod.swap_injective
    rcases (charged hm E hswap (he ▸ hbad)).2 with hp|hs|hz
    · exact hp
    · exact (hbad.not_ge (he ▸ h3 r hr E hswap hs)).elim
    · exact (hbad.not_ge (he ▸ h4 r hr E hswap hz)).elim
  · subst r
    exact hbad.not_ge (elevenBound D hD)



end OMA.R_oeis_a094087_R1_H1_R2
