import OMAReductions.R_oeis_a385409_R1_H1_R1

-- Step oeis-a385409.R1.H1.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A385409
-- Source: https://oeis.org/A385409/b385409.txt

/-!
# Distinct first sums for the first hundred square targets

There are only nine cubic residues and twenty-five sums of two
cubic residues modulo 63. Each pair is oriented by residue, and by
the base in case of a tie. Encode its sum in a mask at the quotient
by 63, once forward and once reflected about L. Matching a fixed
square now takes one shift and one intersection.

The table contains all compatible ordered residue pairs for the
hundred targets. The kernel checks the bounds row by row, using a
population count that discards empty subtrees.
-/

namespace CubePairSupport
open Finset

private def K : ℕ → ℕ := fun i : ℕ => ( 0x37c828b03eac237036be303c277520e83193334c1c7017a0325025142be030e4210f285c207c2af929311c8c2d871ddc1d881d6426bf1b9018601fbf24421554274423071a78252c1260184814c8194422471f801ccb11100ccc1a940ec41248168f0cb0174f0c78166511f70fa41458112811e20c8d0fff0dec08dc0de00c7109d80e880bbb088806c809f406900bac09c0093e063c05400558055505d0052b046e0618056a04c002f4041d030902220150024c01dc013b013801110114007e00990027002a000a >>> (16*i)) % 65536
private def L := 4194303

private def pack (rev : Bool) (t : ℕ) : ℕ :=
  (List.range 636).foldl (fun m i =>
    let v := (i+1)^3
    if v%63=t then
      m ||| ((1:ℕ) <<< (if rev then L-v/63 else v/63))
    else m) 0

private def residues : List ℕ := [0, 1, 8, 27, 28, 35, 36, 55, 62]

private def stripe (rev : Bool) (r t b : ℕ) : ℕ :=
  let v := b^3
  if t > v%63 ∨ (t+v)%63 ≠ r then 0 else
  let cut := v/63
  let shift := (v+t)/63
  let A := pack rev t
  if rev then
    (if t=v%63 then ((A >>> (L+1-cut)) <<< (L+1-cut)) else A) >>> shift
  else
    (if t=v%63 then A &&& (((1:ℕ) <<< cut)-1) else A) <<< shift

private def layer (rev : Bool) (r : ℕ) : ℕ :=
  residues.foldl (fun u t => u |||
    (List.range 636).foldl (fun m i =>
      let v := (i+1)^3
      if t > v%63 ∨ (t+v)%63 ≠ r then m else m ||| stripe rev r t (i+1)) 0) 0

private def pop : ℕ → ℕ → ℕ
  | 0, m => m%2
  | h+1, m =>
    if m=0 then 0 else
    let k := 2^h
    pop h (m &&& (((1:ℕ) <<< k)-1)) + pop h (m >>> k)

private def hit (i r u : ℕ) :=
  let n := (K i)^2
  if (n+63-r)%63 = u then
    pop 22 (layer false r &&& (layer true u >>> (L-(n-r)/63)))
  else 0

private def score (r u : ℕ) : ℕ :=
  (List.range 100).foldl (fun c i => c + hit i r u) 0


private def pairs : Finset (ℕ × ℕ) :=
  ((Icc 1 636) ×ˢ (Icc 1 636)).filter fun p : ℕ × ℕ => p.1 < p.2

private def value (p : ℕ × ℕ) := p.1^3+p.2^3
private def support := pairs.image value

private def oriented (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1^3%63 ≤ p.2^3%63 then p else p.swap

set_option maxRecDepth 12000 in
private theorem orient {p : ℕ × ℕ} (h : p ∈ pairs) :
    let a := (oriented p).1
    let b := (oriented p).2
    0 < a ∧ a ≤ 636 ∧ 0 < b ∧ b ≤ 636 ∧
      a^3+b^3=value p ∧ a^3%63 ≤ b^3%63 ∧
      (a^3%63=b^3%63 → a < b) := by
  simp only [pairs,mem_filter,mem_product,mem_Icc] at h
  by_cases e : p.1^3%63 ≤ p.2^3%63
  · simp only [oriented,if_pos e,value]
    exact ⟨h.1.1.1,h.1.1.2,h.1.2.1,h.1.2.2,True.intro,e,fun _ => h.2⟩
  · simp only [oriented,if_neg e,value,Prod.fst_swap,Prod.snd_swap]
    exact ⟨h.1.2.1,h.1.2.2,h.1.1.1,h.1.1.2,add_comm _ _,by omega,by omega⟩

set_option maxRecDepth 12000 in
private theorem cubeClass (v : ℕ) : v^3%63 ∈ residues := by
  have check : ∀ i < 63, i^3%63 ∈ residues := by decide +kernel
  rw [Nat.pow_mod]
  exact check _ (by omega)

private def sums : List ℕ := [0,1,2,7,8,9,16,19,20,26,27,28,29,34,35,36,37,43,44,47,54,55,56,61,62]

set_option maxRecDepth 12000 in
private theorem sumClass {s : ℕ} (h : s ∈ support) : s%63 ∈ sums := by
  unfold support at h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  have check : ∀ a ∈ residues, ∀ b ∈ residues, (a+b)%63 ∈ sums := by decide +kernel
  rw [value,Nat.add_mod]
  exact check _ (cubeClass _) _ (cubeClass _)

set_option maxRecDepth 12000 in
private theorem positive {s : ℕ} (h : s ∈ support) : 0 < s := by
  unfold support at h
  obtain ⟨p,hp,e⟩ := mem_image.mp h
  have pos := (orient hp).1
  rw [←e,←(orient hp).2.2.2.2.1]
  positivity

set_option maxRecDepth 12000 in
private theorem cap (i : ℕ) (hi : i < 100) : (K i)^2 < 63*2^22 :=
  (by decide +kernel : ∀ i < 100, (K i)^2 < 63*2^22) i hi

set_option maxRecDepth 12000 in
private theorem bitFold (f : ℕ → ℕ → ℕ) (l : List ℕ) (i k : ℕ)
    (hk : k ∈ l) (keep : ∀ x a, a.testBit i=true → (f a x).testBit i=true)
    (create : ∀ a, (f a k).testBit i=true) (a : ℕ) :
    (l.foldl f a).testBit i=true := by
  have all (v : List ℕ) (s : ℕ) (h : s.testBit i=true) : (v.foldl f s).testBit i=true := by
    induction v generalizing s with
    | nil => exact h
    | cons x v ih => exact ih _ (keep x _ h)
  induction l generalizing a with
  | nil => simp at hk
  | cons x l ih =>
    rcases List.mem_cons.mp hk with rfl|m
    · exact all l _ (create _)
    · exact ih m _

set_option maxRecDepth 12000 in
private theorem packBit {a : ℕ} (ap : 0<a) (al : a≤636) (rev : Bool) :
    (pack rev (a^3%63)).testBit (if rev then L-a^3/63 else a^3/63)=true := by
  unfold pack
  apply bitFold _ _ _ (a-1) (List.mem_range.mpr (by omega))
  · intro i m h
    dsimp only
    split
    · simp [Nat.testBit_or,h]
    · exact h
  · intro m
    dsimp only
    rw [Nat.sub_add_cancel ap,if_pos rfl,Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp

set_option maxRecDepth 12000 in
private theorem stripeBit {a b r : ℕ} (ap : 0<a) (al : a≤636) (bl : b≤636)
    (ord : a^3%63 ≤ b^3%63) (tie : a^3%63=b^3%63 → a<b)
    (cls : (a^3+b^3)%63=r) (hi : a^3+b^3<63*2^22) (rev : Bool) :
    (stripe rev r (a^3%63) b).testBit
      (if rev then L-(a^3+b^3)/63 else (a^3+b^3)/63)=true := by
  have neq : ¬(a^3%63 > b^3%63 ∨ (a^3%63+b^3)%63 ≠ r) := by omega
  have t := packBit ap al rev
  have lt (h : a^3%63=b^3%63) : a^3/63 < b^3/63 := by
    have := Nat.pow_lt_pow_left (tie h) (by decide : 3 ≠ 0)
    omega
  have bnd : b^3/63 ≤ L := by
    have := Nat.pow_le_pow_left bl 3
    unfold L
    omega
  unfold stripe
  dsimp only
  rw [if_neg neq]
  cases rev
  · simp only [Bool.false_eq_true,if_false] at t ⊢
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        show (a^3+b^3)/63-(b^3+a^3%63)/63=a^3/63 by omega]
    refine ⟨by omega,?_⟩
    split
    · next h =>
      rw [Nat.testBit_and,t,Bool.true_and,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact lt h
    · exact t
  · simp only [if_true] at t ⊢
    rw [Nat.testBit_shiftRight,
        show (b^3+a^3%63)/63+(L-(a^3+b^3)/63)=L-a^3/63 by unfold L;omega]
    split
    · next h =>
      have := lt h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,
        Nat.add_sub_of_le (show L+1-b^3/63 ≤ L-a^3/63 by omega)]
      exact ⟨by omega,t⟩
    · exact t

set_option maxRecDepth 12000 in
private theorem layerBit {s : ℕ} (hs : s ∈ support) (hi : s < 63*2^22) (rev : Bool) :
    (layer rev (s%63)).testBit (if rev then L-s/63 else s/63) = true := by
  unfold support at hs
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  let a := (oriented p).1
  let b := (oriented p).2
  obtain ⟨ap,al,bp,bl,eq,ord,tie⟩ := orient hp
  rw [←eq] at hi ⊢
  unfold layer
  apply bitFold _ _ _ (a^3%63) (cubeClass a)
  · intro t u h
    rw [Nat.testBit_or,Bool.or_eq_true];exact Or.inl h
  intro m
  rw [Nat.testBit_or,Bool.or_eq_true]
  right
  apply bitFold _ _ _ (b-1) (List.mem_range.mpr (by unfold b;omega))
  · intro k u h
    dsimp only
    split
    · exact h
    · rw [Nat.testBit_or,Bool.or_eq_true];exact Or.inl h
  · intro v
    dsimp only
    rw [Nat.sub_add_cancel (show 1≤b from bp)]
    have c : (a^3%63+b^3)%63=(a^3+b^3)%63 := by omega
    rw [if_neg (not_or.mpr ⟨not_lt.mpr ord,not_not.mpr c⟩),Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (stripeBit ap al bl ord tie rfl hi rev)

private def occ (m i : ℕ) : ℕ := if m.testBit i then 1 else 0

set_option maxRecDepth 12000 in
private theorem popSum (h m : ℕ) : ∑ i ∈ range (2^h), occ m i = pop h m := by
  induction h generalizing m with
  | zero =>
    simp only [pow_zero,Finset.sum_range_one,pop,occ,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega
  | succ h ih =>
    rw [pop]
    split
    · next hm => simp [hm,occ]
    · dsimp only
      rw [pow_succ,mul_two,sum_range_add,← ih,← ih]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have H := mem_range.mp hi
        simp only [occ,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
          H,decide_true,Bool.and_true]
      · refine sum_congr rfl fun i _ => ?_
        rw [occ,occ,Nat.testBit_shiftRight]

set_option maxRecDepth 12000 in
private theorem matched {s t i : ℕ} (hi : i<100) (hs : s ∈ support) (ht : t ∈ support)
    (e : s+t=(K i)^2) :
    (layer false (s%63) &&& (layer true (t%63) >>> (L-((K i)^2-s%63)/63))).testBit (s/63)=true := by
  have h := cap i hi
  have le := layerBit hs (by omega) false
  have rs := layerBit ht (by omega) true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,
    show L-((K i)^2-s%63)/63+s/63=L-t/63 by unfold L;omega]
  rw [Bool.and_eq_true];exact ⟨le,rs⟩

set_option maxRecDepth 12000 in
private theorem countBit {r m : ℕ} {V : Finset ℕ}
    (h : ∀ s ∈ V, s%63=r ∧ s/63 < 2^22 ∧ m.testBit (s/63)=true) :
    V.card ≤ pop 22 m := by
  rw [←popSum]
  let T := (range (2^22)).filter fun i => m.testBit i
  have up : V.card ≤ T.card := by
    apply card_le_card_of_injOn (fun s => s/63)
    · intro s hs
      exact mem_filter.mpr ⟨mem_range.mpr (h s hs).2.1,(h s hs).2.2⟩
    · intro x hx y hy eq
      change x/63=y/63 at eq
      have := (h x hx).1
      have := (h y hy).1
      omega
  have e : T.card = ∑ i ∈ range (2^22), occ m i := by
    rw [card_eq_sum_ones]
    unfold T occ
    rw [sum_filter]
  exact up.trans_eq e

private def cell (i r u : ℕ) := support.filter fun s =>
  (K i)^2-s ∈ support ∧ s%63=r ∧ ((K i)^2-s)%63=u

set_option maxRecDepth 12000 in
private theorem sub {i s : ℕ} (ht : (K i)^2-s ∈ support) : s+((K i)^2-s)=(K i)^2 := by
  have := positive ht
  omega

set_option maxRecDepth 12000 in
private theorem cellBound (i r u : ℕ) (hi : i < 100) :
    (cell i r u).card ≤ hit i r u := by
  by_cases ne : (cell i r u).Nonempty
  · obtain ⟨s,hs⟩ := ne
    obtain ⟨_,gt,hr,hu⟩ := mem_filter.mp hs
    have := sub (i:=i) gt
    unfold hit
    dsimp only
    rw [if_pos (show ((K i)^2+63-r)%63=u by omega)]
    apply countBit (r:=r)
    intro j hj
    obtain ⟨p,h,e,f⟩ := mem_filter.mp hj
    have eq := sub (i:=i) h
    have sz := cap i hi
    exact ⟨e,by omega,by rw [←e,←f];exact matched hi p h eq⟩
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    omega

private def rows : List (ℕ × ℕ × ℕ) :=
    [(0,0,5295),
    (0,9,1176),
    (0,28,1334),
    (0,36,173),
    (0,37,0),
    (1,8,101),
    (1,27,106),
    (1,35,64),
    (1,36,0),
    (1,62,214),
    (2,7,134),
    (2,26,110),
    (2,34,15),
    (2,35,1),
    (2,44,5),
    (2,61,117),
    (7,2,134),
    (7,29,20),
    (7,56,572),
    (8,1,101),
    (8,20,46),
    (8,28,57),
    (8,29,0),
    (8,55,224),
    (9,0,1176),
    (9,19,269),
    (9,27,84),
    (9,28,2),
    (9,37,12),
    (9,54,1171),
    (16,20,5),
    (16,47,115),
    (16,56,117),
    (19,9,269),
    (19,27,13),
    (19,44,504),
    (20,8,46),
    (20,16,5),
    (20,26,6),
    (20,43,43),
    (26,2,110),
    (26,20,6),
    (26,37,512),
    (27,1,106),
    (27,9,84),
    (27,19,13),
    (27,36,463),
    (28,0,1334),
    (28,8,57),
    (28,9,2),
    (28,35,2294),
    (28,44,445),
    (29,7,20),
    (29,8,0),
    (29,34,55),
    (29,43,27),
    (29,62,41),
    (34,2,15),
    (34,29,55),
    (35,1,64),
    (35,2,1),
    (35,28,2294),
    (35,37,398),
    (35,56,428),
    (36,0,173),
    (36,1,0),
    (36,27,463),
    (36,36,212),
    (36,55,121),
    (37,0,0),
    (37,9,12),
    (37,26,512),
    (37,35,398),
    (37,54,270),
    (37,62,29),
    (43,20,43),
    (43,29,27),
    (43,56,14),
    (44,2,5),
    (44,19,504),
    (44,28,445),
    (44,47,95),
    (44,55,29),
    (44,56,0),
    (47,16,115),
    (47,44,95),
    (47,62,1),
    (54,9,1171),
    (54,37,270),
    (54,55,13),
    (55,8,224),
    (55,36,121),
    (55,44,29),
    (55,54,13),
    (56,7,572),
    (56,16,117),
    (56,35,428),
    (56,43,14),
    (56,44,0),
    (61,2,117),
    (62,1,214),
    (62,29,41),
    (62,37,29),
    (62,47,1)]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
private theorem cover {s t i : ℕ} (hi : i < 100) (hs : s ∈ support)
    (ht : t ∈ support) (eq : s+t=(K i)^2) :
    ∃ v ∈ rows, v.1=s%63 ∧ v.2.1=t%63 := by
  let targets : List ℕ := [37,0,9,36,28,46]
  have verified : ∀ i < 100, (K i)^2%63 ∈ targets := by decide +kernel
  have index : ∀ n ∈ targets, ∀ r ∈ sums, ∀ u ∈ sums, (r+u)%63=n →
      ∃ v ∈ rows, v.1=r ∧ v.2.1=u := by decide +kernel
  exact index _ (verified i hi) _ (sumClass hs) _ (sumClass ht) (by omega)

set_option maxRecDepth 12000 in
private theorem rowBound (i : ℕ) (hi : i < 100) :
    (support.filter (fun s => (K i)^2-s ∈ support)).card ≤
    ∑ v ∈ rows.toFinset, hit i v.1 v.2.1 := by
  let f := fun v : ℕ × ℕ × ℕ => cell i v.1 v.2.1
  calc
    _ ≤ (rows.toFinset.biUnion f).card := by
      apply card_le_card
      intro s h
      obtain ⟨hs,ht⟩ := mem_filter.mp h
      obtain ⟨v,hv,l,j⟩ := cover hi hs ht (sub ht)
      exact mem_biUnion.mpr ⟨v,List.mem_toFinset.mpr hv,mem_filter.mpr ⟨hs,ht,l.symm,j.symm⟩⟩
    _ ≤ ∑ v ∈ rows.toFinset, (f v).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun v _ => cellBound i v.1 v.2.1 hi

set_option maxRecDepth 12000 in
private theorem combine (checked : ∀ v ∈ rows, score v.1 v.2.1 ≤ v.2.2) :
    ∑ i ∈ range 100, (support.filter (fun s => (K i)^2-s ∈ support)).card ≤ 29597 := by
  have eq (r u : ℕ) : ∑ i ∈ range 100, hit i r u = score r u := by
    rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range,List.sum_eq_foldl,List.foldl_map]
    rfl
  calc
    _ ≤ ∑ i ∈ range 100, ∑ v ∈ rows.toFinset, hit i v.1 v.2.1 :=
      sum_le_sum fun i hi => rowBound i (mem_range.mp hi)
    _ = ∑ v ∈ rows.toFinset, score v.1 v.2.1 := by
      rw [sum_comm];exact sum_congr rfl fun v _ => eq _ _
    _ ≤ ∑ v ∈ rows.toFinset, v.2.2 :=
      sum_le_sum fun v h => checked v (List.mem_toFinset.mp h)
    _ = 29597 := by
      rw [List.sum_toFinset _ (by decide +kernel : rows.Nodup)]
      decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
private theorem verified : ∀ v ∈ rows, score v.1 v.2.1 ≤ v.2.2 := by
  unfold rows
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

theorem result : OMA.R_oeis_a385409_R1_H1_R1.H1 := combine verified

end CubePairSupport

set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_oeis_a385409_R1_H1_R1.H1 := CubePairSupport.result
