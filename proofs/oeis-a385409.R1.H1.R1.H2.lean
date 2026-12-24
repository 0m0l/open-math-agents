import OMAReductions.R_oeis_a385409_R1_H1_R1

-- Step oeis-a385409.R1.H1.R1.H2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A385409
-- Source: https://oeis.org/A385409/b385409.txt

/-!
# Excess multiplicities in the first hundred square fibers

Orient a pair of bases by the two cubic residues modulo 63,
breaking ties by the bases. A fixed sum and the second base recover
the first. Thus the number of representations is bounded by the
number of offers for that bit in a list of translated cube masks.

Three planes record at least one, two and three offers. On matched
bits the third planes vanish. The excess is then at most the sum
of the two double-offer indicators and their product. If a third
plane ever overlaps a match, the evaluator falls back to a proved
coarse bound, too large for the certificate to pass.
-/

namespace CubePairExcess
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

private def units (r : ℕ) := residues.flatMap fun t =>
  (List.range 636).filterMap fun i =>
    let v := (i+1)^3
    if t > v%63 ∨ (t+v)%63 ≠ r then none else some (t,i+1)

private def push (m : ℕ × ℕ × ℕ) (b : ℕ) : ℕ × ℕ × ℕ :=
  (m.1 ||| b, m.2.1 ||| (m.1 &&& b), m.2.2 ||| (m.2.1 &&& b))

private def layer (rev : Bool) (r : ℕ) : ℕ × ℕ × ℕ :=
  residues.foldl (fun u t =>
    (List.range 636).foldl (fun m i =>
      let v := (i+1)^3
      if t > v%63 ∨ (t+v)%63 ≠ r then m else push m (stripe rev r t (i+1))) u) (0,0,0)

private def pop : ℕ → ℕ → ℕ
  | 0, m => m%2
  | h+1, m =>
    if m=0 then 0 else
    let k := 2^h
    pop h (m &&& (((1:ℕ) <<< k)-1)) + pop h (m >>> k)

private def evaluate (A B : ℕ × ℕ × ℕ) (shift : ℕ) :=
  let x := B.1 >>> shift
  let y := B.2.1 >>> shift
  let z := B.2.2 >>> shift
  if A.2.2 &&& x = 0 ∧ A.1 &&& z = 0 then
    pop 22 (A.2.1 &&& x) + pop 22 (A.1 &&& y) + pop 22 (A.2.1 &&& y)
  else 2^64

private def hit (i r u : ℕ) :=
  let n := (K i)^2
  if (n+63-r)%63 = u then
    evaluate (layer false r) (layer true u) (L-(n-r)/63)
  else 0

private def score (r u : ℕ) : ℕ :=
  (List.range 100).foldl (fun c i => c + hit i r u) 0

private def pairs : Finset (ℕ × ℕ) :=
  ((Icc 1 636) ×ˢ (Icc 1 636)).filter fun p : ℕ × ℕ => p.1 < p.2

private def value (p : ℕ × ℕ) := p.1^3+p.2^3
private def support := pairs.image value

private def packet (s : ℕ) := pairs.filter fun p => value p=s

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


private def key (p : ℕ × ℕ) := ((oriented p).1^3%63,(oriented p).2)

set_option maxRecDepth 12000 in
private theorem key_inj {s : ℕ} {p q : ℕ × ℕ} (hp : p ∈ packet s)
    (hq : q ∈ packet s) (h : key p=key q) : p=q := by
  obtain ⟨p₁,p₂⟩ := mem_filter.mp hp
  obtain ⟨q₁,q₂⟩ := mem_filter.mp hq
  have e := (orient p₁).2.2.2.2.1.trans p₂
  have f := (orient q₁).2.2.2.2.1.trans q₂
  have second : (oriented p).2=(oriented q).2 := (congrArg Prod.snd h : (key p).2=(key q).2)
  have first : (oriented p).1=(oriented q).1 :=
    Nat.pow_left_injective (by decide : 3 ≠ 0) (by dsimp only;rw [second] at e; omega)
  have op := (mem_filter.mp p₁).2
  have oq := (mem_filter.mp q₁).2
  unfold oriented at first second
  apply Prod.ext <;> split at first <;> split at first <;>
    simp_all only [ite_true,ite_false,Prod.fst_swap,Prod.snd_swap] <;> omega

set_option maxRecDepth 12000 in
private theorem legal {s : ℕ} {p : ℕ × ℕ} (h : p ∈ packet s)
    (hi : s < 63*2^22) (rev : Bool) :
    key p ∈ units (s%63) ∧
      (stripe rev (s%63) (key p).1 (key p).2).testBit
        (if rev then L-s/63 else s/63)=true := by
  obtain ⟨hp,e⟩ := mem_filter.mp h
  obtain ⟨ap,al,bp,bl,eq,ord,tie⟩ := orient hp
  rw [← e,← eq] at hi ⊢
  constructor
  · refine List.mem_flatMap.mpr ⟨_,cubeClass (oriented p).1,List.mem_filterMap.mpr ?_⟩
    refine ⟨(oriented p).2-1,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [Nat.sub_add_cancel bp,if_neg (by omega)]
    rfl
  · exact stripeBit ap al bl ord tie rfl hi rev

set_option maxRecDepth 12000 in
private theorem expand (r : ℕ) (rev : Bool) :
    layer rev r =
      (units r).foldl (fun m v => push m (stripe rev r v.1 v.2)) (0,0,0) := by
  rw [layer,units,List.foldl_flatMap]
  congr 1
  funext u t
  rw [List.foldl_filterMap]
  congr 1
  funext m i
  dsimp only
  split <;> rfl

set_option maxRecDepth 12000 in
private theorem counts (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (i : ℕ) :
    let n := l.countP fun v => (f v).testBit i
    let m := l.foldl (fun a v => push a (f v)) (0,0,0)
    (1 ≤ n → m.1.testBit i=true) ∧
    (2 ≤ n → m.2.1.testBit i=true) ∧
    (3 ≤ n → m.2.2.testBit i=true) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l v ih =>
    dsimp only at ih ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.countP_append,List.countP_cons,
      List.countP_nil]
    simp only [push,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    by_cases h : (f v).testBit i=true
    · rw [if_pos h]
      exact ⟨fun _ => Or.inr h,fun he => Or.inr ⟨ih.1 (by omega),h⟩,
        fun he => Or.inr ⟨ih.2.1 (by omega),h⟩⟩
    · rw [if_neg h]
      exact ⟨fun he => Or.inl (ih.1 (by omega)),fun he => Or.inl (ih.2.1 (by omega)),
        fun he => Or.inl (ih.2.2 (by omega))⟩

set_option maxRecDepth 12000 in
private theorem levels {s : ℕ} (hi : s < 63*2^22) (rev : Bool) :
    let m := layer rev (s%63)
    let i := if rev then L-s/63 else s/63
    (1 ≤ (packet s).card → m.1.testBit i=true) ∧
    (2 ≤ (packet s).card → m.2.1.testBit i=true) ∧
    (3 ≤ (packet s).card → m.2.2.testBit i=true) := by
  let f := fun v : ℕ × ℕ => stripe rev (s%63) v.1 v.2
  let i := if rev then L-s/63 else s/63
  let l := units (s%63)
  have sub : (packet s).card ≤ l.countP (fun v => (f v).testBit i) := by
    rw [List.countP_eq_length_filter]
    refine le_trans ?_ (List.toFinset_card_le _)
    apply card_le_card_of_injOn key
    · intro p h
      exact List.mem_toFinset.mpr (List.mem_filter.mpr (legal h hi rev))
    · intro x hx y hy h
      exact key_inj hx hy h
  have h := counts l f i
  dsimp only at h ⊢
  rw [expand]
  exact ⟨fun e => h.1 (e.trans sub),fun e => h.2.1 (e.trans sub),fun e => h.2.2 (e.trans sub)⟩

private def cell (i r u : ℕ) := support.filter fun s =>
  (K i)^2-s ∈ support ∧ s%63=r ∧ ((K i)^2-s)%63=u

set_option maxRecDepth 12000 in
private theorem sub {i s : ℕ} (ht : (K i)^2-s ∈ support) : s+((K i)^2-s)=(K i)^2 := by
  have := positive ht
  omega

private def charge (i s : ℕ) :=
  (packet s).card * (packet ((K i)^2-s)).card-1

set_option maxRecDepth 12000 in
private theorem nonempty {s : ℕ} (h : s ∈ support) : 1 ≤ (packet s).card := by
  unfold support at h
  obtain ⟨p,hp,e⟩ := mem_image.mp h
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩

set_option maxRecDepth 12000 in
private theorem crude (i r u : ℕ) : ∑ s ∈ cell i r u, charge i s ≤ 2^64 := by
  have p : pairs.card ≤ 636*636 := by
    apply (card_filter_le _ _).trans
    rw [card_product,Nat.card_Icc]
  have c (s : ℕ) : (packet s).card ≤ 636*636 := (card_filter_le _ _).trans p
  have k : (cell i r u).card ≤ 636*636 :=
    (card_filter_le _ _).trans (card_image_le.trans p)
  calc
    _ ≤ ∑ _s ∈ cell i r u, ((636*636)*(636*636) : ℕ) :=
      sum_le_sum fun s _ => (Nat.sub_le _ _).trans (Nat.mul_le_mul (c s) (c _))
    _ = (cell i r u).card * ((636*636)*(636*636)) := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ k).trans (by decide)

set_option maxRecDepth 12000 in
private theorem tightPoint {a b x y A B i k l : ℕ}
    (ax : a.testBit i = true) (bx : x.testBit i = true)
    (ak : 2 ≤ k → b.testBit i = true) (bk : 2 ≤ l → y.testBit i = true)
    (ak' : 3 ≤ k → A.testBit i = true) (bk' : 3 ≤ l → B.testBit i = true)
    (zero : A &&& x = 0 ∧ a &&& B = 0) :
    k*l-1 ≤ occ (b &&& x) i + occ (a &&& y) i + occ (b &&& y) i := by
  have k₂ : k ≤ 2 := by
    by_contra! h
    have e := congrArg (fun v : ℕ => v.testBit i) zero.1
    simp only [Nat.testBit_and,ak' h,bx] at e
    simp at e
  have l₂ : l ≤ 2 := by
    by_contra! h
    have e := congrArg (fun v : ℕ => v.testBit i) zero.2
    simp only [Nat.testBit_and,bk' h,ax] at e
    simp at e
  by_cases h : 2 ≤ k
  · have ke : k=2 := by omega
    by_cases g : 2 ≤ l
    · have le : l=2 := by omega
      simp [occ,Nat.testBit_and,ak h,bk g,ax,bx,ke,le]
    · have ge : occ (b &&& x) i = 1 := by simp [occ,Nat.testBit_and,ak h,bx]
      rw [ke,ge]
      omega
  · by_cases g : 2 ≤ l
    · have ge : occ (a &&& y) i = 1 := by simp [occ,Nat.testBit_and,bk g,ax]
      rw [show l=2 by omega,ge]
      omega
    · have : k*l ≤ 1 := Nat.mul_le_mul (show k≤1 by omega) (show l≤1 by omega)
      omega

set_option maxRecDepth 12000 in
private theorem point {s t i : ℕ} (hi : i < 100) (hs : s ∈ support) (ht : t ∈ support)
    (e : s+t=(K i)^2) :
    let A := layer false (s%63)
    let B := layer true (t%63)
    let d := L-((K i)^2-s%63)/63
    let x := B.1 >>> d
    let y := B.2.1 >>> d
    let z := B.2.2 >>> d
    A.2.2 &&& x = 0 ∧ A.1 &&& z = 0 →
    charge i s ≤ occ (A.2.1 &&& x) (s/63) + occ (A.1 &&& y) (s/63) +
      occ (A.2.1 &&& y) (s/63) := by
  intro A B d x y z zero
  have size := cap _ hi
  obtain ⟨a,b,c⟩ := levels (s:=s) (by omega) false
  obtain ⟨l,m,n⟩ := levels (s:=t) (by omega) true
  have shift (v : ℕ) : (v >>> d).testBit (s/63) = v.testBit (L-t/63) := by
    rw [Nat.testBit_shiftRight,show d+s/63=L-t/63 by unfold d L;omega]
  rw [charge,show (K i)^2-s=t by omega]
  apply tightPoint (a (nonempty hs)) _ b _ c _ zero
  · exact (shift B.1).trans (l (nonempty ht))
  · exact fun h => (shift B.2.1).trans (m h)
  · exact fun h => (shift B.2.2).trans (n h)

set_option maxRecDepth 12000 in
private theorem tally {i r u : ℕ} (hi : i < 100)
    (g : ℕ → ℕ) (upper : ∀ s ∈ cell i r u, charge i s ≤ g (s/63)) :
    ∑ s ∈ cell i r u, charge i s ≤ ∑ j ∈ range (2^22), g j := by
  let f := fun n : ℕ => n/63
  have subrange : (cell i r u).image f ⊆ range (2^22) := by
    intro j h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    have := sub (i:=i) (mem_filter.mp hs).2.1
    have := cap _ hi
    rw [mem_range]
    unfold f
    omega
  have inj : Set.InjOn f (cell i r u : Set ℕ) := by
    intro s hs t ht e
    have := (mem_filter.mp hs).2.2.1
    have := (mem_filter.mp ht).2.2.1
    unfold f at e
    omega
  calc
    _ ≤ ∑ s ∈ cell i r u, g (f s) := sum_le_sum upper
    _ = ∑ s ∈ (cell i r u).image f, g s := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subrange (fun _ _ _ => Nat.zero_le _)

set_option maxRecDepth 12000 in
private theorem cellBound (i r u : ℕ) (hi : i < 100) :
    ∑ s ∈ cell i r u, charge i s ≤ hit i r u := by
  by_cases ne : (cell i r u).Nonempty
  · obtain ⟨s,hs⟩ := ne
    obtain ⟨_,gt,hr,hu⟩ := mem_filter.mp hs
    have := sub (i:=i) gt
    unfold hit
    dsimp only
    rw [if_pos (show ((K i)^2+63-r)%63=u by omega)]
    unfold evaluate
    dsimp only
    split
    · next zero =>
      rw [←popSum,←popSum,←popSum,←sum_add_distrib,←sum_add_distrib]
      apply tally hi
      intro v hv
      obtain ⟨p,h,e,f⟩ := mem_filter.mp hv
      rw [← e,← f] at zero ⊢
      exact point hi p h (sub h) zero
    · exact crude _ _ _
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    omega

private def rows : List (ℕ × ℕ × ℕ) :=
    [(0,0,258),
    (0,9,74),
    (0,28,42),
    (0,36,8),
    (0,37,0),
    (1,8,0),
    (1,27,1),
    (1,35,2),
    (1,36,0),
    (1,62,1),
    (2,7,2),
    (2,26,1),
    (2,34,1),
    (2,35,0),
    (2,44,0),
    (2,61,1),
    (7,2,2),
    (7,29,0),
    (7,56,6),
    (8,1,0),
    (8,20,0),
    (8,28,1),
    (8,29,0),
    (8,55,1),
    (9,0,74),
    (9,19,10),
    (9,27,0),
    (9,28,0),
    (9,37,2),
    (9,54,44),
    (16,20,0),
    (16,47,1),
    (16,56,2),
    (19,9,10),
    (19,27,1),
    (19,44,7),
    (20,8,0),
    (20,16,0),
    (20,26,0),
    (20,43,0),
    (26,2,1),
    (26,20,0),
    (26,37,10),
    (27,1,1),
    (27,9,0),
    (27,19,1),
    (27,36,2),
    (28,0,42),
    (28,8,1),
    (28,9,0),
    (28,35,62),
    (28,44,21),
    (29,7,0),
    (29,8,0),
    (29,34,0),
    (29,43,0),
    (29,62,1),
    (34,2,1),
    (34,29,0),
    (35,1,2),
    (35,2,0),
    (35,28,62),
    (35,37,9),
    (35,56,8),
    (36,0,8),
    (36,1,0),
    (36,27,2),
    (36,36,2),
    (36,55,2),
    (37,0,0),
    (37,9,2),
    (37,26,10),
    (37,35,9),
    (37,54,11),
    (37,62,0),
    (43,20,0),
    (43,29,0),
    (43,56,0),
    (44,2,0),
    (44,19,7),
    (44,28,21),
    (44,47,1),
    (44,55,0),
    (44,56,0),
    (47,16,1),
    (47,44,1),
    (47,62,0),
    (54,9,44),
    (54,37,11),
    (54,55,0),
    (55,8,1),
    (55,36,2),
    (55,44,0),
    (55,54,0),
    (56,7,6),
    (56,16,2),
    (56,35,8),
    (56,43,0),
    (56,44,0),
    (61,2,1),
    (62,1,1),
    (62,29,1),
    (62,37,0),
    (62,47,0)]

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
    ∑ s ∈ support, charge i s ≤ ∑ v ∈ rows.toFinset, hit i v.1 v.2.1 := by
  calc
    _ ≤ ∑ v ∈ rows.toFinset, ∑ s ∈ cell i v.1 v.2.1, charge i s := by
      simp only [cell,sum_filter]
      rw [sum_comm (s:=rows.toFinset)]
      apply sum_le_sum
      intro s hs
      by_cases h : (K i)^2-s ∈ support
      · obtain ⟨v,hv,l,j⟩ := cover hi hs h (sub h)
        apply le_trans _ (single_le_sum (fun k _ => Nat.zero_le _) (List.mem_toFinset.mpr hv))
        simp only [h,l,j,and_self,if_true,le_refl]
      · have e : (packet ((K i)^2-s)).card=0 := by
          rw [card_eq_zero]
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact h (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
        simp [charge,e]
    _ ≤ _ := sum_le_sum fun v _ => cellBound i v.1 v.2.1 hi

set_option maxRecDepth 12000 in
private theorem combine (checked : ∀ v ∈ rows, score v.1 v.2.1 ≤ v.2.2) :
    ∑ i ∈ range 100, ∑ s ∈ support, charge i s ≤ 930 := by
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
    _ = 930 := by
      rw [List.sum_toFinset _ (by decide +kernel : rows.Nodup)]
      decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 14000000 in
private theorem verified : ∀ v ∈ rows, score v.1 v.2.1 ≤ v.2.2 := by
  unfold rows
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

set_option maxRecDepth 12000 in
theorem result : OMA.R_oeis_a385409_R1_H1_R1.H2 := combine verified

end CubePairExcess

set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_oeis_a385409_R1_H1_R1.H2 := CubePairExcess.result
