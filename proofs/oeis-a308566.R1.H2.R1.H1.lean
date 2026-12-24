import OMAReductions.R_oeis_a308566_R1_H2_R1

/-!
Every positive integer through one billion has the required representation.
We use the earlier million-term check and the Gaussian norm identity for
n = 5m + 1. For the other four classes we convolve short residue sequences
of squares and pronic numbers in radix 1024. Bounding the shorter sequence
by 1023 rules out carries. This part shares the convolution argument of
our concurrent work on A303389.

For each of the 80 remaining residues modulo 100, the coefficient at q
supplies one bit at 10q. Folding the support modulo 20000001 greatly
reduces the size of nearly every shift. This works since 10 is invertible
modulo 20000001 and the sum of an index and a shift is below 20000000.
Each residual hole is covered by one packed explicit witness. Neither the
search nor the choice of residues or corrections is trusted.
-/

namespace G100

def form (d x : Nat) := x*(x+d)
def ix (s i : Nat) :=
  100*(i/(s%16)) + ((s >>> (4+7*(i%(s%16)))) % 128)
def off (d s i : Nat) := form d (ix s i) / 100
def ok (d s r : Nat) := s%16 > 0 && (List.range (s%16)).all fun j =>
  ix s j < ix s (j+1) && form d (ix s j) % 100 == r

def seq (d r s : Nat) : Nat → Nat → Nat
  | 0, i => if i < r then 1 else 0
  | e+1, i =>
    let j := i + 2^e
    if i < r then
      seq d r s e i + (seq d r s e j <<< (10*(off d s j-off d s i)))
    else 0

def tag (d r : Nat) : Nat :=
  let l := (List.range 100).filter fun j => form d j % 100 == r
  16*(l.foldr (fun x y => x+128*y) 0) + l.length

def group (d r : Nat) (small : Bool) : Nat :=
  let s := tag d r
  if ok d s r then
    seq d (if small then 1023 else if s%16=4 then 1266 else 3164)
      s (if small then 10 else 12) 0 <<< (10*off d s 0)
  else 0

def pair (u v : Nat) : Nat :=
  let b := v%5 == 1
  ((group 0 u b * group 1 v (!b)) <<< (10*((u+v)/100))) % (1 <<< 100000000)
def combine (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u,v)::ps => if (u+v)%100 == r then pair u v ||| combine r ps else 0

def powers (x y : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let s := 4^y*5^j
    if s < 10000000 then powers x y j ||| (x <<< ((10*s)%20000001)) else powers x y j

def spread (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spread x i ||| powers x i 11

def compress : Nat → Nat → Nat
  | 0, x => x
  | d+1,x => compress d (x ||| (x >>> (2^d : Nat)))
def stripe (n : Nat) := ((1 <<< (10*n))-1)/1023
def lowMask (a : Nat) := 2^a-1
def spread10 (x : Nat) := compress 3 (x ||| (x >>> 2))
def pack (x : Nat) :=
  let b := spread10 x &&& stripe 10000000
  let c := b ||| (b >>> 40000002)
  (c ||| (c >>> 20000001) ||| (b >>> 80000004)) % (1 <<< 20000001)
def unroll (x : Nat) :=
  let c := x ||| (x <<< 20000001)
  (x >>> 20000001) ||| c ||| (c <<< 40000002) ||| (x <<< 80000004)
def ticket (a : Nat) :=
  (a%32768)^2 + form 1 ((a/32768)%32768) + 4^((a/1073741824)%16)*5^(a/17179869184)
def fixes (r : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if ticket x % 100 == r && ticket x < 1000000000 then
      fixes r xs ||| (1 <<< ((10*(ticket x/100))%20000001)) else 0
def check (ws : List Nat) (r : Nat) (ps : List (Nat × Nat)) :=
  ((unroll (fixes r ws ||| spread (pack (combine r ps)) 12) ||| lowMask 100000) &&&
    stripe 10000000) == stripe 10000000

end G100

namespace G100
open Finset

def B : ℕ := 2^10

theorem base_pow (q : ℕ) : B^q = 2^(10*q) := by simp [B,pow_mul]

def val (F : Finset ℕ) : ℕ := ∑ i ∈ F, B^i

private theorem geom (q : ℕ) : 1023 * val (range q) + 1 = B^q := by
  induction q with
  | zero => simp [val]
  | succ q ih =>
    unfold val at *
    rw [sum_range_succ,pow_succ]
    have h : B = 1024 := by decide
    simp only [h] at ih ⊢
    omega

private theorem low (q c : ℕ) (F : Finset ℕ) :
    ∑ i ∈ F, (if i+c < q then B^(i+c) else 0) ≤ val (range q) := by
  rw [← sum_filter]
  let S := F.filter (fun i => i+c < q)
  have e : ∑ j ∈ S.image (fun i => i+c), B^j = ∑ i ∈ S, B^(i+c) :=
    sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hi).2
  · intros; exact Nat.zero_le _

theorem val_read (F G : Finset ℕ) (c q t : ℕ)
    (hc : G.card ≤ 1023) (ht : t < 10)
    (h : (val F * val G * B^c).testBit (10*q+t) = true) :
    ∃ i ∈ F, ∃ j ∈ G, i+j+c = q := by
  by_contra! bad
  let L := ∑ j ∈ G, ∑ i ∈ F, if i+(j+c) < q then B^(i+(j+c)) else 0
  let U := ∑ j ∈ G, ∑ i ∈ F, if i+(j+c) < q then 0 else B^(i+(j+c))
  have hl : L < B^q := by
    have e := geom q
    have hh : L ≤ G.card * val (range q) := by
      simpa using sum_le_sum (s := G) (fun j _ => low q (j+c) F)
    exact lt_of_le_of_lt (hh.trans (Nat.mul_le_mul_right _ hc)) (by omega)
  have hu : B^(q+1) ∣ U := by
    apply dvd_sum
    intro j hj
    apply dvd_sum
    intro i hi
    split
    · exact dvd_zero _
    · apply pow_dvd_pow
      have := bad i hi j hj
      omega
  have hs : val F * val G * B^c = L + U := by
    unfold val L U
    rw [mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split <;> simp [pow_add,mul_assoc]
  have small : L < B^(q+1) := by
    rw [pow_succ,show B=1024 by decide] at *
    omega
  have e : (val F * val G * B^c) % B^(q+1) = L := by
    rw [hs,Nat.add_mod,Nat.mod_eq_zero_of_dvd hu,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt small]
  rw [base_pow (q+1)] at e
  have ee := congrArg (fun z : ℕ => z.testBit (10*q+t)) e
  simp only [Nat.testBit_mod_two_pow,h,show 10*q+t < 10*(q+1) by omega,
    decide_true,Bool.true_and] at ee
  have sm : L < 2^(10*q+t) := by
    rw [base_pow] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_eq_false_of_lt sm] at ee
  cases ee

end G100

namespace G100
open Finset

theorem ix_period (s j k : ℕ) (hs : 0 < s%16) :
    ix s (j + (s%16)*k) = ix s j + 100*k := by
  unfold ix
  rw [Nat.add_mul_div_left _ _ hs, Nat.add_mul_mod_self_left]
  omega

theorem local_ok (d s v i : ℕ) (hs : ok d s v = true) :
    ix s i < ix s (i+1) ∧ form d (ix s i) % 100 = v := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at hs
  let j := i%(s%16)
  let k := i/(s%16)
  obtain ⟨a,b⟩ := hs.2 j (Nat.mod_lt i hs.1)
  have e : i = j + (s%16)*k := (Nat.mod_add_div i (s%16)).symm
  have h : ix s i = ix s j + 100*k := by rw [e,ix_period _ _ _ hs.1]
  have g : ix s (i+1) = ix s (j+1) + 100*k := by
    rw [show i+1 = (j+1)+(s%16)*k by omega, ix_period _ _ _ hs.1]
  refine ⟨by omega,?_⟩
  rw [h, show form d (ix s j+100*k) =
    form d (ix s j)+100*(k*(2*ix s j+100*k+d)) by unfold form;ring]
  omega

theorem ix_res (d s v i : ℕ) (hs : ok d s v = true) :
    form d (ix s i) % 100 = v := (local_ok d s v i hs).2

theorem off_mono (d s v : ℕ) (hs : ok d s v = true) : StrictMono (off d s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨lt,a⟩ := local_ok d s v i hs
  have b := ix_res d s v (i+1) hs
  have c : form d (ix s i) < form d (ix s (i+1)) := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right lt.le d))
      (Nat.mul_lt_mul_of_pos_right lt (by omega))
  unfold off
  omega

theorem scaled (x q : ℕ) : x <<< (10*q) = x*B^q := by
  rw [Nat.shiftLeft_eq,base_pow]

theorem seq_spec (d₁ v r s d i : ℕ) (hs : ok d₁ s v = true) :
    ∃ F : Finset ℕ, seq d₁ r s d i * B^(off d₁ s i) = val F ∧ F.card ≤ min (2^d) (r-i) ∧
      ∀ t ∈ F, off d₁ s i ≤ t ∧ t < off d₁ s (i+2^d) ∧ ∃ a, form d₁ a = 100*t+v := by
  induction d generalizing i with
  | zero =>
    rw [seq]
    split
    · rename_i h
      have gt := off_mono d₁ s v hs (show i < i+1 by omega)
      have eq := ix_res d₁ s v i hs
      refine ⟨{off d₁ s i},by simp [val],by simp; omega,?_⟩
      intro t ht
      have := mem_singleton.mp ht
      refine ⟨by omega,by simp only [pow_zero]; omega,ix s i,?_⟩
      unfold off at *
      omega
    · exact ⟨∅,by simp [val],by simp,by simp⟩
  | succ d ih =>
    let j := i+2^d
    have endp : j+2^d = i+2^(d+1) := by dsimp [j]; ring
    rw [seq]
    split
    · rename_i h
      have h : off d₁ s i ≤ off d₁ s j ∧ off d₁ s j ≤ off d₁ s (i+2^(d+1)) := by
        constructor <;> apply (off_mono d₁ s v hs).monotone
        · exact Nat.le_add_right _ _
        · rw [←endp]; exact Nat.le_add_right _ _
      obtain ⟨F,he,hn,hf⟩ := ih i
      obtain ⟨G,ge,gn,hg⟩ := ih j
      rw [endp] at hg
      have dis : Disjoint F G := disjoint_left.mpr fun t ht ht' =>
        (not_lt_of_ge (hg t ht').1) (hf t ht).2.1
      refine ⟨F ∪ G,?_,?_,?_⟩
      · rw [scaled,add_mul,mul_assoc,←pow_add,Nat.sub_add_cancel h.1,he,ge]
        exact (sum_union dis).symm
      · rw [card_union_of_disjoint dis,pow_succ]
        dsimp [j] at gn
        omega
      · intro t ht
        rcases mem_union.mp ht with a | a
        · exact ⟨(hf t a).1,lt_of_lt_of_le (hf t a).2.1 h.2,(hf t a).2.2⟩
        · exact ⟨le_trans h.1 (hg t a).1,(hg t a).2⟩
    · exact ⟨∅,by simp [val],by simp,by simp⟩


theorem group_spec (d r : ℕ) (small : Bool) :
    ∃ F : Finset ℕ, group d r small = val F ∧ (small = true → F.card ≤ 1023) ∧
      ∀ t ∈ F, ∃ a, form d a = 100*t+r := by
  unfold group
  dsimp only
  generalize tag _ _ = s
  split
  · rename_i h
    rw [scaled]
    obtain ⟨F,he,hn,hf⟩ := seq_spec d r
      (if small then 1023 else if s%16=4 then 1266 else 3164) s (if small then 10 else 12) 0 h
    refine ⟨F,he,?_,fun t ht => (hf t ht).2.2⟩
    intro hx
    rw [hx] at hn
    simpa using hn.trans (min_le_right _ _)
  · exact ⟨∅,by simp [val],by simp,by simp⟩

theorem lower_spec (v l k : ℕ) (hh : (v % (1 <<< l)).testBit k = true) :
    v.testBit k = true := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true] at hh
  exact hh.2

theorem pair_spec (u v q t : ℕ) (ht : t < 10)
    (h : (pair u v).testBit (10*q+t) = true) :
    ∃ a b, form 0 a + form 1 b = 100*q+(u+v)%100 := by
  let b := v%5 == 1
  obtain ⟨F,f,hf,ff⟩ := group_spec 0 u b
  obtain ⟨G,g,hg,gg⟩ := group_spec 1 v (!b)
  have e := lower_spec _ _ _ h
  rw [scaled,f,g] at e
  have both : ∃ i ∈ F, ∃ j ∈ G, i+j+(u+v)/100 = q := by
    by_cases hb : b = true
    · rw [mul_comm (val F)] at e
      obtain ⟨j,hj,i,hi,he⟩ := val_read G F _ _ _ (hf hb) ht e
      exact ⟨i,hi,j,hj,by omega⟩
    · exact val_read F G _ _ _ (hg (by simp [Bool.eq_false_iff.mpr hb])) ht e
  obtain ⟨i,hi,j,hj,he⟩ := both
  obtain ⟨a,ha⟩ := ff i hi
  obtain ⟨x,hx⟩ := gg j hj
  exact ⟨a,x,by omega⟩

theorem combine_spec (r q t : ℕ) (ps : List (ℕ × ℕ)) (ht : t < 10)
    (h : (combine r ps).testBit (10*q+t) = true) :
    ∃ a b, form 0 a + form 1 b = 100*q+r := by
  induction ps with
  | nil => simp [combine] at h
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    rw [combine] at h
    split at h
    · rename_i e
      simp only [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · rw [← beq_iff_eq.mp e]
        exact pair_spec u v q t ht h
      · exact ih h
    · simp at h

end G100

namespace G100

theorem stripe_eq (n : ℕ) : 1023 * stripe n + 1 = B^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : stripe (n+1) = (B^n * 1024 - 1)/1023 := by
      simp only [stripe,Nat.shiftLeft_eq,one_mul,←base_pow,pow_succ]
      rfl
    rw [e,pow_succ]
    change 1023*((B^n * 1024-1)/1023)+1 = B^n*1024
    omega

theorem stripe_bit (q n : ℕ) (h : q < n) : (stripe n).testBit (10*q) = true := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e := stripe_eq n
    have f := stripe_eq (n+1)
    rw [pow_succ] at f
    change 1023 * stripe (n+1)+1 = B^n * 1024 at f
    cases q with
    | zero => simp; omega
    | succ q =>
      have hz : stripe (n+1) >>> 10 = stripe n := by
        rw [Nat.shiftRight_eq_div_pow]
        change stripe (n+1)/1024 = stripe n
        omega
      have he := ih q (by omega)
      rw [←hz,Nat.testBit_shiftRight] at he
      rwa [show 10*(q+1) = 10+10*q by omega]

theorem compress_spec (d x k : ℕ) (h : (compress d x).testBit k = true) :
    ∃ t < 2^d, x.testBit (k+t) = true := by
  induction d generalizing x with
  | zero => exact ⟨0,by decide,by simpa [compress] using h⟩
  | succ d ih =>
    rw [compress] at h
    obtain ⟨t,ht,e⟩ := ih _ h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at e
    rw [pow_succ]
    rcases e with e | e
    · exact ⟨t,by omega,e⟩
    · exact ⟨2^d+t,by omega,by rw [show k+(2^d+t)=2^d+(k+t) by omega];exact e⟩

theorem teststripe (q n a x : ℕ) (hl : a ≤ 10*q) (hu : q < n)
    (h : (((x ||| lowMask a) &&& stripe n) == stripe n) = true) :
    x.testBit (10*q) = true := by
  unfold lowMask at h
  have hh := stripe_bit q n hu
  rw [← beq_iff_eq.mp h,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one] at hh
  simpa only [show ¬10*q<a by omega,decide_false,Bool.or_false] using hh.1

theorem spread10_spec (x k : ℕ) (h : (spread10 x).testBit k = true) :
    ∃ t < 10, x.testBit (k+t) = true := by
  obtain ⟨t,ht,e⟩ := compress_spec 3 (x ||| (x >>> 2)) k h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at e
  rcases e with e | e
  · exact ⟨t,by omega,e⟩
  · exact ⟨2+t,by omega,by rw [show k+(2+t)=2+(k+t) by omega];exact e⟩


theorem stripe_only (n k : ℕ) (hh : (stripe n).testBit k = true) :
    ∃ q < n, k = 10*q := by
  induction n generalizing k with
  | zero => simp [stripe] at hh
  | succ n ih =>
    have e := stripe_eq n
    have f := stripe_eq (n+1)
    rw [pow_succ] at f
    change 1023 * stripe (n+1)+1 = B^n * 1024 at f
    by_cases h : k < 10
    · have hmod : stripe (n+1) % 2^10 = 1 := by change stripe (n+1) % 1024 = 1; omega
      have ht : (stripe (n+1) % 2^10).testBit k = true := by
        rw [Nat.testBit_mod_two_pow,hh]; simp [h]
      rw [hmod,Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
      exact ⟨0,by omega,by omega⟩
    · have hz : stripe (n+1) >>> 10 = stripe n := by
        rw [Nat.shiftRight_eq_div_pow]
        change stripe (n+1)/1024 = stripe n
        omega
      have ht : (stripe n).testBit (k-10) = true := by
        rw [← hz,Nat.testBit_shiftRight,show 10+(k-10)=k by omega]
        exact hh
      obtain ⟨q,hq,he⟩ := ih _ ht
      exact ⟨q+1,by omega,by omega⟩

theorem index_inj (a b : ℕ) (ha : a < 20000001) (hb : b < 20000001)
    (h : 10*a%20000001 = 10*b%20000001) : a = b := by
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 20000001 10 = 1 by decide) h) ha hb

theorem roll_spec (x k : ℕ) (h : (unroll x).testBit k = true) :
    ∃ i, i%20000001=k%20000001 ∧ x.testBit i = true := by
  simp only [unroll,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at h
  rcases h with ((h|(h|⟨_,h⟩))|⟨_,h|⟨_,h⟩⟩)|⟨_,h⟩ <;>
    exact ⟨_,by omega,h⟩

theorem pack_spec (x k : ℕ) (h : (pack x).testBit k = true) :
    ∃ q < 10000000, 10*q%20000001 = k%20000001 ∧
      (spread10 x).testBit (10*q) = true := by
  let z := spread10 x &&& stripe 10000000
  have aux (i) (hi : z.testBit i = true) (hk : i%20000001=k%20000001) :
      ∃ q < 10000000, 10*q%20000001 = k%20000001 ∧
        (spread10 x).testBit (10*q) = true := by
    unfold z at hi
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    obtain ⟨q,hq,rfl⟩ := stripe_only _ _ hi.2
    exact ⟨q,hq,hk,hi.1⟩
  unfold pack at h
  let y := z ||| (z >>> 40000002)
  have hh : (y ||| (y >>> 20000001) ||| (z >>> 80000004)).testBit k = true :=
    lower_spec _ _ _ h
  unfold y at hh
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hh
  rcases hh with ((hh | hh) | (hh | hh)) | hh <;> exact aux _ hh (by omega)

theorem powers_spec (x y j k : ℕ) (h : (powers x y j).testBit k = true) :
    ∃ z i, 4^y*5^z < 10000000 ∧ (i+10*(4^y*5^z))%20000001 = k%20000001 ∧
      x.testBit i = true := by
  induction j with
  | zero => simp [powers] at h
  | succ j ih =>
    rw [powers] at h
    split at h
    · rename_i hj
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨j,_,hj,by omega,h.2⟩
    · exact ih h

theorem spread_spec (x j k : ℕ) (h : (spread x j).testBit k = true) :
    ∃ y z i, 4^y*5^z < 10000000 ∧ (i+10*(4^y*5^z))%20000001 = k%20000001 ∧
      x.testBit i = true := by
  induction j with
  | zero => simp [spread] at h
  | succ j ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨j,powers_spec x j 11 k h⟩

def Good (n : ℕ) : Prop := ∃ w x y z : ℕ, w^2+x*(x+1)+4^y*5^z=n

theorem fixes_spec (k r q : ℕ) (ws : List ℕ) (hq : q < 10000000)
    (hk : k%20000001=(10*q)%20000001)
    (h : (fixes r ws).testBit k = true) : Good (100*q+r) := by
  induction ws with
  | nil => simp [fixes] at h
  | cons x xs ih =>
    rw [fixes] at h
    split at h
    · rename_i hx
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hx
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      have hxq : ticket x/100 = q := index_inj _ _ (by omega) (by omega) (by omega)
      rw [show 100*q+r=ticket x by omega]
      exact ⟨_,_,_,_,rfl⟩
    · simp at h

theorem unpack (ws : List ℕ) (r : ℕ) (ps : List (ℕ × ℕ)) (h : check ws r ps = true) :
    ∀ q : ℕ, 10000 ≤ q → q < 10000000 → Good (100*q+r) := by
  intro q lo hi
  let x := combine r ps
  unfold check at h
  have good := teststripe q 10000000 100000
    (unroll (fixes r ws ||| spread (pack x) 12)) (by omega) hi h
  obtain ⟨k,hk,hh⟩ := roll_spec (fixes r ws ||| spread (pack x) 12) (10*q) good
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with hh | hh
  · exact fixes_spec _ _ _ _ hi hk hh
  obtain ⟨y,z,i,hs,he,hbit⟩ := spread_spec (pack x) 12 k hh
  obtain ⟨v,hv,hw,hvbit⟩ := pack_spec x i hbit
  have eq : v+4^y*5^z = q := by
    apply index_inj _ _ (by omega) (by omega)
    rw [Nat.mul_add]
    exact (Nat.ModEq.add (show Nat.ModEq 20000001 _ _ from hw) (Nat.ModEq.refl _)).trans (he.trans hk)
  obtain ⟨t,ht,g⟩ := spread10_spec x _ hvbit
  obtain ⟨a,b,hj⟩ := combine_spec r v t ps ht g
  refine ⟨a,b,y+1,z+2,?_⟩
  rw [show 4^(y+1)*5^(z+2) = 100*(4^y*5^z) by rw [pow_add,pow_add];ring]
  simp only [form,add_zero,← pow_two] at hj
  omega

end G100

namespace G100
theorem lift5 (n : ℕ) (h : Good n) : Good (5*n+1) := by
  obtain ⟨w,x,y,z,rfl⟩ := h
  have e : ∃ a : ℕ, a^2+(2*w+x)*(2*w+x+1)=5*(w^2+x*(x+1))+1 := by
    rcases le_total (2*x+1) w with h | h
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨b,by ring⟩
    · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h
      refine ⟨b,?_⟩
      nlinarith only [hb, congrArg (fun t : ℕ => t^2) hb,
        congrArg (fun t : ℕ => t*w) hb]
  obtain ⟨a,ha⟩ := e
  refine ⟨a,2*w+x,y,z+1,?_⟩
  rw [ha,pow_succ 5]
  ring

def Covered (i : ℕ) : Prop := ∀ m, m < 20 →
    ∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+(5*m+i))

theorem bound (a : Covered 0) (b : Covered 2) (c : Covered 3) (d : Covered 4)
    (small : ∀ n, 0 < n → n ≤ 1000000 → Good n) :
    ∀ n, 0 < n → n ≤ 1000000000 → Good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lo hi
    by_cases h₀ : n ≤ 1000000
    · exact small n lo h₀
    by_cases h₁ : n = 1000000000
    · rw [h₁]
      exact ⟨1337,31594,0,0,by decide⟩
    by_cases h₂ : n%5=1
    · have g := lift5 (n/5) (ih _ (by omega) (by omega) (by omega))
      rwa [show 5*(n/5)+1=n by omega] at g
    have h₃ : Covered (n%5) := by
      rcases (show n%5=0 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 by omega) with h|h|h|h <;>
        rw [h] <;> assumption
    have g := h₃ (n%100/5) (by omega) (n/100) (by omega) (by omega)
    rwa [show 100*(n/100)+(5*(n%100/5)+n%5)=n by omega] at g

end G100

namespace G100

set_option maxRecDepth 32000 in
private def good0 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+0)) :=
  ⟨unpack [68926011635,52475376715,104031367117,52152951571,18095585489,51748599801,438103755,138040238899,35382822727,137801855519,51740243811,34509649935,19038981346,86048700333,154626128015,17724401007,926363533,35252680533,35115847465,52221269975,86238490747,101906009,960569285,51818983917,18131919471,172702248697,35253465825,985825463,17974903983,855587097,69086407545,189890338129,86502857389,35044675441,69366666131,806402709,69398515119,69505072513,206454183473,418440029,52470939985,51691187507,34974388931,69625483773,86513766715,52273529085,24734945,86673406303,35072033697,69412766899,52026234997,87648425,51567224495,68793460299,51883104341,52346257995,17833993767,1201001736,86431578763,17727010063,17633460323,17198141677,17416766421,34753787503,155217069569,17358700893,17297752013,34670195285,52026610931,17384912193,377136209,68969902005,103196341871,120525073207,17211241827,51573764171,165456489,1103998550,17318455911,51883578185,189081283,1157245800,51795107011,51685008905,34435671787,51864569271,51692380531,17354759883,85992710927,17254654777,34507923227,34646033821,17230404807,68819392953,34544882053,60758649,68838168345,30317157,68777613543,17360817697,137269885,17316515409,103235258133,17333782263,51678448031,120343695301,17316907227,86053912963,17188294977,17324114253,68747563175,17303406609,17215328227,51609800221,17259466081,17267756093,103197902687,154734888149,85985102563,154720469779,17180822871,93521599,51598002815,34437629641,51543607961,120282745371,34386020641,51591186269,51606357155,154660570253,154632750711,17207560099,17190651951,48006623,51540821981,34398209605,36996599,10946365,51554092745,34370782871,17210738073,85915633253,34386773453,17207297267,51581453075,48824467,820643,17200907523,34400273047,16549127,120268162287,17210311441,30966237] 0 [(44,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good2 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+2)) :=
  ⟨unpack [52535337479,103868157857,17239931589,86082615487,51846575369,52447033719,69019399211,86855920115,120414697417,17724368457,18091357577,51700955021,51924692905,34364717101,86716859959,34795973695,34531833341,34460923673,824820645,34783226907,139387550120,51992717899,86772529627,17472057737,69176649939,17822407143,18162617387,17440305551,172678558673,18057639329,35318274915,121210936927,121034917871,17407046089,17965893079,17577437889,52498634619,120382026651,18087815883,17487621657,121219420575,25031597,54585011122,86588247889,51557691875,86222072549,189750295747,69445339499,68773507395,18070873707,69272492959,52249905455,51683028485,461398179,198962311,86601353479,394552301,19820113,17569539027,86627205597,34628855695,69610345163,52257996941,17200605739,34607064525,86785755103,17776528623,51786146871,86012978815,34456331575,119955351,34403901425,86093094025,524305649,17450287899,17212885081,17189422907,68778706551,218874113,17683585559,51828208617,51737901455,17271208929,51835282611,86015749795,103232318489,201172623,17248431261,86275752747,51719053925,17277757029,172036331787,51853395185,189163736377,51832947299,51613376495,154663919619,25698131,68910421133,51617832179,34522011165,51630938557,17218902257,86090451457,137473398885,4691971,120268134381,17360620137,17369662911,17214346699,85922026787,21075221,69341861,51560846341,126749627,17238593919,86642503,51654527767,17313924247,85999225399,120375477063,51558354387,34394180761,34389462005,39324399,68810441439,154659817499,21760631,51580471659,120304175191,34372061521,17228728167,17041701,9177251,34423669681,51573131111,17221551801,17249730639,32868187,34424357653,34364557325,85901019013,17183409963,85901018883,17232560913,14780061,17181410959,103097173543,51583747037,103108936991,154621673983,6260161,120296801151,154626949545,11765131,51556877649,103094519071,85930410999,85932868509,34372060381,34391720781,34361279703,6030493,51575390647,51569853111,85928575465] 2 [(0,2)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good3 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+3)) :=
  ⟨unpack [216234014,18144996094,18124842322,120537182700,34389456470,53428404491,68769903806,69657500878,34666015450,35162336798,69604640334,51955817396,69381325826,34782881116,68745084588,51627861782,17223982318,159977462,51657774004,19698628,86055518242,103094981168,34453654372,17226829402,34380484028,51564710756,17253860802,34361739802,85917075874,17187932318,17222010436,34374846030,120311054772,51562317220,138512729063,34408923160,17204151446,120273274098] 3 [(61,42),(81,22),(41,62)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good4 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+4)) :=
  ⟨unpack [35002310563,86879937547,51811939645,52000681015,34482485281,34841093557,34506207717,86644966345,51755537291,17766592611,171804282953,86369545425,86169173999,86446249057,68987694453,34525061181,31497237,17307964799,134779323,51560255735,68761587729,17260776839,51601378595,25759359,17290953957,17193143687,68795828519,103160644697,17207691659,51549243637,68758439625,51574801607,34370684047,34390868595,17180820529] 4 [(24,80),(44,60),(4,0)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good5 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+5)) :=
  ⟨unpack [17688029972,668982612,86874007432,154856585006,52168351950,878198648,34448472562,86199366800,17353799472,34790468960,35134623196,17511739782,86341086220,51851325836,53180490359,52527730752,51650393622,17802452066,51918007666,52088300144,34780637920,785631202,381578410,35341043446,728616568,51563197644,120481280268,463857072,47051542,178778322,946967730,51749973804,69134575124,1204547485,86641362382,86419954354,68815580280,121052706210,120977605242,17801661984,35166466070,69612472054,51698361704,206276644302,18278277721,85957926868,17709156408,34814152456,69169958064,98818128,69399583836,68924459926,34413988188,120606668982,120556370502,17373444972,466093880,17471513884,34652823410,68771654960,137476450674,76032038,17198720064,17254982028,120284652078,86144684168,17226145638,68743864228,103553918,51556620904,142709608,51694243744,86006010820,51662295604,4069180,51552294100,85911802760,130386794,17228206374,96177218,34488157290,85923336028,85969046838,51656098132,34447558948,51631589060,85957675660,51562941386,85941291550,17214343632,17244489468,85943748740,34415019916,120287660302,51562776896,51602916796,103153926534,26183780,17212606416,41125608,5245042,120285529982,17232299304,2590700,17232266316,36701738,68739761898,17212638594,51550488210,45056898,17196254724,34362361308,17190585732,51572114426,120293294900,11142428,34401255856,17209361364,25559958,17040438,17197040676,17190487146,85925954204,13894584,51540001786,17209360844] 5 [(25,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good7 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+7)) :=
  ⟨unpack [17604997278,69026248144,69316437166,17365924056,51969617822,31914616,17511707622,68958123738,61045216,186742662,17948528474,17360189234,17619021032,52259247380,34685383210,86052108068,18155118414,18071107598,52515347864,52147707804,138260038972,35239180712,120836252112,69456318634,275444314,539812812,51751351100,86122623724,86601323290,120486458022,52504369534,85128466,17985389496,51907062776,51757936944,103131083754,17593624812,86868689470,34509910570,52383758480,34981074646,17842360676,1455613907,52077747422,18094955722,86831828470,35165255870,234712026,17453246476,20084243591,17436338172,85974281128,120546223630,85934140268,51862758200,51668805934,86625402272,51792012614,34898531100,103271327244,349003566,380296514,69435078960,17593979964,56975066,34684589572,39377516,17822199434,45962866,17184020042,120439753282,17607242226,34957362112,68952702668,34438824722,34819873998,17566476528,109786534,69062304978,17590851654,34378659328,34406871462,51595751176,51834593162,103079652998,68918093544,154641673328,68936474556,34435835738,137633538046,103154656616,51790649040,94938016,103209705554,11051876,37823128,68836204128,154779817730,103303285268,85905152530,154763726728,17368516424,17362616384,51558028694,68734457236,14488806,5444660,51670223220,17270213846,34499363266,17193013252,34430553236,120260955740,120276684080,34360167162,8424076,34360167052,51540855146,51549505662,3262285567,34389657502,17206019978,103080462298,51583452596,103130367092,85909735100,51588825714,68728849954,51584893304,34393752182,17204020164,17208476468,51552257040,17191732236,17195369428,1901616,85919433514] 7 [(1,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good8 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+8)) :=
  ⟨unpack [17241930327,86132062047,17780892463,18167431307,86786911319,1876541154,51588821261,17987975043,68735257573,11051715,51672422945,17348332063,17242985201,128516295,137484208951,17632209,85959182597,17271652851,120321115841,68723607445,17230364863,18255447280,34381300781,17188979859] 8 [(76,32),(56,52),(36,72)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good9 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+9)) :=
  ⟨unpack [69379578830,537781874,52263932966,154626685026,17569836282,103158674664,51555333132,350907238,1428286041,86575696278,34534582766,894011750,12830582,34823576010,18262106713,51695586350,34403488316,120272326852,17254583792,51602525404,85948499998,34438218036,85953742432,17229513746,34375304596,51574834130,68758143378,85925561248,17209852662,34377565062] 9 [(89,20),(69,40),(29,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good10 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+10)) :=
  ⟨unpack [172483140583,293107269,363721585,17727744101,17202412307,68763384533,18071797161,86313529477,85963733657,17665485871,86336728839,796118327,799034499,17450038551,605544805,120437602111,103956331783,34988646151,1013024757,35032390181,248378555,68865783493,120887827881,104028186479,652892829,68723177229,52520915621,34436019681,85917955603,107509063,805454863,189791452377,175010757,17694581503,17532709997,35228988481,154725249725,51602125605,86022812249,52004676731,51761377181,17882565791,104863550298,1459709716,85975134209,34846695353,748927967,51674212051,34938572195,53275606716,17234519097,51699769495,52075447611,17701521081,51821827341,86491542643,86523489693,52254837915,155095023709,14407145,1111446708,17509272363,68942548885,34951669825,137745811139,18326015290,68768386265,68966958045,103317521277,120374019837,17306109527,34701686553,17392615097,85955953283,17182735707,34517268967,190205824428,34381117627,34462217981,251014823,17610837027,51979092791,69077933383,86136171079,17292734591,103444224141,218868155,34403627005,86230538473,17379338043,17351813237,121420819272,17205439539,189076447417,120409401131,51725313131,85903780435,17295451527,313230499,154882675265,1240406954,34377834581,51737105411,51619536079,1173658590,17242758261,17316583473,17416193193,137640119869,17341977587,17253669363,131863685,17278571907,154783943823,68862480443,34397754693,86033927769,17326247033,51585881195,120277570695,17220637621,51671731351,139723702962,103112380993,17330340247,17220243703,51623071325,135539,17228599357,120316071865,17252191867,51593088901,51597414079,17185345447,17192718183,85943651929,120340581177,85972487023,34390936981,17292329903,85985823037,51609963225,17270704073,17286923033,85998798175,120358667255,17186819007,51598166241,120273242591,68766500921,1115719624,68743301295,17183541507,120307156671,17243931679,15861875,85937358595,85964620549,34424357491,34423964143,34416722835,19793705,51541575547,34361443877,17201890637,17182229973,17205822597,37192473,34365867307,17220239817,85914649799,17181672699,17187046631,34364294385,137470640505,68720624741,17206477557,17198875549,51573424205,7701473] 10 [(4,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good12 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+12)) :=
  ⟨unpack [70744877,17498174823,17200806663,34621978363,18194437651,122108530942,69032178983,86643889363,68897962209,34408167963,68740676099,51737982881,120569689077,35371028143,30341381,172652707815,53704857,253588611,86383094177,34384443407,229995737,17254512521,230093885,290812413,18069894627,103083210467,17722434459,34889065447,17993745249,86889628163,849296387,138221406081,17242584333,17742225237,69573195575,155008035233,569040209,178876577,155563103121,52476842947,35295138711,35091171211,17832399243,185658959,51823995521,34891815925,52268451049,551475343,86638673827,117533525,17444038527,35173904141,65334087,17970016983,215934851,17491616753,17894129079,68963492839,52395543775,86500525573,17804475577,17448491229,51654220989,34879227057,59693721,17524510539,103800800297,17595579927,179260289,154652822763,17537482803,51557518415,120293608307,34547746843,17616253239,85927085343,17339990517,18282201610,69148811631,137526688299,86284476419,70053637640,17224480537,51898818409,17582986819,34518544701,34463887367,154713927533,230860689,17488322263,103471843539,69025733679,51770729501,154796336421,43198787,17331037543,34427020837,51696180951,68887812961,86025379323,34493373607,68875000489,17321499529,68965797101,17183579323,86068204589,68904717975,34564637527,103169201517,17301541603,51710692275,34434389407,34457326587,137467041339,34538194721,51689622421,51632083157,88412417,121457740912,102174287,17302358973,34443399077,103099601159,17295935889,86019180355,34436844697,18026231,85900037413,51564055685,51542133479,51569789515,17203366491,17252517441,66389765,17244129097,17265492203,154669712925,85978677793,154665420211,51557206327,17202350257,85957739937,51548719271,85936080763,17195796477,120265541643,17213851399,34371307497,22218447,137442920065,34400568421,120307647173,51579618305,68760536015,103089767841,51544622461,17220436513,17198253167,20120653,85933621823,51576340785,17191568411] 12 [(0,12)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good13 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+13)) :=
  ⟨unpack [34952963146,34816158996,68836423674,17913598578,103152515036,51768718244,52131028760,51632304830,120277069896,867412708,34564762540,86054791630,778929088,154768354774,86047991584,51860442194,51689398706,86168963800,137627965410,85917310940,51619830560,68938072790,17256420606,17244460398,51596889110,17225845024,51606324416,51543246784,51548882600,51561104946,34372290108,17202677126,68761780770,17216930046,31195620] 13 [(41,72),(61,52),(21,92)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good14 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+14)) :=
  ⟨unpack [52196302565,51626932181,104008526957,103458040861,13890195,541217867,51774738719,271599175,51818119451,17536223487,68968485151,17360721103,17335193891,34385434623,103124276771,34522270225,51639848921,34371375961,17335321803,34370884345,17291775267,34442809175,17188884337,85905378475,17219193731,18876849,17184425943,51560416859,32376143,120277566867,34365638105,32211973,34399715565,17197564967] 14 [(4,10),(64,50),(24,90)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good15 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+15)) :=
  ⟨unpack [18011703574,121282826366,18066489062,195131584,954674744,19724333339,17341839588,17455707492,209549114,17851145154,14907734,18182083854,34815535990,52332284552,86111221050,120800502912,69699802770,17717846742,34677911410,86688744960,17436864692,17704510054,18157076982,34445030326,69336652138,970392304,18149704582,155278037934,52464787454,52496992936,17648378682,69250014626,52465801062,17494927806,35039169760,35103261398,52119525020,17749563134,189705698954,34987756748,826092132,17993739548,35215285490,9528802,17321124934,51730800564,287398022,52183906246,288674594,154920209430,507427378,86543638008,17610520842,120731513422,17743944486,526066734,34915391272,88818632,51924218090,1148011045,155095340234,68865799826,34746703390,69170923744,17562769694,69089433906,17203147084,17504834538,137799718,17189219004,17235912444,86164444850,68789412828,91267682,51792220784,17437495402,51801820916,17231552818,189022540408,51604004942,68460554,17235222416,68934504330,188992783016,68739865410,34548387722,59316328,34414040122,17356226708,51637325650,171832020418,17323296272,17284369586,120319446716,51671893140,51564580840,88148902,34428620076,17258842854,103194460988,51656982706,17239313326,17205726446,17281090806,17281909926,51571231782,51631653764,103166542094,51584338142,17198123508,121364187441,47646760,68753361098,34385627268,51565725770,86986917987,85938734884,34372519868,34382972610,27854392,85901870828,34378253728,3573230,120271045948,69798528329,120296505972,103098123318,51548030006,51572441560,68752539928,17209426372] 15 [(25,90)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good17 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+17)) :=
  ⟨unpack [86821976038,18012588334,35315527422,17444370042,51685521694,103726604002,17482282188,34434218470,17995680072,52111631580,120499336626,17606798658,393768500,68736907114,17445188302,138047413536,571334764,34454533418,86760110394,18013109808,86877538912,52520388040,155037231250,212726026,51813314182,206539576806,18477712,34380444226,105640322,69655565298,68750012694,189543601568,121196480958,18006553848,34626202346,35135929878,86513177502,86247728728,17359170442,35204901668,52087084984,51908862926,87088819147,52277951922,17262045544,17537982498,51838836630,189117094566,87299741493,78798108,69988799779,69358201436,137568964234,34474018878,148390052,72106346,34609674610,51832271830,17418956862,17521583148,68838863510,51733179934,17310002772,34385538140,34685850148,69016229564,17442117478,86024101740,17432285268,17407626,113875796,154768119204,12818700,120299296268,171798926010,86055553770,85992804862,102993892,17307536502,17208939166,137532542720,51678775442,73928790,86043755752,2986400,16355528,85939556362,34405846538,34398014272,34361150302,51567233596,51545901614,49776698,51541150154,51619660286,41912408,85975728358,3279104,59344120,85914290268,120303912462,34377959206,17183016672,17231348502,85913863784,85931689230,26084730,103100286398,34409906566,68757357604,85944173304,25658682,51584041390,36799272,85943648300,23856202,17180918976,17185342624,34393391510,17190749194,52645069275] 17 [(61,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good18 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+18)) :=
  ⟨unpack [813714407,17575833657,35062568961,189204394723,86839012609,120600162471,51541210745,68801787253,743591037,138324617485,18007962963,51700067671,19561535284,34775116015,69207987691,17519224253,34708758457,137707267687,34586364817,17309735109,17331786591,17303341169,103943027,41029105,34415053833,34436514191,17234526819,34372454071,50168433,17183016111] 18 [(56,62),(36,82),(76,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good19 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+19)) :=
  ⟨unpack [86205887874,120466536470,189099472498,52361610354,155492071526,34746592550,34732961092,86128554454,103311568876,17897179986,86250315378,17533943202,86209642120,17338643432,34656948610,34411814298,51744376846,92443544,103092622268,39260768,92999028,120282189170,17211002142,17228172174,17211132444,51561695796,120267901072,11995002,51547277012,85920777774,68734354890,35816300,51540559056,6587514,51546457116,9765860] 19 [(69,50),(49,70),(89,30)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good20 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+20)) :=
  ⟨unpack [35347834075,189984442987,741561807,189884445849,17343412629,68978931475,69740433629,52454406291,210729023,69530635043,121204682631,1004345587,120395233555,17413666451,86583237205,34792861107,35226599105,103200552957,18109247547,34814651177,137807458197,120446449077,51967388639,69579881595,121139574693,69957139,17337087077,189100967,526082965,17980539891,52068573875,85901243563,138397552819,121226299061,51962898341,17189630783,35098806695,69400088861,728582839,35275186751,327347005,52321796517,520675155,34774115843,51806825579,138224647825,86573403685,85910974267,52019420691,17484310419,103932143051,52212320119,759740827,86188680517,755971167,87067059992,52157039991,17525823863,17487321663,155015401559,17594895369,51970755261,17295300627,34675052581,17430958547,68936979219,17475358437,103789301549,52204700181,17497408889,18891772378,17793849297,86487271909,307050853,17381899439,17204855003,189194745003,17252531993,17645243723,51763917227,17231165289,51980570595,86343093759,51917004575,68909609239,85949068109,51592999609,17216221831,69061221523,17446675787,120624583425,17421214829,34382097911,154932811099,34718679325,17344439777,17532617259,17213860297,197435837,51568519295,34568871127,17383759127,17283588879,137578881307,17478125823,17329200957,51721050951,34549209211,34413944935,17301839233,34525615401,51598498831,217090763,109254039,17212708767,17309798959,17340500423,85968064849,17189376609,51609800441,115640765,17191833739,51600363109,85959806385,34407091803,68836198035,68820076641,34392411481,137467694341,34381696333,154626853821,105022057,17267754713,68744285145,85903575967,51545574245,3082925,35502130892,103103629709,51573328159,69861868960,17193273741,51606914139,34393983013,17180428543,51610452735,34410104401,51569002481,120326914743,51577423679,51591284105,51592594691,34421015083,58130795,17202873873,33752373,85940438047,68740351419,17499585,51584500337,17196549441,17212048407,51579880149,34403713441,17182393717,34364884261,17221058963,34386510741,34364785855,17207952207,9471055,17205494563,5047365] 20 [(64,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good22 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+22)) :=
  ⟨unpack [120304433997,103852823033,161085911,34427501303,379581087,69319681099,103780178387,121006478397,52430617845,34506963145,34550708125,34925733193,52365903665,17199135069,52554990089,51848704807,17184192717,52116087587,35311560535,34605233261,380890901,35342227987,68876236405,189669429943,52472589477,18089390657,206435521,51635058239,68905727095,68778718783,35330201711,17580682247,371748221,17250940363,54223266520,51893792201,103289844361,35315653193,34720476337,98595901,137550787567,870036755,195981761,69156202351,18043909323,120685619001,34818090213,62780029,496132579,17912842673,86666396779,51583775219,17549912321,17263227163,457564967,22278323,17214893933,36533530456,51985505957,85974477697,424828683,86406191297,51562801707,121136841525,34609685533,706853675,155300675155,137599935559,86672118229,34671317467,51615880817,17659312277,34392264645,172408706273,103588179251,34811654351,85928560753,103543613721,112181901,17725231563,17726049833,17184997517,302789829,34390949475,68890277523,34820853243,120351077985,51608696171,51861628359,68873761035,118108673,32386801,35801860402,17482748883,68964949009,103352244009,17381990153,17469279791,51801461315,86177319649,51670130471,51811290125,14393071,13213307,23436329,86098676869,51647485637,84678203,17271854479,51636834979,34536948837,51671731507,68772303623,51691881019,55152387,48992009,34344827,5345251,51664651085,17237773721,25693753,34460764137,85944929543,4460015,51568807285,1281333,17213656137,85997094199,17241868771,17273029983,17197665213,17210411841,17253795657,16878379,30018095,34432714225,85958035413,103158743661,103147734177,34434188035,17250517507,39946013,11634761,17245143759,17240687317,34422391255,85933000327,85961048569,154654606091,68772299823,17184163617,9668361,34395227567,23725643,104163346088,17187833493,34402599797,85938111439,34392212611,17827121,17210245839,68729046063,51575095531,34367833093,103100580661,103088489413,17203823287] 22 [(0,22)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good23 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+23)) :=
  ⟨unpack [34858690972,17393088066,103702912472,17888367596,35254351072,206992742160,120636369868,120285525180,18116321504,17436569114,52216647496,51872490470,34494966022,103081228898,17474986866,137643368260,34438325718,17385427694,17199075726,68742188794,85915274772,51545935310,71501622,85930084900,154620069144,51573720314,34385233216,51561825400,1085867127,7636054] 23 [(21,2),(41,82),(1,22)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good24 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+24)) :=
  ⟨unpack [69287503051,51983640995,365259947,17218237251,958988289,51893164937,154775107935,189293594543,17511941519,34586662375,68753365145,51701123701,68892131465,34370523663,34407092505,7900337,51557600077,34360068531,34392017081,35423649,17188193913,34379072991,68747330829,68741432523,18261967966,1102545556,34384806635,85903442977,85904229359] 24 [(84,40),(24,0),(44,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good25 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+25)) :=
  ⟨unpack [35055983452,207364786291,120469059676,52525900514,51841889534,521529642,189231133462,69217544818,165312454,290190328,86721578688,162559722,18041814566,137859460336,335704330,86000138050,34864392018,103636263776,103388803488,17891087386,51558872906,51542882084,378826222,68915852280,52464560750,52013950822,17832106116,18114422304,51953396426,912894990,51753415304,86825870860,847526360,86467141018,51611464446,34503520746,153514340,68964183430,89813198,18106944598,86505574990,120538523712,17671641918,51902538342,85929650712,17291962454,35214989348,35139628948,369778240,17615837646,120524527298,120550708200,17878488234,86501468790,68840738446,34779151630,120554407116,82428842,189093264614,51896758474,34887273520,481661914,17605989946,315205754,154991302624,51808543266,51733833350,34484266698,68781746316,120584276210,86063194730,34483446598,68880048276,154731945954,51752833790,68823423920,51687036974,51782485356,17370976218,86007715834,17385228998,154775196164,120334194782,17045908,83367204,34514799706,51723109292,51692538920,51637882874,51687032834,34391691968,34375307988,34372850288,17234890566,17311597064,51572379362,120327081118,42602018,68811196078,68760996780,51635028480,18347557321,85950859404,34383464950,17232136134,68781966824,59115074,51572344934,68944574,68753032998,17246290062,51603571250,24741652,34385921680,120275469858,17232429076,120287659246,154631667974,34403123650,51581944196,85929624532,51566609444,17194517672,51558843456,85931295390,17214832882,17198449548,51542852644,17209197084,86991012677] 25 [(25,0)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good27 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+27)) :=
  ⟨unpack [51822163184,17957703354,52553352704,52077586022,544564602,35342850690,97187726,17977526594,34864293850,86037853918,711677152,17266308996,51879538916,52118741476,17230395282,68919293168,69534008648,121861652,125007098,136803508,51999762494,52223595606,68859524100,173720253973,175829826,131396618,17283642222,51547567094,355036106,17805006974,10023826,10285946,86752703690,373516596,138309840494,17392791084,154885123104,281635756,86359335322,17843146532,189870408466,1101491521,120575714940,17319390006,35244513266,85980048250,143092136,731725004,39281846,34834010332,138035412394,92100976,52063846046,68814588058,103172851466,69313430194,17639713308,17584792614,17613788294,51822636082,60601856,51994329674,17605267206,85924688314,17381664558,84847698,51582774394,34396646066,34417485520,17234339304,17253999446,68822442378,221026094,172044484758,34938640,34553107736,51664165130,17260419438,17286633368,51590797332,28219386,163122612,51589616850,51691195040,6329246,40931708,17322115662,34366852960,17283352818,12226332,17730836,17269425998,34401094620,51577031594,6982746,34933640,17208249012,68781639618,17210706442,51607536926,120277338400,34379434276,51586860894,34377336920,329876,27821856,16156552,29951698,85929690478,4785520,85925593908,34394374280,103079937014] 27 [(25,2)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good28 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+28)) :=
  ⟨unpack [34853678083,35372308237,17518654389,69406906919,984258155,633658477,68976341681,68874859683,51997010055,51855290137,86571537065,34473730051,51974966889,120685923605,120483818691,34746993673,51563896981,154751637131,68926341609,34481574461,85998899893,51593548301,34373538067,3346497,68722035961,68800022521,103145997899,51561433031,51608191007,51549636379,51548554967,120262788583,17202742537] 28 [(36,92),(16,12),(56,72)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good29 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+29)) :=
  ⟨unpack [18138017326,138093026614,103606282158,103764056084,276296464,155224891144,17316345378,35138947162,52464327234,103432480226,86396132338,172516161978,68920662026,69029970434,51883685204,17509000388,17530985782,17356823216,68794817916,44272994,28544474,17227025628,17206217958,17796318,87523424,17182493236,68790256828,1136002449,85956363732,59081250,17182492312,17231642812,51543016952,51565954252,51539608600] 29 [(49,80),(29,0),(9,20)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good30 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+30)) :=
  ⟨unpack [172691537229,172488645375,86307402049,18128580807,121236203475,51543538419,69303002405,121092032495,103841812943,255751669,597549743,120424658967,69271709265,34436675707,51639384029,120952051341,52443099555,34489267597,34978651341,17855796907,51630470591,14415365,1963495,120982622273,463333239,17454886827,290483839,17246221161,86791040129,18942972022,190777472108,901784813,103517414557,69438818665,189704553019,17568097643,69633446499,86167415135,137456807149,52245939427,155270269811,52258127231,35116037413,328982039,17871255371,51953387945,86108656429,68812133415,51959940095,17369681553,149278583,17854628127,34973131065,137865575769,155212981039,52037432215,189451316053,17210264033,51819692255,86171074033,17243686067,215629547,17497306763,17584467117,17528270423,86279858443,51617839875,17364170551,137616143905,34478339335,17622632837,154936418805,17487863681,68764708681,34507434937,17509914117,17425604721,51865064271,345869183,51766107461,12461833,51654697911,53224805,17496900159,17446081481,34370200375,66691643,171967519083,17233355123,154818450969,86134852643,34485312087,142186589,120368273971,17240398567,51707350529,103231392951,120416766761,68858908011,85923730537,51605541275,17293478853,51623235231,17325752933,52683149006,68764929795,154731775595,86017934977,116130899,51635030261,34446379535,17265461763,85915962753,34419346275,51602262725,34461549387,34363902961,34416888025,51565169317,120274815653,51566446919,34422392377,68786455803,51542460725,51560319171,34371766381,17249730747,68740941771,34399684255,120303224277,17225975147,34410693793,51594658667,16353059,68779082133,34416886045,51541051049,34408235623,17216799807,46661905,85903246747,68750672929,34378745023,17215095579,17191404783,85900788977,103106872231,51575882221,68733207653,17189700669,68749591173,68746314493,51566052085,51559007051,17192059817] 30 [(24,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good32 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+32)) :=
  ⟨unpack [17916581549,35077806277,86839701665,34772545415,378990891,69495639859,86752543485,51720583097,350712221,424209879,17773847027,17986536829,69548949875,17624656383,6518391,69636533549,52514035169,52229002431,156065066162,86059185107,284356671,17907404359,52274056451,206265311871,17833186989,355036291,52174051335,104919891,17785215523,86217649129,34812388567,18119726721,104788415560,104013533723,78311513,52361639765,154784558633,103595072859,357131941,69062813373,103922608303,403398891,17261882259,189800290411,206257181557,376757561,69261414485,17726230113,52283354849,51788207975,120447882771,86594458569,17530439243,154777371555,86141384773,68942739625,87243101,62961091,34648009165,20813843764,17217138761,34483809731,17547596169,68828048205,76360639,17307740631,17380615487,51561277445,51835896959,51831670231,68742324881,17400272327,17200390597,3612241,45948181,51744772175,34414861293,86045529453,17372839,34367542447,17340465277,17238266271,34516271503,68798549625,34415513455,103159860647,51669435969,78023875,17289873549,51631917707,7114491,16846441,85924810255,63245089,34376191303,6229349,17278108863,52641926148,137485257341,120341431897,29395761,51580177061,17206119227,18255809380,34414036993,34417477383,85908588847,51590006481,13961445,17214670761,7506041,103109134233,137467201339,17189111871,51593282831,29034305,17187801051,2199258282,51546589091,68749395625,17233150947,51550684941,722641,68759225525,17191569021,120306172655,3737163,51585385247,17211753693,34395849755,17217127239,7112011,16450801,51580797379,17202742363,17218601499,51571622639,86977905814,17213489717,18274812838,17213194601,85931655383] 32 [(0,32)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good33 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+33)) :=
  ⟨unpack [121276569372,35238690998,17385945054,86527303628,52425276170,52483435292,51596261342,917877048,52431173402,17510297844,17881879922,51981609710,459827352,230290112,154929852138,646600250,107769114,34568038680,17817257376,51708417236,33144108,438672090,17325239268,17221529308,390301208,287284730,172008118622,86012987290,51630574286,78875452,51565530684,34424981412,51616646336,51612714356,85903640882,1100613487,4163510,63439178,17205790456,18257151331,68734256270] 33 [(1,32),(41,92),(61,72)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good34 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+34)) :=
  ⟨unpack [105151025,17605226367,69119274233,120855616827,86839795423,52077025299,585514245,137606714941,17746114467,34699721821,103571363223,455575693,17517347493,51756375185,105122375,155702561668,36408097,51632505025,34422491125,17247863911,34381989823,34420163433,68782522971,17225581641,17212605839,17212114263,17199007263,34364294777,51580863477,85919008167,120285136065,17216045909,17217880801,103120634199,34363802747,51545998429,51553207235] 34 [(64,70),(24,10),(44,90)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good35 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+35)) :=
  ⟨unpack [34762060156,315716774,51880063904,18159707388,51804698204,51891466966,18296797711,52418526900,35181873320,882458038,683858494,858046712,19269976311,278852600,18100466046,189918421498,51569195036,86292491664,478111508,17491914498,34920423298,852441320,242315344,34927107550,121224333516,35262900386,120284967660,51935635442,414377568,18125851686,86688709892,819672270,18091380972,519527080,691717400,120829169832,69048393950,52395316854,120874551762,52342497536,17593750064,103820239746,189446406108,69446570148,195777760,17899750266,51818712260,103766985476,17434888842,17396321314,503657318,34704146548,17809999254,337690338,428944058,17698980108,17586362484,3588560821,34634638610,120524971350,51868503470,51621996184,34365712242,17372617978,51757258906,154680336690,17267335056,51625139422,51785435240,57351122,17346892448,51637819496,17283323478,85974226760,154654513108,51731040206,17202615546,34494549340,17350427744,103138923152,17256616308,85948961092,51604557830,17222635764,17248587662,122848054,51542134386,17248848744,19991648,17219357614,68748610578,51641647484,17188686766,51609798710,34367506886,68800905336,51594823452,51586205650,20777274,17201793326,73860014,51542132940,103093700708,3573800,51545671592,68733044608,85915141994,17230005384,85905311594,19990262,36210092,154647724534,85916190232,51542787650,17231282286,17207067924,34369635756,137480962446,17205888186,17225547786,34401845568,17187800208,51562873782,20480928,17213194322,17200907022] 35 [(29,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good37 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+37)) :=
  ⟨unpack [86432541128,11959128,51541834574,17672596572,86925905524,17318705412,137847664634,65534426,189025384128,155515107926,51578010050,142112896,36415578005,34741416030,17670203898,351302006,449735776,17517146616,86227284530,86383913002,34746297626,594304700,154796848166,34667523990,34517152742,34517971582,35159392712,17224037256,189220121692,17394069622,103383035212,444458532,34833327070,17210569332,34557292282,178777574,787463370,194112792,120440253142,17870079348,35012233600,515397022,51938450650,69044133528,155206306270,51685352432,302634404,644258,17766029628,93210858,155213632008,86285759842,17459297544,17600490472,116539070,34652927080,120587694192,308654308,64337136,17538750396,154680962464,17423900556,137594020564,68801504760,34580206,69005479870,27369306,51720754526,63544228,166564952,17294956576,17278540042,34491733572,120476239890,69830318577,17270413298,34516767340,103134009116,157289844,4068488,103174115522,17270411408,34513846962,17181053292,85964754718,85998045652,34483340030,103089966838,51551801014,51541937720,17230203512,17246291994,29329964,17267949758,17188620864,34419639812,154675446500,68759029446,85901706850,18259117567,17187309046,17181050312,17215521748,51584532940,34398929666,51540657312,51575390642,31556232,17210540702,30802584,13894676,17205691098] 37 [(25,12)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good38 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+38)) :=
  ⟨unpack [86917879435,576611963,35192816401,52165598657,86259920525,313684087,51987604879,17904585591,51541209685,86687367153,34388699833,86302014045,17441634067,17396513181,51717315035,85918228719,68877294003,155804406280,17297051343,51643911767,17184166171,17212083159,17242655103,8882693,51559631091,17303589,34419245827,34376877763,120260494701,17222336973,68730225939,51556517069,68722459945,17205527559,2167210938,35437347880] 38 [(16,22),(76,62),(36,2)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good39 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+39)) :=
  ⟨unpack [155186554214,18027561924,120621167012,103232927706,17254774632,120741783806,841528744,86837332012,137709447332,52068800842,86352682300,17783639262,35216103112,51712803830,34645947112,86039111558,154878647440,51595125516,34503596620,17371399986,51690802702,34370393326,68870506580,100207140,17305371276,120783082,34431632332,73171598,51592987586,17226563712,51570737744,51543999482,51545801702,85908849608] 39 [(29,10),(9,30),(69,70)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good40 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+40)) :=
  ⟨unpack [68806081289,51965030531,52763589138,103407219941,51922694777,18082380817,68922341581,103125678857,52427701985,86279778937,34557589687,474967295,34726441553,34496248093,833275559,35270768351,189179589641,36239693,52186537361,86424774407,17962683461,69192477313,52314983471,34399811467,17743569647,232977469,325546105,86832699,17207326277,35139930145,86253563227,52433596625,34885427821,105589107714,86197235155,34663263637,35225940595,189184699439,34557095761,69170946975,85966287029,120801909853,189543568933,18906108166,52190302325,69160722891,18048951907,18417609580,612585689,52212484359,86620979119,51853878197,52390993575,34789579921,103107586049,17288095297,86336296747,121075570347,86651772639,52286791241,34582648157,459228725,34953146815,103267127711,489895817,17848404297,172156993817,34892623281,34604271681,51648318005,17282845017,86451887783,51783221809,52048732621,52113770751,17361321927,86345066353,51899314585,17698820573,120701132463,189207195157,69039204909,17343230559,18699913288,86337292455,86150915953,17388186083,257729977,86195379487,17370654607,51779936379,17441267043,51689596185,51877676111,17321108659,51708109255,120584864897,137752283385,17362132577,46342729,51560653355,17206812957,51555901545,17373533619,34592459707,68929490083,154660280451,86087338489,120297002917,17271133389,17364584273,51596531021,17333292183,17344039479,34506050503,17287909353,68863724175,34513422253,17199043499,17244918219,17206416009,34486389373,86028519823,51605868545,86043198655,111217595,34474101453,80252549,51581456241,51664422219,51618155701,103180208633,85938343075,12258649,34458338165,68789012529,85971109815,55380327,85974124349,103085443769,85916846677,77497463,17186490897,17244816837,34420852293,85948794457,51602162069,103099991831,17205724731,120310759777,17227776573,44368559,120302797365,17226465507,17226465503,17225384061,120272258271,17220567467,85927428799,17202053997,103110574533,17200907013] 40 [(84,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good42 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+42)) :=
  ⟨unpack [17554502401,17769588007,27556521,247887611,51851818169,52549752419,69015434539,86717516239,578577665,35379874913,17548440071,52226841167,368308511,342389131,52160782065,659282723,103337849791,17537986513,104054627391,103569319987,35190620861,198309135,52386086709,68806932025,17471926641,120752039697,171846825409,69209581299,18096434317,69521261635,79295723,17470582737,272756831,17747173141,69671950873,17739964281,17194054719,17283183511,103149073237,51685650935,1872412782,17845998353,154849766833,105803781,34371792955,86363758947,591124143,86621275663,52460126527,52284472975,120589018337,34861341025,120973725,52026792027,17280526087,120962037993,18278606128,17526315389,52183710455,34609027413,138194848651,69194204071,17437803817,51862159381,68737714149,17496652881,34635235063,77710001,176013051,69248584113,34758077021,150715011,156252581,120606173925,68750392005,68848301919,34801849955,17186534893,51893083337,17527446801,51855236759,51750742221,69091594509,17334807083,197141825,69008726703,17421278949,86061753523,17289717261,190551319,68735442183,85465781,17281194249,51663083401,51654530897,51684807835,17350364823,1138005956,87823671,17196357373,109449819,17179973213,121501157434,159091259,17335585161,154692751859,17183020127,17340301347,66687221,120327639225,68865885795,58331171,51629919705,51672909641,51554554205,171850041927,34449231091,17246325963,17212509747,17241181317,34400472207,17199402237,51612747859,120345166893,120332584537,68806508889,34390247821,51554912739,30411081,17229416391,51606553351,34400077571,7833661,51589154087,51603702205,18284447306,68777411135,33260969,51584435221,51577062611,17202677187,68721837601,17191405029,17207002353,68757062551,137449669889,51581780449,34382251103,17199629403,85924512709,85911012433,17192027167,68738089905,34367702057,68745265833] 42 [(0,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good43 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+43)) :=
  ⟨unpack [86616365054,189413780208,521595100,1019282008,18009113856,486369300,52045112666,86073078484,35332065728,103673846398,685067398,86817279160,17673575126,35098274346,17482208496,137879304400,120736226842,137709171984,51652274230,1157801551,34398610072,17423698668,51631133600,34505819726,51568643594,51579521150,17214539982,34418754832,154655949686,17205200604,51598361250,34367637320,58359928,51542165122,34391131048,51546194974,68752834734] 43 [(81,62),(1,42),(21,22)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good44 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+44)) :=
  ⟨unpack [17359632537,17946824071,157742303,69414636891,17210325393,86148558093,51625799309,34365154565,120484173663,34561398733,17376646677,17304721991,51621698009,51577919711,17344004803,17288956269,17281090359,68737502273,85920647933,17188030049,85920777385,85931787163,35477389414,17198515279] 44 [(44,0),(24,20),(64,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good45 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+45)) :=
  ⟨unpack [155569336390,481553592,69735944716,17640353148,470543360,17676626486,281801844,51691419536,18183065604,51746731422,86242357434,520873528,86898606930,51660715452,34850596550,188994548482,108039788333,86180491562,69132217146,86848938212,103121417628,17292358838,17655522954,17644775178,133559162,69591774046,605411888,52182537802,103236268418,189256198812,17632585074,120931503998,120445201520,315221984,34788106572,206777594678,399761570,52093146200,51686402434,171966064458,51807642494,34572589988,585743762,17398093906,17281962744,86522825248,34504590658,382088458,17192072552,17321013682,97792714,86172214748,34711409402,34460642090,68866680534,51576056276,154806657690,34694628228,51727048902,17507025846,51631596386,145334052,229381312,17195999412,11149468,17224409066,34467715408,34372590582,17313142162,103116315122,34498909272,51595548970,120422764398,202638810,34530528676,51738576190,17536358,124489470,51599250252,51562681364,3248994,68795502366,85995031780,120305848332,17308975134,3771372,51602524202,17271193628,17223518232,17249731482,103106086874,17186916364,51591119990,68752475654,51558844076,34395358426,51575784604,51566708046,85944533042,68733469980,17218667136,17184851242,68731897068,51572605770,51542721812,17191634146,34393162208,36524655559,28836482,17206575784] 45 [(25,20)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good47 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+47)) :=
  ⟨unpack [104017474128,52436057132,2269968819,154737899920,20019674,17962454604,35197240762,17425036812,453733550,139510192029,130906088,104089028306,69125238366,35360542320,103179450248,34596418718,51583580090,1356919473,125400656,103578658622,86409963042,34404046,120506217186,17386238886,34971278538,69322333586,35075445116,120935339450,86159585578,34595598818,189360859082,69290384736,85960258384,35157098852,51610972884,250146476,139423896,206951976218,1394174187,189006146392,631066512,86315589760,232843436,52216809470,34734039610,34417991800,17198142504,17817443704,68851943088,103287570758,103457141758,86241227284,17710482448,103583253984,17367248748,189222953368,51754478574,17455326702,34619695432,17386513932,68992178386,86039143648,69042634998,68783613016,34425840478,68976971490,4891018,51614883794,68825685474,154637115370,68908160490,51758041340,17406559538,17179941064,17312157844,17366844632,86047886184,34388480650,51661933526,58921002,2658510,51659474276,34451392810,68764241154,34397686682,22055876,17185016604,103163003934,34429765180,17228793898,68795924570,85969503088,68785079168,68766697014,68787044898,120325702192,85926774582,44991952,17219388722,11568826,34410791432,1118995083,51548325210,17193567408,34383758332,51561792542,17204020156,52650475935,34376189000,17215291662] 47 [(41,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good48 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+48)) :=
  ⟨unpack [52430453821,17960619431,18012128427,348581695,51552285929,17487292491,86810332477,17558613517,51843472105,17497653969,68796752929,51586179899,51593290057,51739690901,17188329617,34533182151,51709773685,85978583385,17310483901,154652183639,34412857165,34418755197,120304993745,68758341213,32179805,137491579471,17204315371,51577815791,17214636151,34381398787] 48 [(96,52),(76,72),(36,12)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good49 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+49)) :=
  ⟨unpack [653123542,922465132,17693534322,103193114636,52002449216,68944949088,722093894,69577313860,17419751162,120891342946,68800233696,17272903758,154773622556,51547968854,17223094768,51644804,34371373546,34393786512,58197132,17189668228,39846014,34388050478] 49 [(9,40),(29,20),(89,60)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good50 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+50)) :=
  ⟨unpack [154981495675,137620093295,68781767421,17645334001,35092944543,815287127,967944535,35189573715,207045363527,35073840911,17771258547,422080077,17444402413,52047767741,154960032059,34839226881,51786445965,977771669,34829887927,52309642289,189927266497,120558842147,52513216531,137860868907,86354848045,154743370991,17310545067,51723137957,35201072193,154806514279,18147576027,69160134369,843298763,51598619177,51891038549,86569373453,34510499473,18087942717,18067627773,35071706317,17679669903,86695621455,17959335317,86353271743,17617247397,121083928897,51773072379,86446328463,17608069923,52089702155,51710254515,17963257343,86390456623,120538679777,155093711049,17304243399,17405069247,610110755,17473224453,34491219971,103587354717,51931261151,18334530780,86033446539,17550548833,86350464489,51807397435,17579478459,51587690471,68857343075,68809665885,171822525413,154755639101,51686156061,86163855203,85918983527,51618227229,51779868641,293079979,68734952195,68723548923,69010293351,86023871635,87088601144,51612752441,68759034525,86110767119,68889874101,51598825391,17269396927,68766143663,17342138653,158599517,120299951221,86036155505,154683281975,17314450577,17225585369,34371113601,85982809629,110234285,51666486935,17210412943,17289709437,85928808107,17255369651,17294296407,85982972519,154636094529,51648627601,17234888851,18339791258,154631899283,34402338913,17186163107,68765091829,20449575,41420585,51609960561,51569985401,85947581929,154627081529,85922514659,34393294375,17190356559,34391590127,51542623745,17224827147,51546129689,34387002007,85902591007,15860615] 50 [(44,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good52 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+52)) :=
  ⟨unpack [34567583813,34952274955,52223597351,186742821,51850867771,35345473233,85935454483,68739103005,34453911627,644537603,34760388141,120534430513,68819842763,17987356211,68798871221,51693548937,69192214709,303919381,172171029817,878393205,17708541013,312668261,100234617,68955370155,69189298141,34489955557,68864537679,51685684289,280719515,189108416701,17797012063,69279079511,17364479833,17377586943,1508795628,69224030243,30339401,17915267011,103243804539,120507395263,274426731,51553595425,34494836453,52328446961,52211403945,34583439961,51964207417,69558250593,17679866523,86790673453,17327254109,35032876663,258401609,52251541105,68867807819,52054800387,137596981107,103668983663,68978264271,51852297269,51656346557,72534997,51936967525,137809280075,17624771049,17448647441,34725868287,85934816785,17403785643,51803630967,17559887001,51909139327,17253184021,120343408557,86186303835,34438426021,34379442991,189086604531,17300006667,51715678421,122725351,120264763047,86203206679,17463544981,51663249621,85899387733,68769358293,17227096527,51816235669,154627776485,189060517417,172023548667,122854033,137488145545,17191083111,78289381,52634065438,34447464315,51653415761,11179465,17247572727,65213039,3478411,51623563429,51700204125,18380196842,51687129827,19472057290,17319658107,34360955073,171850237609,51644401811,51564941001,68822926973,68817716795,51602721355,85962459613,51576507155,34376059667,85902658273,63243779,9472331,2820361,1123256018,103098124451,17247568827,2951289,17250844737,17223812657,45548989,9602971,51595248301,68778492199,68771021715,17227612831,17201693997,68741825823,34406465791,17217291111,17213981577,19333612850,17208116229,17208247197,2157413534,68752179875,68756079003,17201398689,34367505473,15926235,17198154663,26018503,14353347,85925593743,17204150957] 52 [(0,52)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good53 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+53)) :=
  ⟨unpack [86438177100,51776747464,17309366388,34604971346,18117307802,69539873920,52536771254,17194579584,655775680,34915115056,51550646764,17441647864,52042653394,189324222064,17688974386,51768053976,457063064,34428664118,152415248,51542336162,17256423078,120406643996,171864987378,116396772,51611569184,51597543632,43484150,34387362998] 53 [(61,92),(41,12),(81,72)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good54 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+54)) :=
  ⟨unpack [139488699514,421293827,120506316123,201487915,86001579919,424143755,17435619729,138069923319,932944249,212889149,34458038127,98034747,52153004637,34878928603,17653013369,34384652485,86067126977,17306324799,17223750153,103183256881,34372848541,85911636843,17242916409,17208838299,85950465763,68765321045,85941912129,1410443,85936177975,36405809,34383463227,17188226061,120281334513] 54 [(24,30),(44,10),(4,50)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good55 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+55)) :=
  ⟨unpack [155110173548,17376573382,17501844264,33781958,388329348,252015812,138355880566,286716780,34507945746,36430352581,103436972028,34762976688,34501654138,17866118902,86629077432,18160457634,52070638722,19116800837,34658939168,51887140502,69671133224,34896142850,34533602018,34746591908,52326122520,583621768,172108999722,172349021302,52416391960,52041965102,17293340238,86794903120,52272383050,69590098598,866198120,34719196170,51620539454,35184487470,176122280,17211026314,204826748,137455266150,666675838,51964856006,17339697258,172039782684,233620094,17659504238,86058679468,17652292078,51978509984,173487160,51587755514,17482718052,120586016242,34651543318,34618022926,34634798660,17213466424,17469051454,14231104,17195410826,68739867450,34414436830,17250328834,34631125326,265587508,68816543570,227709580,17427271264,86111327002,68924904038,68745862236,51579919342,120430039676,51756861292,51579918842,106338082,120438558292,51588929282,85942015738,103112971694,17207694716,17351868576,68755690476,51630608670,17296428648,34395951968,85942112920,85975928854,17272442484,51659442310,115673272,17187803002,17201958706,34374061902,34383236456,120265444660,34375109670,34386119338,17223190992,17215064586,33753608,17250714612,68724623694,51607012446,137461696174,17193699142,17187243854,17183213382,10651398,8980180,17236394244,17212704132,34398471212,17191306566,51548194136,17193534728,34382840918,34400272552,34393489988,51569001130,51549996026] 55 [(25,30)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good57 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+57)) :=
  ⟨unpack [86361009814,120889434566,86387223674,191363266,166099116,51552352766,86186161330,52321209864,86767886,52274680754,34663592838,51711211340,56227924,86263459928,35018136400,68783831060,52172414350,29358104,35349698056,17929850886,17270044512,35003194186,17477661086,18059737152,69407364566,52144266812,86654078122,51767276274,34691084086,238023066,69656257290,86779081440,34947849238,26112890,365161166,1601036303,74969696,324954966,35252217546,120978786762,34671422086,17942593582,120545372646,1979551629,51594259482,62679966,51727591750,17413433284,17488665338,139845656,34962422598,51999558300,68830516440,69186862950,34466155888,34394884088,52138051176,34611805298,17188107832,17289557016,68842794540,17276578852,34696860862,34420925950,34424071522,51850511246,17224671526,51723999012,30121216,137475365830,68835218988,86018364622,68900588096,155810139969,17254978976,51549050626,17203566248,120429707340,34418463150,34457783948,34479245640,46927556,74157302,171829889050,17302160174,15305986,68776364504,68724820710,103144359658,34445164670,24480186,17262543038,51550488954,51579160652,17212868746,51551504686,51540789500,34366654676,25299006,34424062912,103083673702,17226139186,17244619522,51589121180,17239605738,51600130074,17200285228,34361443978,19138066,34363410010,17215128732,10880536,51553076660,85928412362,120299586306,51565560982,103079445806,17188095252,17217585762,17217585642,17181541592,17184851106,34392113712] 57 [(1,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good58 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+58)) :=
  ⟨unpack [185071845,69270104029,17459180799,52103111591,85993617229,154697856605,86432703229,51689812965,290746247,155186650271,51968336827,17194413627,190966385,68822262285,86418492873,51937515155,120293920521,85976386597,94602767,34403912473,17193994723,120262232555,54789797,44140245,137443149615,34385823457,10192753,17202513513,51547080245,52614432314,25002929] 58 [(76,82),(56,2),(16,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good59 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+59)) :=
  ⟨unpack [623698400,848905554,34826185968,172528456442,120880848748,69004915584,86789142700,120838775046,355920974,51615462236,154755493808,17248874406,51620407934,591350792,17764254088,17246230586,163217612,7410134,34497692530,73600114,68721773988,104629520,51644924486,70813722,52665419521,17181345572,51544491806,3704608,17195271816,51543999552] 59 [(89,70),(69,90),(9,50)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good60 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+60)) :=
  ⟨unpack [154981167959,825412145,154986410635,35375878623,120299813321,51943239635,364867949,51617691901,301167433,464841387,85941614597,103177189261,1249900040,120284968895,17401476207,524117419,34486318657,52057925081,685332109,17726530453,1144549,34706616163,34640163321,34965478893,52528841299,189119820109,51952019857,51674542835,17266307943,86004560685,189060149291,69267185563,34968001007,86777999307,17464782201,51837463769,86646802405,45707815,17268928933,52415899435,363423307,885726867,121053459871,478600117,86425687963,86263652999,587026709,52395417635,17777643297,590957725,17681142873,189276674797,52097895295,34379883225,189559945453,17282029697,18410395070,17208792803,52171286165,17346417117,52202739041,52939048068,85937278523,17405790431,51600477401,120269392815,17343137853,172325905177,154755974441,101106537,51875720501,51684129197,51787248355,86072931793,86064411463,86332444403,51879813501,51947962591,154935434495,51874403835,160377119,17417183097,51803626005,51834590415,17431598817,51721051841,51772168071,17411773977,51591291411,17380743279,86136656149,34409226313,17411935803,17401450407,17348859017,189001827949,17409410439,17211890077,120431512077,17307471441,51633393995,17237840601,68758442883,165478997,86021049717,17237447203,17180857119,68832759035,103140233293,86025079009,126650057,17314021431,34447722833,51548949967,17258678739,85917109603,17291837733,86837247,17204186247,17255041281,120271440747,51634962787,61769287,51548948887,77005403,17236788543,85951022579,9341037,34380613657,51579389609,17246617907,17226728889,23922263,17203365233,31786143,17227612303,17207461033,34406072605,329023,34362426667,51545801869,51553436625,51559727969] 60 [(4,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good62 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+62)) :=
  ⟨unpack [17356454313,52126049705,69711405779,138358831159,51815282327,68736776831,17269914079,18150991447,81557861,52367705855,209188561,194115361,339112311,86570850767,35261101553,18181492239,52193909567,120334874545,84408131,34384902015,86037100099,196080911,34484024933,189069390697,17567608211,171991790587,362802721,838975247,52417672505,1521969114,69426335889,103626039329,51969812321,51831139775,18141151597,51849849849,34788894211,34901351687,52081187729,286386801,35094807853,80604901,34544806573,51768059855,17261554389,17509114529,51889299755,120680897775,86745653065,152037353,52335978511,69555983495,17222853507,52249736025,80339115,86462709217,52131805607,34373753413,17284978559,17429287077,17482534227,86511985963,69225034715,34871849377,51834635111,17207282637,17800726029,17191782843,69270904185,69269724151,34721903495,402009737,69211233921,34774328995,189147230561,51689404625,51969790931,85984654409,51549549431,17276088717,17199935351,17262161277,34454645251,17534944697,69062592339,127641189,107979689,86072074153,51797529795,34657667415,137553518965,154893815303,137649559867,68985819105,68909635785,17444899133,120380562355,51595189715,34421087573,86132230587,68919464085,68931554173,34052803,17400463611,124785677,17325232027,4462371,1971981,51590304807,34377667055,34461060315,11637031,8884421,85919928289,24907679,110889123,17203990317,17264675623,17210904031,17189309693,120353162181,49023385,34378975743,51623068157,17206315359,17199139133,34393393195,17008851,17214343071,17201596443,17189308293,17216964111,51566741141,68777509449,19793493,6817461,51591086685,34383070693,1803899,17232658557,68759028771,17226924577,154631799229,51559138665,34392605717,17182885189,17209721817,17222074383,34382775307,85906818249,68727080121,120296046987,137468674489,28148523,17193337937,68733502535,18282480326,68745265961,17183376459,12321771,17183507457] 62 [(0,62)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good63 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+63)) :=
  ⟨unpack [86747432692,957525328,17961504674,34845813466,120299288862,70791927415,18057836054,17686519206,69365878710,34467441500,17558625172,17498168692,51848074202,51694227840,34381811338,17191055316,293668382,17196949776,154650976328,51788024296,17266808352,34408175496,51611637122,18912620,103227098804,20351898,85992342270,50661698,80511810,17249534968,54984814,85906327170,34361738800,34391622776,17182688658,18908252] 63 [(41,22),(81,82),(1,62)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good64 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+64)) :=
  ⟨unpack [1002248807,35364574395,51815347377,35165486647,754531799,35013314665,52088459851,86225903383,51552398329,51849924975,51842846487,17218836093,68757951501,51683427727,86006990623,34365279307,17192651817,34378255345,76219787,13699235,3475619,120288380733,34377762685,34370389735,17182295469,17205593007,85899805895,17180165309,17207690063] 64 [(4,60),(24,40),(84,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good65 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+65)) :=
  ⟨unpack [17248451388,34466560670,18151909806,34397747950,17650183518,17795670638,52060121484,86331387442,69590695680,35026885510,18545112073,17990142222,34709041550,68804442220,606855270,103348433804,846708900,86364154422,103368651408,17685669584,172782227800,52203477224,69716510244,18138800236,69153352346,34375628380,52127489822,52010411936,69232387244,126481544,17882403336,17279087672,639621164,85933028428,51616707566,68997508948,121222958108,17922541566,51938879024,408282294,52009099016,844082444,17792225748,155284425000,52299414190,34852985326,69271311546,86320340638,276587402,17485914606,137625986320,35108172728,52370578394,189535110136,86503603730,86608020234,655333640,17626803936,69101532288,34481486978,34787041128,51975164580,68809274376,17581609344,17522367368,34721894732,69049914978,34639584828,68963508804,34422500108,85951260262,17296662696,51588243704,109452752,32120368,68880929994,68857336834,120317646982,62756588,51722028680,16356924,34468106716,17355506674,68653272,120321577186,19458001271,51575230640,137469759472,68748709920,6525040,103183551166,86030156498,137489813086,34375044552,114655490,87296154,34461811918,17281680562,15567992,120352540102,120351883892,19499548,51623461504,34437038770,34436645536,17224009682,17210509444,85925300398,75334040,51544819964,17210640036,17206970022,17228596048,26052072,85943649278,68770333344,34363508278,17206969618,35226608,17227022626,68757455748,17182885242,68727964788,68750672400,4555750] 65 [(25,40)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good67 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+67)) :=
  ⟨unpack [137759880516,51641940554,51313294,86310842390,34395585022,69115408518,103781685376,147028076,52074309452,132708286,120558023490,138132248392,52541686380,35300780262,120610320322,86658960718,68886000974,86227611732,52153605512,88536626,86784292228,86258412940,34650779676,117666694,149778974,51696693056,34732566410,17207324784,86475495290,128773636,17264995996,17984206652,720061828,34799444232,52443910904,51716352426,120943363408,17889411408,35166563108,51804431270,369417856,71623964,86619492700,51548049672,69044618126,17653114824,17740270654,17558450468,17243651862,52048105896,34654857866,51836398022,17529250316,137622236236,51064982,51642412812,17227264002,69015115788,103298146302,51746249690,23536706,86037045350,96772052,137174120,34491407532,51722524634,96771356,137463274972,34504480618,208866928,51599973002,120283240798,86053556248,825446,17255929342,34936676,34386679670,18353263121,17286238332,17278734624,120304734882,120377249006,34363609372,17302849698,85915635760,17221225884,66784112,17187802474,68760177736,120328456650,137533359430,51633882232,51570969472,31099778,103156615114,17240721294,51539806810,59803404,68772497240,11831420,17241408368,68735633220,34366064482,51552487186,49578762,2000470,103118734362,85940044770,17230233666,34363213276,29033620,329096,154619379906,85928215528,31884122,51559040096,51578306640,34384053130,85935587378,18121652] 67 [(25,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good68 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+68)) :=
  ⟨unpack [69101350831,51550058525,35112701863,51941960865,103818022173,69498913553,120459848427,17676425037,154942128833,34438818721,17469738061,51805881591,17415570397,51763118271,17214150813,17347185881,137529332527,103170085547,17204548787,34481409321,17296950929,34473051201,3476413,51573884889,103130760497,85953021085,17200776777,17231184251,51553141767] 68 [(56,12),(36,32),(76,92)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good69 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+69)) :=
  ⟨unpack [402518480,68756208214,35210544198,18638303493,121267684820,155017965088,35256907022,52175952286,103579247614,68937052510,17653686378,34693342900,288483370,52046191316,34936443712,8807700,824807462,68975708286,216811274,68762580204,51587294234,17296005804,120288582276,17198716126,164103480,34372849780,17247866376,111117324,17198877696,103107398056,85979791468,85972222990,51612320586,120289068960,17187702834,51580207226,32866638] 69 [(69,0),(89,80),(9,60)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good70 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+70)) :=
  ⟨unpack [69623725101,51585252125,121192297475,171926911273,17323817187,85949413789,103568534213,154894759151,19117031410,69247199053,17981622787,19111297010,206468613,68788156481,68741757033,955360973,34819173133,385216207,154962227353,312111445,35356543523,51867971647,69051117531,289665349,17421464283,35054015601,161870999,556261787,17650673493,17512164989,52348830347,138393393791,34691378663,35147892037,17270305831,17911663913,34893193615,17810970771,928653793,86341052127,1925100964,154681340499,51648164335,69329114893,52385166239,17316999181,17429982507,86842805209,52108876215,51798633509,138133391945,18104814417,18051736613,17350028193,80473123,86401112203,189732368851,86101616449,17604958983,120636169081,34418582333,103384373487,17764205063,17936391753,17853983877,120670898711,69181357991,573943397,17404906943,17601510443,52067575551,51787744115,52044900677,52071506295,51550995315,17674246353,137652614757,51831090787,86374057003,199864869,137822575981,17181816271,51977617691,86082595509,34504584123,17273334817,51731211781,51653618069,17199113853,120278328937,120374666191,17192068127,85925798413,17408168037,17206976367,17189183341,17408723271,17201077177,17385785941,51623728391,34533542555,85942998613,41948557,51690998207,17319037527,17310026577,34494220805,51661507597,68797435723,17303308737,34404700297,142181199,85974027847,68722069443,51598167401,116655127,34418953177,61082549,34396015661,34463908035,85943651123,51558353931,51636830341,120321575097,85908753103,17266770023,17203038663,120273078591,59639353,34362591401,17197565949,17182722003,57671827,17182230233,17216308353,17184851467,17194911171,24216755,120265868631,34367833381,51556123829,51548521631] 70 [(64,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good72 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+72)) :=
  ⟨unpack [18111706569,17819066637,52416397649,317683013,17989160049,18202005753,52436057257,34532325511,17563480397,103247083529,17183766933,86524125193,172816201,69156400335,103320614147,155298224345,69678835051,103510371451,137444161341,120666778701,17709327441,17873818601,69028605785,105127709870,52193056475,69203715293,51865906457,86601158505,137538498967,69044988745,51551990217,52400042111,68838551305,86532510187,17982109941,17494534051,120899456615,137292833,86478247013,68879313401,343630031,103134357301,34457314975,17540537767,121111777313,172004401797,17877907489,34878573267,156139277802,86398159245,189464887057,241881831,108188731,51932247949,34636905757,17672117961,68832247399,34806734981,51818214259,86010837585,34403432527,1190770368,86340601693,34469783677,51701523545,17250559491,17289880379,120266368205,17223852621,17200128633,34638170143,17403416561,34397658765,17268119413,51700076519,86065089849,75142447,145034755,51652923621,68727378999,51636801245,120398055631,51559338359,17326080369,51659737165,17209954203,34395852475,17198911257,6098715,34364100317,34460731465,69797383792,17290658757,77007339,51643712659,137532868235,51637977509,17270998187,17248880717,17238624363,138539960576,85951678645,17223682381,51609765525,120343528253,36997373,17239442843,68761487191,17252679799,17219389217,103090948133,17202055089,6981651,17212704539,10160099,17209951913,34417476013,17239048277,17229611733,13698651,19990011,17212409013,85926937847,25494707,17196844213,10945721,17216111157,68739204143,34390311647,17181246621,459871,85923627783,17202185007,34375009201,17207296619,51557073761,51571261715] 72 [(0,72)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good73 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+73)) :=
  ⟨unpack [35042516062,52553322854,51767146142,206500650966,69319679898,52060906472,51592819652,17932765356,17461145214,924585038,52437815146,34783484810,86764294192,65135912,508964180,34628148682,137512722026,34380422092,17271494078,17359046784,17287713336,34374422218,51657933546,51602623402,36276330,17229285064,51547179244,68753917668,17190225786,85907965258,68720231486,51563299552] 73 [(21,52),(61,12),(41,32)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good74 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+74)) :=
  ⟨unpack [69611437719,103513583531,52235623019,189667333879,344453977,34635642073,34657956325,34985597557,177893273,172332145989,86462946159,521952823,86281578205,883300967,151926677,20468249936,69136122753,17546346719,86162803287,34379535217,51642466637,34433108053,75892689,70879305,120302307967,17193109549,17226237477,63439277,120266425927,47547079,34380056001,34369406305] 74 [(84,90),(24,50),(4,70)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good75 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+75)) :=
  ⟨unpack [17827717164,85903473490,104106724418,34992087376,68855495166,137494592130,698309138,86490833920,69428893748,453340540,86738126254,68483460,51678902432,35748242,52520755046,696342468,18030346596,841826948,86514655044,120689978510,34692591906,17472254472,34836277436,17382470802,35083342332,34931302736,137860443000,68902253710,631954088,523330508,137673241124,17388368608,35340060736,52203181472,18134799848,34403971920,891759560,35223188148,86811910992,34892242608,718752434,34842665422,34402267402,155116068778,103225847596,52478413582,34382114782,52311310202,636670424,105056504965,154852321426,86418741010,17925192004,42920284,34439129302,34946206926,189588638,86120554230,120509748940,34710933436,69382773980,17532798404,12931280,51576884230,86218029430,86358927120,17701439782,358952324,17427019482,69015220516,34643194228,17472729042,17220974786,9482644,154842474746,51869324630,17525411994,51809132042,86254618864,18503375447,51633399230,51698539692,51793299846,137665875862,34363743876,17322809592,68777614488,154850231810,51452862,17248754212,51552787226,103277036882,17286599602,17335356484,51557602324,65999210,21959312,17262743406,137588048652,51687785210,154656509996,34458864748,34400931932,50761650,17276373574,51659998544,100075824,85901774582,86005811142,17288071012,154690161380,51565727136,17290691418,34456405138,68454644,17186982732,34439595346,34374715906,85940308180,34378156372,17204021508,20482282,17202874478,28346342,17220142726,56165444,85914486574,34370389768,51579487470,137489318350,120302502928,22742504,17222533928,17200088382,17227219084,34367931778,17184097566,42401880,34399879458,4883500,34391916856] 75 [(69,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good77 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+77)) :=
  ⟨unpack [17547785016,17467700718,35101889752,120673038378,229111586,637296532,69430957716,18190829024,846348812,680122604,34456369092,52344113280,84932536,35197534860,18172448822,17665091406,51721434206,51870330772,35121646246,172081277914,34613783468,18100881864,156134448,103638488874,193718510,17720824918,51642263092,17654600846,51965841414,86166492970,52248151946,86187297900,52087238532,206465375078,120363174466,120634225932,17539773788,50316184,137866619080,14301436,17327044062,34422764972,86080332684,51555215220,86149273870,51708305716,73278836,34573490362,68842396814,85918588472,76553410,17283160416,51705155824,183765842,68904651164,68881616130,161352208,38933646,34417119426,16093486,51665700626,17229287248,68854579980,66981428,112691498,51579686586,34423573412,5508546,61868822,68812801710,64358848,51596986640,17182591318,17192421678,68763649910,137465923516,17183672442,34394179306,34377172930,120303388060,36308592,17243177406,47187264,85918222158,17182852992,2230102,36552311999,68741989888,17202382296,51569853656,14943680,51567527152,17228464458,39682810,17221911118,17200579806,51557663900,17210409756,68723639436,17202250678,51571458512] 77 [(21,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good78 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+78)) :=
  ⟨unpack [34706158617,52307153115,51758396471,34379036363,52343620011,86541325867,277768403,52127749167,17325255361,17918999433,189314227429,17547410773,69272963215,34496821253,51589134311,17353649557,34438261575,34619788527,86062798693,68878440403,51787596795,17394042303,38245245,86987934694,34377795237,85918221937,19350062140,17207001807,17182196781,24511179] 78 [(36,42),(76,2),(96,82)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good79 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+79)) :=
  ⟨unpack [34673194330,18381109741,764858822,35312446648,682285724,17663191848,154748909216,69682012266,51548452626,996737918,17686160202,17982996418,51556839604,34434281552,52450858272,103957693658,35048199136,51999483922,68865797214,85959978068,51565634876,17211007966,51605477570,34411845080,51560910954,34474592290,18376492405,3968474,34438023008,85962066010,34449326872,51600852026,20088620,34408530832,17201661282,41222678,137447933056] 79 [(49,30),(9,70),(69,10)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good80 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+80)) :=
  ⟨unpack [52300567491,86560530163,154634484499,35995641692,34845715633,103162542767,9501365,198244455,34886576447,69266532263,52450375649,943402603,120474367675,35326567913,69140147809,340980233,17882765049,52432779485,17554010053,35070235987,34451683163,52109959857,51876130939,51599603447,155300222573,155274762419,51579942457,34599957163,900116849,18040830491,17665418927,138154037525,377842697,121056347033,18090076557,683725437,34442670953,98792239,774980773,17483787411,120821472447,17942135913,930289637,51769994747,942869659,310471359,51870001271,35290416597,51661598241,639324217,17505937189,147287085,17267518611,17813949929,189660316179,35238910633,35245200457,52134596771,68782975745,51580987361,69349853145,94037849,86075729289,86086212863,51625811357,52211427245,17494527957,17430139437,18870936280,17316105573,17561206887,51776538607,86496709385,86488157677,51992537441,51759332887,137961183595,120388763957,120707917891,51634061321,17370757279,17577974301,17209438833,86235847987,86287388383,17299221953,103235267527,17248104123,17419806043,51926991041,155963891270,86065063103,171865220825,51655681701,120462155877,69056790573,337843,51635365091,86127712777,34648000057,154875399461,51561799331,34389958121,202674343,17373106093,17297905407,38476409,17269954611,17361309337,103229362837,68932272803,103082400107,86098479199,17370744519,117608915,17216738589,29824193,155709575472,17246622363,51653545595,109252345,103201442809,34364887587,17228927267,85972160309,140706849,17307567693,71896485,17215065761,51568348781,124190787,51598003421,86018687083,68823319903,17186327893,51551309071,68723739851,17230891823,81430317,120266361741,51594725685,51578997195,120279304837,17260938141,103139411777,68763945119,51606521151,120306829071,46991079,17187244209,17235477867,17240884263,17223026277,34423374331,51605045405,33752747,51563104051,17193797419,51596690115,34377336491,68759520489,34382579071,2950653,51569001691,51564578075,34374714751,44073563,120269079933,68725835153,34360952191,51579912857,137454322809,68726195541,17195402471,17200350279,120294932725,17191732287,32276717] 80 [(24,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good82 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+82)) :=
  ⟨unpack [121199145897,34990973387,17371003199,34383100633,142506287,69677853583,69369847283,35053230427,398880761,86306058093,161380341,18178512247,52346603837,86570195565,189525418453,67925761,69449830715,18122679969,17346229437,17878602753,63469055,52094460377,86510558407,17323291747,68977979765,34459251851,51558085901,121868181902,52147378997,17534839899,86060298873,52138892141,231075845,104025134861,53342801,84799891,35259950015,69424368339,52047928769,69069694803,52235487795,83127905,337635041,85942857205,86766494979,17505052323,221932151,52354331171,69602483031,190081391,120409418255,52059428501,137771639207,17608071829,51650127449,68793656925,189409021337,17928554963,34765687087,69304822305,86178940297,52102307947,120424121721,137856299495,34895043631,85967750087,86355192043,17205018079,120348753081,17500216987,34413358111,34501536053,17237158723,34590302461,154887887629,51639101455,34696857937,34689484917,154879399793,68804289725,34474042107,12035051,34403525161,17397812127,26974841,34563950545,38672441,3512431,51557046329,51609605825,103114053323,17276474023,120300475697,69833725,74945051,85996736515,17201107743,51547345725,34430914865,17290497387,89788099,154759332455,17320510951,1114149052,30118143,68751855645,85914161255,3674161,68746055529,154697075345,2202078598,51598953735,137525200497,51642237329,120274258917,51639091295,19499729,51553077955,34413349051,36014291,17248419951,17041329,68778197793,34364196751,34388805285,1095304802,34367473311,34365081247,51585057719,34375697983,17197925907,12453391,68731372915,137449014499,6686053,68732945689,34369307923,68727080211,103106479031,18270684286,51572736755,3245241,12027001,17138737,68755882239,17191371797,68729537511,9176041] 82 [(0,82)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good83 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+83)) :=
  ⟨unpack [155002663466,47905458,35122139712,18097419828,52165532854,68735169954,53536040451,321219862,34660117700,34690492996,34485628300,857252468,17412088346,86669330800,69429663616,34998651116,68856660608,120387477308,34589806910,68988863100,120500193226,34546943276,136384542,85907903644,85904528270,106106054,51685294216,17316610872,68768402714,107677178,34365574458,51623921582,17283186692,17230268704,34365573358,6981774] 83 [(1,82),(21,62),(41,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good84 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+84)) :=
  ⟨unpack [154847901263,34624042225,172684556239,35137473217,142439689,17255069133,191372599382,18111309411,35107851035,17710539069,34965116753,69531805043,613467317,52152702989,191149513,68816155633,86039112103,68843677143,51859097699,86085935035,51731306749,180917789,34383663781,85924546939,34361346503,17245734227,17245733727,68789403885,34362034195,34404631011,17205593277,120285627311,26903389] 84 [(64,20),(24,60),(4,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good85 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+85)) :=
  ⟨unpack [133069412,35004866632,70184235409,17470879124,34937627998,121224439958,87980350,69527685468,51710424920,121109070390,52382155616,86429951728,69723882024,793659668,34502637098,86416680388,511829540,17822767836,68983616156,35342521222,34393814560,52011067220,983696518,52459480796,52511082746,52004677106,869643084,69193458828,51762851816,34964395656,35173545928,103343352574,86766528142,154656173478,137625987796,233334452,694042842,52101238924,34396956028,120274313740,94362280,138073747270,34451740296,51782340530,17660654748,69110578716,17433739698,103663636074,69291741328,34626223746,154722615810,86396247842,172275799290,51550598702,68749373800,17210421478,34419879918,103461293374,120380074792,51721938324,17220250128,298980710,34374822178,34686240500,121639536367,292291852,137671184840,17373828716,120496164198,68845147786,34528955700,103197414282,183501478,85953483808,51635917094,51708002804,51662949324,142869698,34393395406,17194422546,68809657370,51540758552,51540758382,85911539518,68816603248,137502100406,51614058200,17236199646,42600878,51622674772,17240655204,51570247692,45057772,17226368606,17237935248,34423964358,1081837515,51545081760,51564250890,1097958915,34390934902,17206707606,41124792,17220633526,51564741960,68721182220,51573523532,44565098,30802982,85905638778,17206707276,17213260656,51566216216,68721575208,85932999304,51555566666,51574734896,17214341302,17194025928,51561628450,17188783048] 85 [(29,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good87 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+87)) :=
  ⟨unpack [296285746,34409610026,34441591530,51835925974,18009639156,35148222168,51815577100,85943482988,17972416002,103497134058,34919343770,155501674028,51968506,52039084524,51542194526,52159635460,120717274098,51656882046,52419312330,190857686177,51745354856,85554756,34388670110,17904488648,237859436,17893773702,172442474558,34699832912,119895202,86516128632,17451118694,86588183278,86806309804,35263392870,52302399596,35331409612,51610973004,69650784314,121720728037,52190467434,17773419288,230354868,23261948,86056726822,69156038048,96006476,104265609485,85969924484,173550029673,103481534024,375482036,18111694824,53046686,51570863186,86032476852,17996525106,189464270254,86509407692,19963496651,206301221018,17763583878,172568157500,120623517156,51560666242,51716640822,120795898930,51996304602,120410553400,86343229168,427466964,171827441010,34363583558,51781345072,17226474854,65709056,34368856962,17369471482,103172349344,103109926586,13147846,51767086742,86095237954,34552351632,17320841496,54204068,59938318,34366854808,17195505146,120403954966,154659886130,13145446,86050146940,68865690168,17316219582,17295805398,34390446250,18382783245,52643532389,51555241622,154650053630,17199074592,51545443346,120335140606,11438938,121423855831,17229580614,38963528,51619988196,120314693418,34436842072,17215326334,18263640301,13698762,51576865934,17198253552,35030208,17189602854,85924316502,17215456242,2000250,51570836456,17183573328,3572926,103093011482,85901902954,51561825136,85911208970] 87 [(81,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good88 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+88)) :=
  ⟨unpack [69724181393,51648362615,17634913333,51728315825,51790672791,52517836505,17838725421,85926180433,294184577,726745189,17385444689,189101723489,658705477,120452624257,154889918589,27960239,33463633,171837556929,34462009595,51544132627,5146085,103115948881,34361246695] 88 [(16,72),(96,92),(36,52)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good89 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+89)) :=
  ⟨unpack [85980772614,86214603218,19477296379,69342092028,52416983644,17766570848,17637172426,51698855282,69163179288,52293776754,69235102468,189340830592,18497389363,103443076214,17297155014,154619485004,17251799902,18289790923,17297310558,34412956342,17212771048,85985329760,34438513852,51610354182,85958820658,17202775344,17213784882,6816998,17211458268,68727964680] 89 [(29,60),(49,40),(9,80)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good90 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+90)) :=
  ⟨unpack [34719691725,52002713181,120647086653,17262049933,35376042893,138264201549,86542933865,212203433,18121470039,35118010933,709613593,120758069821,200406763,35000049133,475163333,17224857657,69140868423,35176990323,17281709937,643062849,932064495,120435799497,52021815517,34415965983,149583329,52414003449,17653295103,17612827223,51777106601,34894373443,155773760538,103137146007,52428124337,52016309645,171700875,35086945627,411068545,507404869,34604183435,891955823,52021813757,120795979095,122180383202,68770852939,193326315,51582725927,85941709979,51829302777,103247668679,17317912227,31317293,17729468953,34982079921,17827767603,17875832991,17588405467,17465363127,17494034673,17615927337,51966915897,17642303673,182043037,154883831775,86126344759,17427836067,17298731543,18536899658,17591829153,51595816527,103287367393,17475181623,86034196145,51638314921,86117162813,17442412927,120368112521,86071680447,17274643017,17348271371,17243185683,34626472643,17428483977,17298234773,17446339533,51657055229,68940337361,68879783945,51602922875,51756371647,51698832759,192516317,103289818043,86068007563,51754797161,17267922927,186615473,51657052689,120286614843,17211331869,51659509689,51657150015,52773586376,17309633609,154701238241,17236726269,51618746537,34403651823,120291332025,68816440113,88054501310,68780658095,34378059575,120332487553,59608045,51610782395,51613239845,51627558929,120269802627,17238428227,120268393545,51586796237,17206971093,34380712603,51567135187,18483729,17227450397,34420262211,103092815999,17198221309,51742085,51550979951,120313709397,85941028213,17236624083,17185244941,17234002447,51589153471,17223746481,51586532081,51591610465,17207133387,17208935527,51544589691,17192551677,17208935323,18292343242,17181148401,17210508069,37192157,17211458301,121350325054,34396012691,51554255851,34046029,17202381573] 90 [(84,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good92 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+92)) :=
  ⟨unpack [17214176047,17927722239,52227824607,85932866297,838387589,17187830499,17323981221,265746063,52343819327,86341512839,155678979,172587101,35346653077,52261737987,155332957805,189682864843,111245273,676780177,121190264013,86373099877,51948645647,52018604177,17634650513,103142094423,189536230973,34946080657,704860989,17284167001,17191466373,86840386109,52494375737,68765938911,17606568237,34791712463,34437165653,86845723623,17873817161,51892283687,69021526461,51756493931,17562559863,17385614353,396812663,17542209801,52320219717,52150487677,103665159287,34363237981,52315982661,68931082081,86190248587,17501703607,17570547971,86128939003,52138648505,54185631,52043624875,17532010247,34980266503,103092930543,137668935661,18545785746,17526502293,34713841241,120487851911,120632027661,51862613597,68732795619,120573438997,17182438713,34595876051,120653682363,17323962639,17394084959,120307626651,51626848037,68978254863,17341950717,86050285903,17439465021,17273137557,17347061179,120572416323,17509288983,68902756835,88122911,51767089427,68897643783,34618019913,103151902343,51713479655,78289493,17292007189,17235483021,51618453635,103184635329,17240594253,5838277,51667176651,51696273075,51577033239,86043592075,17297115733,34366853455,68862902941,17211920543,17314775331,85917110257,51550031831,34487599935,154697665309,8818561,17216605567,52677315556,42798365,51634833345,7409001,34382580745,51546360555,17221749173,17255925217,17259889881,33065411,85955119087,34362919283,10914057,34385332271,36996983,87029679386,52646348608,85968355413,34380121933,34402534621,85948695363,85926938045,34387985815,17223680991,51546064479,17198810623,34411577725,17231577363,17187931677,17211884679,34386511093,120261739971,34391917663,120284676981,34395161101,17201398551] 92 [(0,92)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good93 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+93)) :=
  ⟨unpack [466742314,86913550534,18164586258,34961743362,34655693250,136211358,52205732972,34570885818,17862369264,138652098,17314323912,17355213208,120392387586,53837269183,34508113288,68803727248,137461600246,17225189274,51573131320,17191929994,17235281118,17202251382,34374419928] 93 [(81,12),(61,32),(1,92)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good94 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+94)) :=
  ⟨unpack [35346686727,984883609,885930429,51777500337,69258339611,85911172797,600202827,101971179,68875481963,35330326871,189388678171,206933203667,51691024205,86827304329,86560591249,120548091447,85928334659,17258001739,34751613907,155711743638,120037203,72621949,17271461631,51731105077,154780044209,51630706925,85913113437,85984022605,17250619503,17204908113,120393269541,103206355211,17194126941,57542459,154642253399,34377566043,85939160563,45744787,51542066689,46629343,137460548757,34362328483,17215095501,17200317383,17194779627,85904720869] 94 [(44,50),(4,90),(64,30)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good95 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+95)) :=
  ⟨unpack [120428001750,17266211556,18067963692,209549450,17697303054,34661790982,52308922646,51799062100,69720939044,902740344,17589792576,52504864486,34547267422,69424961418,86280957970,86907358644,126679022,34777787902,51920695214,86731080454,801818384,52259541422,241496750,17644873814,935667204,85913040268,120402539516,751356540,34906005528,69014973950,18051412408,138322718042,35266831736,52314423962,52012868150,34541760100,206459983652,103339879366,103949052584,17281773306,649940864,86650470808,17534084726,165506238,86678256130,17239173566,51788735380,85939642562,120866777488,583740330,130109328,17833072186,172344418402,51715586002,17458964118,34569528962,17434058932,34574770576,103382977404,155947176965,34410112026,68746256634,17437592194,17413246752,51772327496,103166286088,171857090008,34489831978,83531020,17183872758,7509190,17207202906,61772558,152995200,85954072820,85989297550,68801301990,68812999758,17223585696,17249242618,17308222768,137445575916,17236691466,17201564622,34397555100,51548850536,51558680870,72909562,50103904,51590530324,17242849702,1084000005,85954068890,17191831134,137455240626,68744185278,43582382,34409611606,24413492,17202873542,17181902128,85903836428,51558024110,3572714] 95 [(89,6)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good97 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+97)) :=
  ⟨unpack [34894408086,18206920078,35044318146,18086509128,34567911358,69686405020,69695677294,17752908956,17781383692,17375426346,52503521000,17354979198,34630005968,51660322836,17964747914,52218190266,69725982164,35509270579,103633413216,86774659932,890517430,103609525688,35341047768,120554549646,51834941722,121203074232,86119445338,189859736702,35222435808,121209887526,54129706,197128686,51938322762,349039556,34779457432,247885596,86799919204,51654029540,327805226,68905725320,35264665936,52253050544,7237234,17889085098,18099603108,137829180256,138153574936,189719361404,68749519804,34789285582,138213832172,17898520002,34795969238,154740614294,321412526,68992523166,69142434516,34990602100,51770545394,53150465049,86287567170,17430760272,69090033230,17685523902,137485109016,69191870694,17230447818,413806232,34399601236,205405172,85990555144,103117634746,17218288686,386278592,17479478038,34760558890,17274645896,17398998644,51544599992,86014568968,154946080676,87041906,85998052032,17210418016,34454216342,68974511910,51686644172,86109589138,34590165140,171821340828,86101953604,68758248060,51551803852,13211732,17370973754,51549148750,77337424,34517550936,17318545854,68803595996,51621268562,51545608076,20188820,34363903650,51643909556,34049296,70486530,68760505176,68807393850,17197140514,34433533200,34371766678,29624546,17236461226,51603571442,17243537478,85906425678,10454696,17194386778,154621018166,137478504502,51540493642,2589946,36545987025,68741858240,34374550500,17206313604] 97 [(41,56)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good98 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+98)) :=
  ⟨unpack [17912845907,17325488207,17912189619,17389483103,34390177453,137751687005,237662557,86235933667,52430515257,154731672039,17227182407,68941769581,18051604129,120427391607,17253800993,55154199,120403528281,17207661427,17197273541,34486584115,103135283223,75629399,46401483,85918222027,17210541563,17213654343,17225450383,17193993793,68739662973,51549701247,34372551757,17191928809,17188914131] 98 [(96,2),(16,82),(56,42)] (by decide +kernel)⟩

set_option maxRecDepth 32000 in
private def good99 : PLift (∀ q, 10000 ≤ q → q < 10000000 → Good (100*q+99)) :=
  ⟨unpack [18214355712,137580869950,34559948752,34514237378,17220860122,52530681110,35043104488,86346787294,17842132986,17608796108,18064911794,52324545722,120701141736,34417593610,51890037906,17421344868,51675441014,17305215596,113975110,17296989978,17191313454,17299610738,34407750160,143954390,34505559850,137531691700,17266675778,70815344,120313941552,17208871392,51606127980,34362820948,51541870456,85956657720,17224106346,39256678,17207067432,1096090517,103109001894,88064689005] 99 [(9,90),(69,30),(49,50)] (by decide +kernel)⟩

private theorem block0 : Covered 0 := by
  intro m hm
  interval_cases m
  · exact good0.down
  · exact good5.down
  · exact good10.down
  · exact good15.down
  · exact good20.down
  · exact good25.down
  · exact good30.down
  · exact good35.down
  · exact good40.down
  · exact good45.down
  · exact good50.down
  · exact good55.down
  · exact good60.down
  · exact good65.down
  · exact good70.down
  · exact good75.down
  · exact good80.down
  · exact good85.down
  · exact good90.down
  · exact good95.down

private theorem block2 : Covered 2 := by
  intro m hm
  interval_cases m
  · exact good2.down
  · exact good7.down
  · exact good12.down
  · exact good17.down
  · exact good22.down
  · exact good27.down
  · exact good32.down
  · exact good37.down
  · exact good42.down
  · exact good47.down
  · exact good52.down
  · exact good57.down
  · exact good62.down
  · exact good67.down
  · exact good72.down
  · exact good77.down
  · exact good82.down
  · exact good87.down
  · exact good92.down
  · exact good97.down

private theorem block3 : Covered 3 := by
  intro m hm
  interval_cases m
  · exact good3.down
  · exact good8.down
  · exact good13.down
  · exact good18.down
  · exact good23.down
  · exact good28.down
  · exact good33.down
  · exact good38.down
  · exact good43.down
  · exact good48.down
  · exact good53.down
  · exact good58.down
  · exact good63.down
  · exact good68.down
  · exact good73.down
  · exact good78.down
  · exact good83.down
  · exact good88.down
  · exact good93.down
  · exact good98.down

private theorem block4 : Covered 4 := by
  intro m hm
  interval_cases m
  · exact good4.down
  · exact good9.down
  · exact good14.down
  · exact good19.down
  · exact good24.down
  · exact good29.down
  · exact good34.down
  · exact good39.down
  · exact good44.down
  · exact good49.down
  · exact good54.down
  · exact good59.down
  · exact good64.down
  · exact good69.down
  · exact good74.down
  · exact good79.down
  · exact good84.down
  · exact good89.down
  · exact good94.down
  · exact good99.down

theorem throughBillion : ∀ n, 0 < n → n ≤ 1000000000 → Good n :=
  bound block0 block2 block3 block4 OMA.R_oeis_a308566_R1_H2_R1.throughMillion

end G100

theorem OMA.solution : OMA.R_oeis_a308566_R1_H2_R1.H1 := by
  intro n lo hi _
  exact G100.throughBillion n (by omega) hi
