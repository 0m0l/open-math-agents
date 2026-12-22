import OMAReductions.R_oeis_a303389_R1_H2_R1
/-!
A303389 finite interval. Credit to OEIS A303389 and the authors of
R1 and R1.H2.R1 for the problem and interval. Inspired by the use of
packed polynomial products in PR #183715 for A308662.

After eliminating n = 5m+1 by induction, we work modulo 125. First
combine selected residue pairs of triangular numbers. Each uses a
product of two polynomials evaluated at 1024. Their exponents are
distinct after dividing out the residue. One polynomial has at most
716 exponents, so every coefficient fits in ten bits. A shift accounts
for the sum of the residues. Two unions of shifts add powers of five,
starting at 125. Fixed exceptions use explicit witnesses with powers
starting at 25, except 539342699 which is handled separately.

The pair selection and extra witnesses were generated externally.
Their validity and the coverage of each interval are kernel checked.
-/
namespace Cert125
def tri (i : Nat) := i*(i+1)/2
def ix (s t : Nat) :=
  if s=12 then 25*t+12 else
  let b := if s=2 || s=7 then 25 else 125
  b*(t/2)+(if t%2=0 then s else b-1-s)
def off (s i : Nat) := tri (ix s i) / 125

def seq (r s : Nat) : Nat → Nat → Nat
  | 0, i => if i < r then 1 else 0
  | d+1, i =>
    let j := i + 2^d
    if i < r then
      seq r s d i + (seq r s d j <<< (10*(off s j-off s i)))
    else 0

def group (r : Nat) : Nat :=
  let s := ([0,1,0,2,0,35,3,0,0,0,4,16,0,0,0,5,61,0,0,0,59,6,0,0,0,50,23,0,7,0,39,28,0,0,0,45,8,0,0,0,55,36,0,0,0,9,18,0,0,0,24,48,0,0,0,10,53,0,0,0,29,33,0,0,0,19,11,0,0,0,40,43,0,0,0,25,51,0,12,0,60,46,0,0,0,20,58,0,0,0,30,13,0,0,0,34,56,0,0,0,49,26,0,0,0,14,21,0,0,0,54,41,0,0,0,44,38,0,0,0,15,31,0,0,0] : List Nat).getD r 0
  if s ≤ 61 && tri s % 125 == r then seq (if r%5=3 then (if s=12 then 1790 else 3580) else 716) s (if r%5=3 then 12 else 10) 0 <<< (10*off s 0) else 0

def pair (u v : Nat) : Nat :=
  ((group u * group v) <<< (10*((u+v)/125))) % (1 <<< 80000000)

def combine (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u,v)::ps => if (u+v)%125 == r && v%5 != 3 then pair u v ||| combine r ps else 0

def spread (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spread x i ||| (x <<< (10*5^i))

def crop (x : Nat) := x % (1 <<< 80000000)
def cover (x : Nat) := crop (spread (crop (spread x 10)) 10)
def compress : Nat → Nat → Nat
  | 0, x => x
  | d+1,x => compress d (x ||| (x >>> (2^d : Nat)))
def stripe (n : Nat) := ((1 <<< (10*n))-1)/1023
def lowMask (a : Nat) := 2^a-1
def spread10 (x : Nat) := compress 3 (x ||| (x >>> 2))
def ticket (x : Nat) :=
  if x=0 then 539342699 else
  tri (x%65536) + tri ((x/65536)%65536) + 25*(5^((x/4294967296)%16) + 5^(x/68719476736))

def fixes (r : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if ticket x % 125 == r then
      fixes r xs ||| (1 <<< (10*(ticket x/125))) else 0

def check (ws : List Nat) (r : Nat) (ps : List (Nat × Nat)) :=
  (((fixes r ws ||| spread10 (cover (combine r ps))) ||| lowMask 80000) &&& stripe 8000000) == stripe 8000000

end Cert125


namespace Cert125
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

end Cert125


namespace Cert125
open Finset

theorem scaled (x q : ℕ) : x <<< (10*q) = x*B^q := by
  rw [Nat.shiftLeft_eq,base_pow]

theorem twice (k : ℕ) : 2*tri k = k*(k+1) := by
  rw [tri,mul_comm 2]
  exact Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)

private theorem period (b s t x : ℕ)
    (h : x = b*t+s ∨ x+s+1 = b*t) (hb : 125 ∣ b*b) (hs : 125 ∣ b*(2*s+1)) :
    tri x % 125 = tri s % 125 := by
  have h₁ : 125 ∣ b*b*(t*t) := dvd_mul_of_dvd_left hb _
  have h₂ : 125 ∣ b*(2*s+1)*t := dvd_mul_of_dvd_left hs _
  rcases h with h | h
  · have g : 2*tri x = 2*tri s + b*b*(t*t) + b*(2*s+1)*t := by
      rw [twice,twice,h]; ring
    omega
  · have g : 2*tri x + b*(2*s+1)*t = 2*tri s + b*b*(t*t) := by
      rw [twice,twice]
      calc
        _ = x*(x+1)+(2*s+1)*(b*t) := by ring
        _ = s*(s+1)+(b*t)^2 := by rw [←h]; ring
        _ = _ := by ring
    omega

theorem ix_res (s i : ℕ) (hs : s ≤ 61) : tri (ix s i) % 125 = tri s % 125 := by
  unfold ix
  by_cases h : s=12
  · subst s; rw [if_pos rfl]
    exact period 25 12 i _ (Or.inl rfl) (by decide) (by decide)
  rw [if_neg h]
  let b := if s=2 || s=7 then 25 else 125
  change tri (b*(i/2)+(if i%2=0 then s else b-1-s)) % 125 = _
  have hb : 125 ∣ b*b ∧ 125 ∣ b*(2*s+1) ∧ s < b := by
    unfold b; split
    · rename_i h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with rfl | rfl <;> decide
    · exact ⟨by decide, dvd_mul_right _ _,by omega⟩
  split
  · exact period b s (i/2) _ (Or.inl rfl) hb.1 hb.2.1
  · exact period b s (i/2+1) _ (Or.inr (by rw [Nat.mul_succ]; omega)) hb.1 hb.2.1

theorem ix_mono (s : ℕ) (hs : s ≤ 61) : StrictMono (ix s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold ix
  by_cases h : s=12
  · simp only [h,if_true]; omega
  simp only [h,if_false]
  by_cases hh : s=2 ∨ s=7
  · rcases hh with rfl | rfl <;> norm_num <;> split <;> split <;> omega
  · have f : ¬s=2 := by omega
    have g : ¬s=7 := by omega
    simp only [f,g,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
    split <;> split <;> omega

theorem off_mono (s : ℕ) (hs : s ≤ 61) : StrictMono (off s) := by
  intro a b h
  have ha := ix_res s a hs
  have hb := ix_res s b hs
  have hlt := ix_mono s hs h
  have htri : tri (ix s a) < tri (ix s b) := by
    have k := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < ix s a+1)
    have l := Nat.mul_le_mul_left (ix s b) (by omega : ix s a+1 ≤ ix s b+1)
    have := twice (ix s a)
    have := twice (ix s b)
    omega
  unfold off
  omega

theorem seq_spec (r s d i : ℕ) (hs : s ≤ 61) :
    ∃ F : Finset ℕ, seq r s d i * B^(off s i) = val F ∧ F.card ≤ min (2^d) (r-i) ∧
      ∀ t ∈ F, off s i ≤ t ∧ t < off s (i+2^d) ∧ ∃ a, tri a = 125*t+tri s%125 := by
  induction d generalizing i with
  | zero =>
    rw [seq]
    split
    · rename_i h
      have gt := off_mono s hs (show i < i+1 by omega)
      have eq := ix_res s i hs
      refine ⟨{off s i},by simp [val],by simp; omega,?_⟩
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
      have h : off s i ≤ off s j ∧ off s j ≤ off s (i+2^(d+1)) := by
        constructor <;> apply (off_mono s hs).monotone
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

theorem group_spec (r : ℕ) :
    ∃ F : Finset ℕ, group r = val F ∧ (r%5 ≠ 3 → F.card ≤ 1023) ∧
      ∀ t ∈ F, ∃ a, tri a = 125*t+r := by
  unfold group
  dsimp only
  generalize List.getD _ _ _ = s
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [scaled]
    obtain ⟨F,he,hn,hf⟩ := seq_spec
      (if r%5=3 then (if s=12 then 1790 else 3580) else 716) s (if r%5=3 then 12 else 10) 0 h.1
    rw [h.2] at hf
    refine ⟨F,he,?_,fun t ht => (hf t ht).2.2⟩
    intro hn3
    simp only [if_neg hn3] at hn
    omega
  · exact ⟨∅,by simp [val],by simp,by simp⟩

theorem lower_spec (v l k : ℕ) (hh : (v % (1 <<< l)).testBit k = true) :
    v.testBit k = true := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true] at hh
  exact hh.2

theorem pair_spec (u v q t : ℕ) (hv : v%5 ≠ 3) (ht : t < 10)
    (h : (pair u v).testBit (10*q+t) = true) :
    ∃ a b, tri a + tri b = 125*q+(u+v)%125 := by
  obtain ⟨F,f,_,hf⟩ := group_spec u
  obtain ⟨G,g,hg,gg⟩ := group_spec v
  have b := lower_spec _ _ _ h
  rw [scaled,f,g] at b
  obtain ⟨i,hi,j,hj,he⟩ := val_read F G ((u+v)/125) q t (hg hv) ht b
  obtain ⟨a,ha⟩ := hf i hi
  obtain ⟨b,hb⟩ := gg j hj
  exact ⟨a,b,by omega⟩

theorem combine_spec (r q t : ℕ) (ps : List (ℕ × ℕ)) (ht : t < 10)
    (h : (combine r ps).testBit (10*q+t) = true) :
    ∃ a b, tri a + tri b = 125*q+r := by
  induction ps with
  | nil => simp [combine] at h
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    rw [combine] at h
    split at h
    · rename_i e
      simp only [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
        rw [← e.1]
        exact pair_spec u v q t e.2 ht h
      · exact ih h
    · simp at h

end Cert125


namespace Cert125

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

theorem crop_spec (x k : ℕ) (h : (crop x).testBit k = true) : x.testBit k = true := by
  exact lower_spec _ _ _ h

theorem spread_spec (x q t d : ℕ) (ht : t < 10)
    (h : (spread x d).testBit (10*q+t) = true) :
    ∃ k u, u+5^k=q ∧ x.testBit (10*u+t) = true := by
  induction d with
  | zero => simp [spread] at h
  | succ d ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      refine ⟨d,q-5^d,by omega,?_⟩
      rw [show 10*(q-5^d)+t = 10*q+t-10*5^d by omega]
      exact h.2

theorem teststripe (q n a x : ℕ) (hl : a ≤ 10*q) (hu : q < n)
    (h : (((x ||| lowMask a) &&& stripe n) == stripe n) = true) :
    x.testBit (10*q) = true := by
  unfold lowMask at h
  have hh := stripe_bit q n hu
  rw [← beq_iff_eq.mp h,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one] at hh
  simpa only [show ¬10*q<a by omega,decide_false,Bool.or_false] using hh.1

def Good (n : ℕ) : Prop := n = 539342699 ∨
    ∃ a b c d, tri a + tri b + 25*(5^c+5^d) = n

theorem fixes_spec (r q : ℕ) (ws : List ℕ)
    (h : (fixes r ws).testBit (10*q) = true) : Good (125*q+r) := by
  induction ws with
  | nil => simp [fixes] at h
  | cons x xs ih =>
    rw [fixes] at h
    split at h
    · rename_i hx
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      rw [beq_iff_eq] at hx
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      have eq : 125*q+r=ticket x := by omega
      rw [eq,ticket]
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,_,_,_,rfl⟩
    · simp at h

theorem spread10_spec (x k : ℕ) (h : (spread10 x).testBit k = true) :
    ∃ t < 10, x.testBit (k+t) = true := by
  obtain ⟨t,ht,e⟩ := compress_spec 3 (x ||| (x >>> 2)) k h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at e
  rcases e with e | e
  · exact ⟨t,by omega,e⟩
  · exact ⟨2+t,by omega,by rw [show k+(2+t)=2+(k+t) by omega];exact e⟩

theorem unpack (ws : List ℕ) (r : ℕ) (ps : List (ℕ × ℕ)) (h : check ws r ps = true) :
    ∀ q : ℕ, 8000 ≤ q → q < 8000000 → Good (125*q+r) := by
  intro q lo hi
  let x := combine r ps
  unfold check at h
  have good := teststripe q 8000000 80000 (fixes r ws ||| spread10 (cover x)) (by omega) hi h
  rw [Nat.testBit_or,Bool.or_eq_true] at good
  rcases good with good | good
  · exact fixes_spec r q ws good
  obtain ⟨t,ht,a⟩ := spread10_spec (cover x) _ good
  obtain ⟨c,u,hc,b⟩ := spread_spec _ q t 10 ht (crop_spec _ _ a)
  obtain ⟨d,v,hd,g⟩ := spread_spec _ u t 10 ht (crop_spec _ _ b)
  obtain ⟨i,j,hj⟩ := combine_spec r v t ps ht g
  refine Or.inr ⟨i,j,c+1,d+1,?_⟩
  simp only [pow_succ]
  omega

end Cert125

/-!
The earlier reduction uses dilation by 25. Multiplication by 2+i in the
sum of two odd squares gives dilation by 5. This removes every index
congruent to 1 modulo 5. For the finite remainder we use powers starting
at 25 with one explicit exception. Modulo 25, H1 needs at most three
unordered pairs of triangular residues per row. For H2 one summand is
always of the form T(5b+2) = 25 T(b)+3.
-/ 

namespace OMA.R_oeis_a303389_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r q : ℕ, r < 25 → (r % 5 = 0 ∨ r % 5 = 2) → 40000 ≤ q → q < 40000000 →
    ∃ a b c d : ℕ,
      let w := a*(a+1)/2 + b*(b+1)/2
      w % 25 = r ∧ w / 25 + 5^c + 5^d = q

def H2 : Prop :=
  ∀ r q : ℕ, r < 25 → (r % 5 = 3 ∨ r % 5 = 4) → 40000 ≤ q → q < 40000000 →
    25*q+r ≠ 539342699 → ∃ a b c d : ℕ,
      let w := a*(a+1)/2 + 3
      w % 25 = r ∧ w / 25 + b*(b+1)/2 + 5^c + 5^d = q

private theorem gaussian (a b : ℕ) (h : a ≤ b) :
    ∃ x y : ℕ, x*(x+1)/2 + y*(y+1)/2 = 5*(a*(a+1)/2 + b*(b+1)/2)+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨3*a+t+1,a+2*t,?_⟩
  have e (z : ℕ) : z*(z+1)/2*2 = z*(z+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  nlinarith only [e a,e (a+t),e (3*a+t+1),e (a+2*t)]

theorem lift5 (n : ℕ) (h : ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = n) :
    ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = 5*n+1 := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have g : ∃ x y : ℕ, x*(x+1)/2 + y*(y+1)/2 = 5*(a*(a+1)/2 + b*(b+1)/2)+1 := by
    rcases le_total a b with u | v
    · exact gaussian a b u
    · rw [add_comm (a*(a+1)/2)]
      exact gaussian b a v
  obtain ⟨x,y,hg⟩ := g
  exact ⟨x,y,c+1,d+1,by rw [hg,pow_succ,pow_succ]; ring⟩

private theorem dilate (b : ℕ) :
    (5*b+2)*(5*b+2+1)/2 = 25*(b*(b+1)/2)+3 := by
  have e (z : ℕ) : z*(z+1)/2*2 = z*(z+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  nlinarith only [e b,e (5*b+2)]

theorem main : H1 → H2 → OMA.R_oeis_a303389_R1_H2_R1.H1 := by
  intro h₁ h₂ n lo hi _
  suffices all : ∀ m : ℕ, 1 < m → m ≤ 1000000000 →
      ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = m from all n (by omega) hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hl hu
    by_cases small : m ≤ 1000000
    · exact OMA.R_oeis_a303389_R1_H2_R1.throughMillion m hl small
    by_cases endp : m = 1000000000
    · exact ⟨6567,44236,0,1,by rw [endp]; decide⟩
    by_cases ex : m = 539342699
    · exact ⟨8241,31792,1,1,by rw [ex]; decide⟩
    by_cases hm : m % 5 = 1
    · have t := lift5 (m/5) (ih (m/5) (by omega) (by omega) (by omega))
      rwa [show 5*(m/5)+1 = m by omega] at t
    let r := m%25
    let q := m/25
    have he : 25*q+r=m := by dsimp [q,r]; omega
    have hr : r < 25 := by dsimp [r]; omega
    by_cases f : r%5=0 ∨ r%5=2
    · obtain ⟨a,b,c,d,h⟩ := h₁ r q hr f (by omega) (by omega)
      dsimp only at h
      refine ⟨a,b,c+2,d+2,?_⟩
      simp only [pow_add,show 5^2=25 by decide]
      omega
    · obtain ⟨a,b,c,d,h⟩ := h₂ r q hr (by omega) (by omega) (by omega) (by omega)
      dsimp only at h
      refine ⟨a,5*b+2,c+2,d+2,?_⟩
      simp only [dilate,pow_add,show 5^2=25 by decide]
      omega

end OMA.R_oeis_a303389_R1_H2_R1_H1_R1

namespace Cert125
open OMA.R_oeis_a303389_R1_H2_R1_H1_R1

def Covered (a b : ℕ) : Prop :=
  ∀ n, 1000000 ≤ n → n < 1000000000 → (n%5=a ∨ n%5=b) → Good n

theorem first (h : Covered 0 2) : H1 := by
  intro r q hr hn hlo hhi
  rcases h (25*q+r) (by omega) (by omega) (by omega) with e | ⟨a,b,c,d,he⟩
  · omega
  · exact ⟨a,b,c,d,by unfold tri at he; dsimp only; omega⟩

theorem residues (a : ℕ) : tri a % 5 = 0 ∨ tri a % 5 = 1 ∨ ∃ b, tri a=25*tri b+3 := by
  let t := a%5
  let b := a/5
  have hl : t < 5 := by omega
  have h : 2*tri a = 25*(b*b)+5*b*(2*t+1)+t*(t+1) := by
    rw [twice,show a=5*b+t by omega]
    ring
  by_cases e : t=2
  · right;right;use b
    rw [e] at h
    nlinarith only [h,twice b]
  interval_cases t <;> omega

theorem second (h : Covered 3 4) : H2 := by
  intro r q hr hn hlo hhi ex
  rcases h (25*q+r) (by omega) (by omega) (by omega) with e | ⟨a,b,c,d,he⟩
  · contradiction
  have one : (∃ j, tri a=25*tri j+3) ∨ (∃ j, tri b=25*tri j+3) := by
    by_contra! hh
    have a' := residues a
    have b' := residues b
    simp only [hh.1,hh.2,exists_false,or_false] at a' b'
    omega
  rcases one with ⟨j,g⟩ | ⟨j,g⟩
  · rw [g] at he
    exact ⟨b,j,c,d,by unfold tri at he; dsimp only; omega⟩
  · rw [g] at he
    exact ⟨a,j,c,d,by unfold tri at he; dsimp only; omega⟩

end Cert125

namespace Cert125

set_option maxRecDepth 16000 in
private def good0 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+0)) :=
  ⟨unpack [2868518139,212800921643,277430221419,71150224386,2408457724,277348615518,2381847938,74983808381,70697031135,551405961662,138671048871,413476209445,1432619425,70153078035,550796866507,69952808249,1339822438,138449139041,1209146499,1072835464,344816291294,413325797755,1224802819,1179652025,1097407339,986981144,1016077913,1092092788,69760848636,1045302499,69629124936,482025543281,921771204,275874711088,207029080502,138220804356,550500308707,138112278186,138117847535,69437755086,481685737036,667092099,138034024422,138041167091,69347312811,206719029607,69324704211,540676599,206764246262,69315462624,436803029,462622488,412779809660,482018900,137931784311,137887483735,412752282304,378080438,275278334419,69133992686,331615894,275277021273,69074028336,137769191916,275198708294,321128275,275216400969,137757393006,206405831658,343913201818,300745244,296484938,231016900,245696188,73279799870,187697919,68934109210,137676194761,204801900,137662694541,224723288,275071894713,275085263138,412502262654,179832129,137625994096,137606660531,68885545299,137603121172,131663284,137592242266,137568060447,206296973571,128778850,130744550,126091589,68847271936,73124479845,68841046311,122224850,206276067808,68818437105,93389900,137513927701,68817715499,73104818756,92340613] 0 [(45,80),(5,120),(55,70),(20,105),(30,95),(60,65)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good2 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+2)) :=
  ⟨unpack [689504332774,414788963078,140188910276,139461615906,2385066369,414646222117,2275295269,139884958123,277173842720,277306409338,2237793449,139539453034,139243368571,413724135695,139272528586,1719079037,139016934286,138949954109,70134927765,413467554692,207281140595,70042524945,207566209952,1402013426,550965354400,413526205355,413615329875,1312754037,344889954334,207436451645,1263600319,1247674934,413539503260,1132206712,1129059264,1082071879,275733882198,997528437,138127478984,635442312,412971110192,557585699,538449214,421469294684,206660310307,138021112646,69295605875,586416504,412785841178,566625824,532546962,137863041509,427037064,483199501,69209227890,137808121896,333974224,367395787,353633074,320997001,332464876,313984712,275184681081,260049269,275160564528,217123484,268566804,206399145762,481251493251,244647126,210110662,237109676,210437287,206332168267,137613346801,178980469,137644146859,203882579,150603751,137632481286,68912545898,146162648851,162726001,148177537,68871389437,206296777220,137167051,206253000034,137567142109,68846354740,137565176159,91620654,100664429,137525658826,210565857666,68828136012,112591176,68829118762,274971034231,137507177486] 2 [(26,101),(51,76),(41,86),(11,116),(21,106),(6,121)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good3 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+3)) :=
  ⟨unpack [] 3 [(28,100),(3,0),(78,50)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good4 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+4)) :=
  ⟨unpack [] 4 [(3,1),(28,101)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good5 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+5)) :=
  ⟨unpack [2879916414,2779982864,140229811682,346197464783,2420516219,2485388903,277276525408,208472183957,2200316403,345858642414,139239508700,70422449446,276758083947,1667901089,276363228498,1687229654,276525089113,1440164810,138788284975,207245358293,1362498185,69846313200,138661796941,1294270778,138619918507,1223559629,138492711856,275725887048,69746036665,275785843497,138193279231,138259726846,69487231596,767361528,138176563182,654312819,659947860,138046475251,137971765682,138020847831,137972092057,275441124572,275426772929,137986835556,275353309122,206696087886,384701779,412823060815,137929752850,137893448331,412785706700,338105278,468255485,275322831873,137834725526,68986539971,69061838760,412656992526,341443084,240454928,296813603,290325035,275142346154,210707023339,137631566701,275140641547,189663939,141987217762,215615444,137674228957,228328569,233570678,412484897044,141960282521,137662431432,412531752969,137641461082,481210663112,186123935,213319949,416809681165,180552660,412491776794,184091403,137583789756,166396629,162529399,129107110,147390899,147062889,121242514,131727410,137567666475,137539224682,343707747074,90113060,68828856650,91751364,106824074,98239153,101580914,210552946793,74646454,77661035,90767809,94371994,137529721182,69141424] 5 [(15,115),(40,90),(55,75),(50,80),(0,5),(20,110)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good7 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+7)) :=
  ⟨unpack [71604765543,414744401360,70865545440,2660830457,71379320918,70525872267,414610824247,139273064281,2051145824,1914504079,1708724124,1549664979,211698462928,344975481511,413371217970,1352864781,1385826479,70034528618,1234568829,138520829341,1133185282,138557195503,275814489951,932450681,619084846181,877072769,874644754,755504084,812386407,206748652115,69323131620,142320536082,206673613642,69285577140,137868416053,137913503604,499582224,423235181,275350160868,428346509,137909371678,137869723628,137857926586,289542281,69115380680,137823716801,137800124779,137798943778,137720498729,68983786317,206457340667,275158926648,275149948376,68992959892,281346064,68949903743,278724806,259261807,226494557,68983325050,137702146354,219297153652,250413782,206376404890,236782131,68935616035,206332299664,232194314,68947083885,227934484,216793306,68897474280,208797957,137645130226,191431529,481174028741,173736082,162726806,68876501990,68849960493,137590538878,68843537850,348037579545,149946979,137574023779,68825187392,68846485517,137556329104,137561047378,122421531,68837311035,137554166428,137548596003,119669014,96207914,118161556,103613274,68828463642,108527924,107020306,93586056,90636894,137528935003,68800938800,206247428664,68806509145,343680025164] 7 [(41,91),(16,116),(21,111),(56,76),(36,96),(46,86)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good8 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+8)) :=
  ⟨unpack [] 8 [(28,105),(3,5),(78,55)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good9 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+9)) :=
  ⟨unpack [] 9 [(28,106),(3,6),(78,56)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good10 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+10)) :=
  ⟨unpack [2862945070,2784894074,2653557320,2502754393,2322531339,70712375079,138876098166,138876092790,138864296631,138841362115,138504582821,1134047519,1357842868,1147873570,1332937893,276169625818,276151927689,348997948921,1062607139,69844338954,275769533358,888609143,550455746077,275589897183,138136918076,138160442065,637928518,69347246480,625869329,596707720,138006105366,587794524,593757820,344153131844,138014359867,206716077176,69154247579,485297689,481364470,495125489,457706454,69104112360,69215256920,448269195,436798820,137873065006,343924019023,137819326041,69021270256,261097704,137736749571,481268991597,137699395365,281477769,284033029,237242595,137717154091,273285720,244384118,235536774,218497893,190710824,343772955873,206336033582,68877026130,161546695,137600499967,142476209,137572581936,343699555459,123142493,68842357040,137543156717,121831518,206279671962,99222268,100860393,68825251850,68823351356,137540796541,137539158040,73099641636,137532342751,91422969] 10 [(55,80),(30,105),(45,90),(40,95),(60,75),(15,120)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good12 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+12)) :=
  ⟨unpack [71170285113,414863672405,140050643424,2504530924,2401306524,2353470814,1909478514,139738481683,276931223771,1708932102,551567951590,70488820080,69893309700,138788213596,1063399852,138717104851,344572440809,276017455530,413574367752,413555688002,69710261247,550898832787,207276217160,138384188858,1032592352,413427108393,413350435043,793062044,1016202454,925565619,69494185470,275669982008,801706961,275720569930,138233644924,738005027,606739586,558112649,275545129898,616564961,621806311,69322605140,536611599,481576092279,137976087956,137899741501,137975431974,344127963714,458493777,137949873906,412834660743,425856869,487982027,344054366599,137869263121,69055547615,142010682804,275226625053,69008359472,137725542691,255002252,137694283224,137654634949,137697035183,137698673433,141956155467,256115086,137691987974,137673311174,68952326715,137672655324,207619734,232194234,161417274,194053027,141929415404,73206857946,68899438863,159777849,115541686,137573172291,147194402,137586147474,141295879,137565963046,68851924995,141862240404,274972476705,412427354555,343704273882,412422570590,97715377,99484611,68808147815,137540272156,137536798983,274972475455,274961531521,412388163790] 12 [(31,106),(56,81),(66,71),(41,96),(21,116),(46,91)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good13 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+13)) :=
  ⟨unpack [] 13 [(3,10),(28,110),(78,60)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good14 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+14)) :=
  ⟨unpack [] 14 [(28,111),(3,11),(78,61)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good15 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+15)) :=
  ⟨unpack [2882865433,2449088005,414577802710,212751683438,2039168024,418563439320,139532442305,139423655011,1995901330,74843823240,1781866299,139175333902,1711740434,69812238130,550779106087,1097084255,207454341841,1264521255,276074273949,211400012563,275924199618,1236272774,348958564134,1143605869,1016404708,138538320691,952573405,555071506203,138467804166,207087080513,69647733744,942083969,894503669,275598415928,138255860396,635640933,569778383,275650513118,782828159,275560139149,615712630,348509963434,579275849,427628894,498013194,69219521465,412773586374,275427428458,532154884,275406783124,528482799,69223122600,137885253836,441713274,386010130,69142184555,69080190019,388235719,206542078241,412694938075,69066164541,68989422720,315228289,137713223677,293536154,267715714,274596299,73255552436,249693030,137670886980,68935747316,233964630,137674228027,146254660248,137663349105,223084708,201852054,206317029513,68911760394,68913791535,343789338838,137628287605,184812409,178913604,163185380,144834839,116589629,68855398430,108135530,117637755,107086708,108462830,112656633,343705518399,105840899,101908629,92013129,96272384,68815093894,68812472320,80609979] 15 [(20,120),(45,95),(35,105),(55,85),(5,10),(0,15)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good17 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+17)) :=
  ⟨unpack [70885007677,2552366547,139211136826,2228100691,70478222955,1895704899,1861625797,414055280163,1836713147,139052659188,1496725466,1589318147,139032658426,70239325083,551134566757,138685197276,413651572045,1309153624,1170025166,1304696534,551043139492,550768750285,207438876324,211454210126,1106323134,276062213091,413519840150,413151867045,977347841,1108414966,138472526744,1067974922,275648031268,1029637122,413210975732,275836113508,138327694319,206914257467,69300981625,571543489,448665489,206651790032,137996861541,69267424630,69266244740,472584122,474222369,412812511907,506790091,497615654,275255923385,69177444880,487325747,463865074,137832696931,550031919982,69067345602,137852355213,410452466,376702914,412663089282,275210046135,69081630235,206495680855,341837179,275192023260,206403078824,137737536244,549797626207,291700897,343871063052,68999512077,137705882563,73268135154,265814047,137700311741,189926066,275083561060,68951868525,215352594,196478566,209256979,137638379663,146016249,206324762074,138020709,130156119,158991149,151585694,68854351170,138018959,119997159,137558295244,110625716,141823444297,137551741486,101319547,113770872,101319264,99680797,137537978791,73092498211,75236191] 17 [(21,121),(46,96),(66,76),(51,91),(1,16),(26,116)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good18 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+18)) :=
  ⟨unpack [] 18 [(3,15),(28,115),(78,65)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good19 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+19)) :=
  ⟨unpack [137539617830] 19 [(3,16),(28,116),(78,66)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good20 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+20)) :=
  ⟨unpack [139764786720,414576503114,71419507990,2438289019,415095265931,2384484174,140157658895,2466389848,139786457737,345616234720,1786137914,345104976378,1419514104,551038297061,275967719392,413680338456,1099640214,1127488748,69938119560,1203176473,69597999276,1184565434,1143278840,344756060845,138584196031,987308740,550847580162,69793617276,1102315699,728771090,923080290,138345318137,412983301535,206909079697,660214998,413046867039,138081469795,206739673227,641204723,608111623,138071311876,138039918987,142323417092,206685015887,412785120431,69280073925,457118090,69253923855,499385715,137903278626,461964779,69181178751,69179801809,481461666817,206587692167,404357965,206548304337,69067475590,283381579,69086151185,206434340048,206432963456,279511714,137706341762,276496794,137657190941,137684060012,270664365,137670559145,416841532606,137642707020,412555083881,233308415,343826104845,206367491597,226099934,203097254,137642771551,137631564456,194248923,275064685003,137610003551,175243623,68859397576,146473790,149422169,106759664,144834665,68840391310,206283604298,274993513078,117309865,274986697248,108462365,68797072534,108789915,104202489,274979160084,90768054,206257979506,68814111159,79627114,68816076934,71762874] 20 [(60,85),(35,110),(25,120),(70,75),(45,100),(55,90)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good22 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+22)) :=
  ⟨unpack [139581739891,139805530064,70643171505,70680519507,1939936467,482630908269,74771006078,1644830871,207828490304,1225079199,1441858217,138755646214,551029580187,619598780198,619640065520,138734014439,138734472693,1240667642,413457718762,1174932069,903620889,1009458519,207211139579,275915542448,1004407504,275865076858,344362263049,275739251040,138091242316,737483246,69385854735,807276071,69459906507,761594119,596119444,275449254040,623116571,610534859,550279514247,570559767,69195339435,69172205582,601162871,275474023261,538447642,69302617757,275452199940,137917764214,537266621,137975891693,69191864490,444076654,412838397545,517276224,501743892,137938076206,69182357607,137882830731,137865333339,448463946,69131437578,69021798375,275144838678,69058037195,308086467,137761783826,137734063868,137741140939,206408517575,273679329,278921414,241043444,68987388232,246810134,265945229,137691792151,256966844,211552294,73253061216,137665578068,204867354,228787084,212730994,214172349,137641853066,68908745732,146868209,186516194,206327907432,137599583251,206331510992,157025294,137036159,68834362382,127991994,127336696,68832396132,123273517,121307342,68815881330,100467554,113901789,137516155993,137532080789,274971492465,68812275978] 22 [(36,111),(61,86),(46,101),(26,121),(51,96),(71,76)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good23 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+23)) :=
  ⟨unpack [] 23 [(3,20),(28,120),(78,70)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good24 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+24)) :=
  ⟨unpack [] 24 [(3,21),(28,121),(78,71)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good25 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+25)) :=
  ⟨unpack [2829128279,2361611600,2622752839,2361858738,2360607100,2133197825,212119339454,1685263204,413882459229,1366438575,413706497729,1409024825,138815212472,1347424725,1201611600,1309741225,276166280332,138404311281,138681453381,207392145607,619279098503,1179255138,1116733604,138496381497,914163564,413205530816,138224015021,548544039,741802329,69375497136,706741688,695272909,622945896595,608504919,138064168151,275496568394,344192387679,602277279,69273587361,211037587673,137890109356,536088200,578027600,275378278594,563937859,344074751739,137941879310,481482903090,137822015872,478020529,379064759,137894103361,137819000536,481454785346,365954563,206514618983,313526759,343864708493,137754116110,275176358632,206444494908,275139397269,273220263,235210863,237242414,275142673373,68989812736,137708241235,250283513,68931750255,248644888,229377950,68973756720,241172759,239206724,68888562111,220857100,275079366183,137657450610,201851434,68917003049,206355628592,170722234,137604760597,162529950,137585754172,128123075,113640313,114623289,137558884847,118554938,146126537718,88147114,137555542246,274993905733,115343619,206265844277,105120374,102236850,81527888,137536864951,206239302417] 25 [(0,25),(50,100),(55,95),(5,20),(10,15),(65,85)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good27 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+27)) :=
  ⟨unpack [277655730056,2178181229,2601856562,208623116057,2451251301,2245474701,1867333294,1929456062,1677798187,688204415097,413529026303,1439237929,1376653512,138437474851,69878885200,1360266544,1174808109,1317470739,138731720331,138558056156,1225594937,69680968410,344854563304,69929145410,413519512275,1175915076,896085554,1097799134,138480523948,1122172954,994057394,207142522370,138402730066,835133044,69565090437,607919434,620499744,607718629,275516621268,631506012,538448864,412945548010,138037168798,138051257073,602801526,206740457820,560072524,567936062,137990963273,275356061706,531563512,275384371658,137952626448,367397637,344003903756,375261562,358877834,137821225023,379977776,69060460812,137776857334,481313949014,206439450809,296419379,343880368849,137723248706,481287536953,137716564834,68995580720,68996432470,275073731478,259589429,269222401,68934961587,137678030273,230098654,247268026,246940344,245826312,412548596270,213190039,216466176,137600370831,137629729826,137634775631,143919162,412482077040,131466044,107873662,275016253556,68845502787,126025776,206271545870,113246676,206262829809,111280604,114229451,206263485047,137548923086,412391113565,68820796035,274983289245,365157810854,137538961681,74777562,98369634,206246773384,206254637059] 27 [(51,101),(1,26),(36,116),(11,16),(66,86),(61,91)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good28 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+28)) :=
  ⟨unpack [] 28 [(28,0),(3,25),(78,75)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good29 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+29)) :=
  ⟨unpack [] 29 [(28,1),(3,26),(78,76)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good30 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+30)) :=
  ⟨unpack [277600939479,552429625191,277565152572,277594636753,140150114800,2572944710,491984598103,2505377678,139873555150,139658673307,2376605129,2337284628,552107251523,70652151771,2071213684,2092509209,139497374116,345604030919,70232642940,1206135409,69796836189,138583551166,1328679874,1067921204,138694885951,550855120816,1168180789,482013750506,280245637654,138308298382,1039405459,922689553,1022690599,138462298591,875831003,138338768021,275582690822,138221786676,138253897031,550358424842,206911704947,617683110,538711554,69363630545,138045492446,275460460623,138074981857,481494112662,586220535,541001335,538378985,461376644,69180131570,137895675050,412743108794,401082535,69132616370,137778040071,412659288076,349635284,297863285,68957309989,481292583037,275580085,137703327366,276562679,137712828731,73251358617,254936344,206423523737,233636860,184813910,228983503,192677735,68947804289,68883908830,214958085,176293485,137613280857,177537319,146802110,137567405857,155649235,137578546696,137565767281,125765164,135660535,275025035498,68850811020,112001694,206277378118,68823679805,108134985,100205284,106103003,96928434,137539486241,137527755646,412405334076,103874784,103219235,137525789211] 30 [(65,90),(40,115),(5,25),(60,95),(75,80),(0,30)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good32 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+32)) :=
  ⟨unpack [208911996065,139944277281,2230716156,139636774156,1860633257,1731202819,1714488807,1490816531,1323704599,69981446743,207526692689,275871970900,138711078156,207313379639,69884449268,1109395234,74020624691,138444804971,830409757,823657056,770248081,691603081,69284272150,275568722801,645399656,412936571298,69286432950,412934734897,69330011718,596248906,138006236446,138041296116,138021439153,137890567766,556796382,556271281,517803439,137976218778,532218954,69113091493,137955248206,519243656,73519137746,458493204,445517156,454690031,424542209,550043058619,206505509690,334299557,343831742994,137686222653,249431499,275139789298,199297507,251855306,213714859,225314379,215484156,237437156,68952981792,137659679886,412531884265,68912350425,343785013486,179438479,275065077818,412490072130,180289557,68899438715,133891806,170787157,140969432,275016058238,68880433493,143262209,138019157,137576120586,68837966842,68845371968,210552423636,123732154,137557115306,105907007,89982074,68824072718,137532736354,68824531045,68819288167,68817977595] 32 [(61,96),(36,121),(11,21),(46,111),(71,86),(41,116)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good33 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+33)) :=
  ⟨unpack [137644542268] 33 [(3,30),(28,5),(78,80)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good34 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+34)) :=
  ⟨unpack [68834362446] 34 [(28,6),(3,31),(78,81)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good35 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+35)) :=
  ⟨unpack [2735421843,140205167601,2001497259,2337618568,2286174054,75343211900,2378896759,208408619503,620559335728,139056988786,1819220843,139051474461,276229928264,1341860445,687627633974,551072112433,207445566128,275981216643,69896446404,69953456280,138661528561,941763494,981673818,207299023152,138521548115,207283685877,1126565620,138532424871,69691383300,69709400975,344525051644,138426516865,138317731390,934872584,928581599,138312877921,344196063854,138165032615,69323005529,412954133825,511186779,474814895,631768120,581897818,206775058612,589432818,567150568,211028739373,69294162129,137982577391,69241802005,549847709,542966774,508496843,137971368556,446893649,275358549323,400101270,448266359,206506102903,439026143,137779022036,337510854,313590995,283116269,247072919,137720693440,343871325319,271320120,68962223905,275127928078,245695893,343812344000,137682093046,247726770,137652209616,137683075426,275100403188,237896214,275116457989,137675538846,343802119523,185730843,137621145436,68922966975,185729829,137583396641,68889805895,165085299,279314105029,137887794,137553904491,119538018,111411329,107086304,137536209526,90112804,104136814,68811162204,206251753892] 35 [(5,30),(55,105),(10,25),(40,120),(15,20),(45,115)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good37 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+37)) :=
  ⟨unpack [2923431039,139894806866,139893819061,414291029235,208384250694,139271757446,139838754133,277258243578,1562462949,139079072399,1309821614,1649944577,276620248296,1669404636,1275538999,1339301139,1405813327,1374487794,138569852726,138585383633,413489175527,1046161961,138646651551,1192165649,1087771669,138516892008,207185776760,69695180472,275833946555,848566619,69516597597,206873173637,206778933992,413035200880,481660436688,344099591929,627901077,206775976002,275390600105,138019015066,578094252,69274962288,440145199,514853452,69202218510,275405342105,275411239055,493685486,461114714,501745029,206631668560,488964189,348311194653,275343409373,69161714805,69157781910,137776860649,137833218546,387187139,351142539,348717377,481302611451,274990234,201264127,279708409,481281180291,137712959701,137668724649,231737089,137694085731,137694085606,283705934825,243204752,235013064,275051645138,215352377,214172034,68871587745,150603511,185991461,275017041388,123274952,157483304,275035390180,112788752,137571860876,129302919,124387644,103416836,119996827,73130639376,111804577,102629399,98697354] 37 [(56,106),(6,31),(16,21),(66,96),(71,91),(61,101)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good38 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+38)) :=
  ⟨unpack [] 38 [(3,35),(28,10),(78,85)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good39 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+39)) :=
  ⟨unpack [] 39 [(28,11),(3,36),(78,86)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good40 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+40)) :=
  ⟨unpack [277557948477,139962368901,2758411049,140100636055,2459503679,71051516469,71063701695,2112895430,552024278762,276999254477,2209808809,345305199538,1846150430,1746870005,1506950333,687730133119,1384714158,1209803664,138408572856,207077585588,413554772465,138676864305,69912826719,69879077170,138646456441,69921996819,1073091008,967253283,993136408,138337387080,344452564999,413023671921,138233906652,668075208,344232101119,206662342357,138024193027,614400455,206698384832,464590149,275372642763,69286037091,275284498177,546243705,137939979181,69236490944,481692494,404624144,412825682340,407310799,137830208077,434179544,137883225076,550050991371,137887221327,69127113720,402394055,369953180,275206573049,137793767446,69094670430,69062820069,278202459,206446133688,206440563638,283377694,273613519,265093434,275112199963,275138412888,225707833,239796914,137615902852,209388109,137601091266,169412039,206346191063,275047973799,275050267373,343753360360,206302871912,137582805327,144507129,129696533,113050494,126484630,412408611710,137538241577,118620330,68819747666,137550954705,68803363840,68823941345,99287555,68817388019,68802708320,206252081316] 40 [(10,30),(80,85),(5,35),(15,25),(60,105),(65,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good42 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+42)) :=
  ⟨unpack [140361271951,2865959484,139469680419,2577082789,1929142169,139691824944,2281374794,551878726354,482853864043,139438204719,2028211841,1809517144,70245036702,138733497346,70036823785,1017002441,207508017687,70078759015,69948349710,207454929692,1182144366,1207894384,1191642684,138629808536,138623256219,69863607570,1093668616,275859379791,69703567940,413065160007,852695972,206802198722,138149101669,137918093791,412879360125,69181249108,536284991,460460249,275405013823,69153066933,137892529219,137820441211,344015045044,376046519,311495899,137788458988,334628984,321194249,343605929,206467171952,275170068585,280889597,293012647,277087474,275121289,137720496411,275133695118,68927621435,247922884,218433109,68937582077,343771449664,68943675858,137604303136,175704134,220398116,68938891852,137654763976,275024119691,68894852185,158991799,175506316,149489272,206333280674,170787234,206322991177,142083279,137565963241,137559081681,206277116655,117506779,68828332933,120651847,137558294719,117506279,101450466,274988400888,107020616,81134644,78513216,68814242358,206245659417,137537781988] 42 [(46,121),(71,96),(16,26),(6,36),(61,106),(51,116)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good43 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+43)) :=
  ⟨unpack [] 43 [(3,40),(28,15),(78,90)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good44 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+44)) :=
  ⟨unpack [] 44 [(3,41),(28,16)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good45 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+45)) :=
  ⟨unpack [415216174006,2879652389,483800263550,2822642024,415045128560,2573928640,2262897514,139617963251,276462588909,1961498044,1883439584,139266428737,1571891465,139054683370,413844439040,1517158534,555523047773,70169396140,1424031823,138593381812,138627063745,69963026370,1243876894,1244138049,349112961091,1180897944,138589438062,964699324,207205963331,207028101332,275749215993,550716180577,138411511611,954535889,938742004,69693014451,827392859,618810835073,625148059,612762309,602539294,138030350870,581566729,137969797537,454758998,489556515,69204379565,146526241212,451217840,431164364,69121216255,468910619,393873754,69083202801,137710865995,137782624291,321781804,68982213359,206420576273,68994401835,137701687621,275131532259,238487123,137668986612,247988673,237503479,146260820837,201131923,231998214,210305548,275049874467,184811640,481161773261,166724048,156303590,142147923,137570616121,274991874953,68842947109,124780573,68838687205,68840652840,117899329,115933423,68834820376,343710105704,103482114,81200334,100860559,108462244,80872424,76940204,68815094109] 45 [(10,35),(60,110),(70,100),(20,25),(50,120),(80,90)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good47 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+47)) :=
  ⟨unpack [71515321053,689350134899,277524003348,140071077436,2541690221,2532384409,139735874268,345959702347,414000046412,139781277189,70743637710,2078881594,70940891955,70697435550,414433874837,2099189364,688667761527,1842946567,276382368058,1701389099,1709903492,207660916837,138869803576,70075813180,344943038301,70066964685,276163270433,1214912621,1187387899,1247676371,486541820217,994715021,69866229657,138580985976,1099568119,486378309327,1000148199,1019478289,998312346,782704299,921175867,275539042008,275648348783,348522224175,275375856240,275448599048,138002436143,137942472026,69322802203,275371594948,137983430401,595264129,69245472403,548735709,534316771,485493654,206639007812,550144313059,401477942,69144216203,416023284,351144429,372114896,359335221,206526152882,137750120143,137762570743,274467371,290390742,214698942,343870407914,68990665650,68993941882,267583629,257295354,68924475782,245957569,206409957897,177670717,68902061760,204866317,137637069831,195363367,193200271,206338720625,137615310881,164692814,155845771,137611182268,144245942,144245692,144704129,275010158618,106562567,68833706732,86574317,68819944365,102105954,68828660345,100795239,68829446380,101450309,137531753206,137541910666,90964564,137533849768] 47 [(61,111),(11,36),(51,121),(71,101),(76,96),(6,41)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good48 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+48)) :=
  ⟨unpack [] 48 [(3,45),(28,20),(78,95)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good49 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+49)) :=
  ⟨unpack [] 49 [(3,46),(28,21),(78,96)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good50 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+50)) :=
  ⟨unpack [2874744704,2745252444,2816027679,415025741504,693964702456,552304788342,2741048024,140060723647,70983362399,2092907169,2151156364,414405427704,1989616138,139242185926,1891372025,70521716911,1590887924,1403788214,138767638286,138790968022,1180577438,284695669205,413673063204,276172900394,207408858292,276102775873,1164186069,1087833338,69686466786,1019741794,942672888,69600547524,138329918361,413215949204,206910134783,824118875,801177750,748683689,344341480654,138124726235,206859011333,138123412776,344163881968,138069674611,275409737098,599918524,69309957061,567544150,137961538010,137959964821,69192584274,348297302400,137854718076,137923593547,439747844,428540869,69006790920,137781644485,69111645620,354224909,69109351524,206515538372,69027499585,338757588,311952694,275187565369,313524263,296813938,247663313,289603954,272565684,137653521286,279511879,268961063,137716433356,275104008543,137701426406,223479994,137670886610,231998075,412540600929,210699404,214237904,218497263,137631629347,137612624897,137610593126,68897669274,68871193736,135660639,144507634,149422375,206296384258,130679729,131727944,136249438,133038125,137556853510,206285832262,137547088846,124846125,274991940223,137560850441,115671575,97256513,73117008786,68818371545,85198000,112984414,68833771524,108790150,68816077325,274978111643,80872334,95617284] 50 [(75,100),(0,50),(5,45),(10,40),(85,90),(15,35)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good52 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+52)) :=
  ⟨unpack [140127975059,2595631987,139863533071,139822894734,139210147984,1923035351,70352842365,551111821775,276014836770,138768417434,69838579945,275961293838,142998311712,138682240771,550741550952,486192001799,550934020489,275931144306,413226379142,417611652774,138408959631,1030425051,138391065448,138410920591,905251101,876613034,138283585906,275728761143,777786269,689510762,69520524090,639369237,284102295630,69345542337,69315398180,137991950473,495981976,604963144,69296064115,138009838934,412824505278,550211158214,275285284108,550189531882,504037964,69201035715,69069508998,412737143900,380962726,354616862,343893672667,233376362,206446526945,270730612,137719644923,69003313355,243206112,211094149,265814987,271057112,247465459,68955473748,265945124,137684910211,137678225456,275109773695,222561012,412493875125,166856887,207618976,68928406020,137634120448,196346324,181076959,165348801,184680851,68895834373,126551612,153748137,137583984723,68860117098,123077451,137546302531,127205589,68839801448,122618324,137540928559,68839473198,110297801,68834558198,114753662,137553051859,412397208428,137549250821,68807361498,96076162,412390785405] 52 [(1,51),(76,101),(66,111),(86,91),(11,41),(6,46)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good53 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+53)) :=
  ⟨unpack [] 53 [(28,25),(3,50),(78,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good54 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+54)) :=
  ⟨unpack [] 54 [(28,26),(3,51),(78,101)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good55 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+55)) :=
  ⟨unpack [488204010042,209017770257,2518896635,2834105210,2278306554,139818503716,2191202684,139027500276,1754349078,139392852551,1840851704,1894650884,568492766650,1660361760,1509623759,138855121600,1284445053,138726739936,619504212334,1089808034,1152454385,138545469241,138575678482,810624489,69587180946,138302985216,862065128,708778019,780469303,275492639868,676331954,146567534417,571740449,138071704571,573705878,138037560616,275446041597,578946553,531434678,535104160,559677910,475074928,69232298321,344112432683,137826603807,275357303913,344076386308,464586453,206594181432,454164635,275252776454,275318571318,363334839,412811724,137833153841,137777450141,371589210,275235668863,206514946918,305728344,69046108614,137762701441,293536109,137660402300,277807254,216926760,137705358316,206351371022,68977034296,275062983322,238223635,137670951307,68945248371,137657188407,206368801017,197591160,162137553,181141703,481133593780,68892820165,126748553,169017878,163513085,68879712496,206313357887,127075529,275023331597,117638404,206287470611,206285242717,68827612200,137552331532,68842684660,137560784941,119865503,73124479641,111018078] 55 [(15,40),(65,115),(80,100),(75,105),(5,50),(0,55)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good57 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+57)) :=
  ⟨unpack [140335388054,2881683857,208748495762,2342998664,2499944404,70819466225,277225603743,2294946464,483289334408,70882561968,551819741994,139057252511,139168331951,207762625992,413677131148,70120179135,207352900472,1228350539,138797910479,1186931334,1303250009,1278152606,138697641446,138566705941,138641610104,207306495397,870527231,207325694840,1169032931,1153632481,905784107,207243579377,878388106,138452336928,348782532507,413204745665,873464356,805832232,679025157,795019049,69277064242,412816644798,668205629,579211529,477501907,481660109716,69265134450,627704981,572329919,412907211797,348433093315,609027956,138017048876,138013245701,69182362067,550194448369,480448007,137856291703,460786349,492044981,475662106,275299699201,206581991462,137828436386,410321259,378341599,206561018439,308875029,137755692478,412668004422,69098995980,324141254,306447389,68996564145,69003641118,222366331,272696434,272172159,275972409,137702606053,270074607,137707061679,206372145492,264634431,275126027326,68965434320,137679537326,216467084,227804407,238092344,68948067192,225641189,137638053303,183043639,68907435375,208142407,204013954,204996734,206358708757,141952607,275038667450,132908481,150930106,73127232964,275013436233,137573368386,137569435741,68848123942,112264029,210577785053,274988729151,68809983218,112919249,137552724354,206258766440,412398649872,68823089210,101122331,93585731,206253981802] 57 [(66,116),(16,41),(11,46),(6,51),(21,36),(61,121)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good58 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+58)) :=
  ⟨unpack [] 58 [(3,55),(28,30),(78,105)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good59 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+59)) :=
  ⟨unpack [] 59 [(28,31),(3,56),(78,106)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good60 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+60)) :=
  ⟨unpack [2887188945,2876703244,2683057009,2199741795,2226609620,2316652784,2329824495,139839552336,2570979445,2335375424,2320958045,139500728692,139439050996,1742940894,1773342418,1731137459,1335313120,1654397393,1665270795,276403526813,1298871199,482432582741,70093440456,1177692320,138660485340,276138757033,1171066768,1148518995,138575347817,413374614900,138464267041,918165170,69429504165,953551229,207058174727,138147731306,690690014,69325691940,69443653281,275523767064,138022882771,614007018,530190434,412875491600,507580070,275264836938,481451839247,377820045,478677143,480053245,550156828731,206540115126,481442005122,69117610090,344657418,404357195,137778694715,412637923959,412659942761,322766620,277153719,69020942781,275515169,137722332006,68997611954,273220399,137696445940,68979328370,137700377590,137691530440,226428814,68899048081,275127533687,275117769664,137686679761,195561668,137678815771,141969785261,206767070,180225629,137623373086,137621079190,197263549,275072549064,343766729298,68867196180,168427820,206279608001,275012191362,135266793,141850248097,343721836739,115343795,117309670,412414115909,83493968,102564295,105185445,206262304982,137535946842,206249198082,210543837549] 60 [(80,105),(5,55),(70,115),(65,120),(20,40),(85,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good62 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+62)) :=
  ⟨unpack [140194165524,277148950080,139557824999,2377404569,71325593085,2651659727,2417830509,2488599661,139544839883,139326805976,2347898427,414669473477,551976244542,2087721329,70768991580,414269910560,139492918471,1857692977,74743677146,413401889420,70154128085,70036624605,1130702854,1146757944,138602284624,1028457786,932118911,481808883126,69539207022,207048474985,827264161,275614929453,69294103970,758120484,738788161,658379709,638389524,138017509858,206619876010,603326404,610010164,567085736,206647202522,536151854,69197761922,137958196616,465177894,450956504,344064067882,474546702,419957739,412287452,355601177,549974901397,278924504,137750120533,206464680977,69003640938,275157156033,250873486,137685436186,271843619,244516177,244187302,210693784138,137615641006,219743611,168626594,412525134302,199295999,275062916505,275063571633,190120302,137583527401,137602859641,141899792770,206284129867,155189536,102761984,137570419251,137566945733,68839932247,68824728465,120651827,101123036,274989515298,274992332896,113770764,274989187263,68824858772,137542566026,68813587063,137510913091,93258286,274948096978] 62 [(6,56),(81,106),(91,96),(21,41),(16,46),(11,51)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good63 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+63)) :=
  ⟨unpack [] 63 [(3,60),(28,35)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good64 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+64)) :=
  ⟨unpack [] 64 [(3,61),(28,36),(78,111)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good65 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+65)) :=
  ⟨unpack [414310823210,2503163434,2335316858,208292292222,276996687549,70590151420,1905077033,138896818877,70369347155,207672971572,138900346130,70074439405,138556682952,344896968410,1183196358,619628333107,862072358,482091405435,972555480,849941234,138200420080,770703630,138134885181,206733514513,138116597752,412939128071,594088105,480320079,69359436641,412787349620,582290339,596705805,508564130,138021898127,146595449019,567215604,138000598377,206694451766,69197894041,137977596205,530842005,344083662764,137918022652,137901311452,137886892152,443351849,351539249,69158175345,410583849,400426505,331877274,280759964,549946131446,332202559,309265658,412580317321,282067358,137680390280,137709224755,283709998991,261816605,343785147085,412570747310,250610744,412569501995,218826699,210684740909,68916742041,137669312521,212272458,68899375095,201131283,137632547976,68867852460,159188608,176881744,412474474970,275034538599,138937355,206298611932,137551021036,122487409,343708468064,137558229627,109708208,68829840175,274998165749,68836131165,68829577716,104465109,206270169438,343696343735,412394521430,81921119,103219630,97649174,206251819513,412395438199,70779805] 65 [(20,45),(70,120),(5,60),(0,65),(15,50),(10,55)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good67 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+67)) :=
  ⟨unpack [2881818491,277581478435,2864318872,2864121649,139704624736,71481891660,276983016808,140165122738,71421726720,208739960755,208622655030,482998569324,208014295112,139521429919,1498366494,139055475376,1452344894,1362369391,1077163819,276237977685,413505561707,138395005638,138665988863,1192957024,276016470783,924594016,1133845074,138528889306,275951130891,207303541349,138436288801,69853643420,1082851616,357509633067,69685871850,869733514,918685079,892144516,275666700613,722601222,471079016,543821616,422778972,413407266,206734557630,138000008644,69266769685,489294854,412820703332,206619872737,380637659,475529372,275218240098,275334430948,333779341,407177819,206596931630,550035523317,485654923389,373751841,69088182985,362938766,68993157683,69034115433,275171247018,68995448880,254804544,137665578781,275051448335,193201639,137643295213,412512878720,206325614182,73157052204,184221819,68882858602,206307590655,133235391,133562844,129171872,128647391,68848124027,124911997,119668972,110822072,137549447816,107545197,412415688707,109511064,206270234817,137536995961,91947716,412390654040] 67 [(71,121),(21,46),(91,101),(26,41),(1,66),(6,61)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good68 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+68)) :=
  ⟨unpack [] 68 [(3,65),(28,40),(78,115)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good69 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+69)) :=
  ⟨unpack [] 69 [(3,66),(28,41)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good70 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+70)) :=
  ⟨unpack [2478595190,277608412103,2829780648,2616203815,277316187209,689291598475,1717391840,208231017342,139280199712,1779639569,1585581844,138581586537,138821765806,1392967894,70069782584,413590558231,276155205209,1279262999,138702095601,69960666134,1201867323,138565523636,207299022572,956108334,138263336936,138230237445,776931844,138171253401,138135865546,206864253407,681838314,69352227255,586812898,503649640,69313889160,588121604,517410874,137996272945,137984542631,69271290226,535037984,457117634,458100090,206651851197,137914679296,449840198,286396315,375456773,368902639,137713552362,313524748,137716762495,137719710670,343882138045,412587786615,275138020767,68988108834,262734498,137671542445,228329248,137664399112,73251030336,343840522620,210683102444,137643361295,68933058810,68900357640,182846789,160171844,185140190,68910121235,137592243745,343773676219,68896358834,68890788420,125437698,167116909,150340044,275029295259,148767065,104793604,137567732737,137575269091,137571598476,137561833981,412428926981,68823024626,117309715,114950264,274990301334,102826498,96338565,68820730235,206250180948] 70 [(85,110),(10,60),(20,50),(95,100),(25,45),(75,120)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good72 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+72)) :=
  ⟨unpack [552394049205,277688946965,2651463621,208615910279,71123214980,688797860009,276783781083,1978076679,1641220724,1493435339,1337661649,1377110664,138701381986,1332416489,1318654169,1313542121,1144006864,207281793542,964769292,138590296346,74100449651,1108417271,962927024,482065448973,69431600895,791877479,761596169,138136458121,138198582289,275633602886,719324854,538121067,412893122187,69302291507,494212217,138023601739,564988169,275417336883,69286233182,206654410604,499781292,538118067,539427039,510396771,348404712022,479136074,275359335588,275356188828,137860877393,416548414,408027229,275243141265,137814016206,338888269,343880567774,137761130106,421170776854,274990819,285803567,137723445956,137713288514,273155246,281018464,267126042,235342092,274793024,68984439882,137682159496,269418924,73243232324,206421623417,210438124,137661842576,224330796,229769967,211551619,224854592,206503954,200933409,275066847340,180420671,169149342,152895996,275018219903,412418310987,128319621,126222542,137562030418,137541256196,137544532639,109838792,206259224772,100007954,99024942,68814242128] 72 [(11,61),(86,111),(1,71),(6,66),(21,51),(26,46)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good73 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+73)) :=
  ⟨unpack [474091016] 73 [(3,70),(28,45),(78,120)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good74 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+74)) :=
  ⟨unpack [0,68818961311] 74 [(28,46),(3,71),(78,121)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good75 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+75)) :=
  ⟨unpack [2821266788,2498252950,71398274260,2175821425,2387430888,2675446538,139676374022,2584025513,139398502947,2280596114,2303267700,208226761402,139529495710,2096437319,620222810828,1645229099,1602363599,143315575302,207784314996,138841762572,138663177822,1328420075,1342770944,1337919250,1331627179,1024340300,1303119713,69950903940,550944641938,1215630864,1018438879,482106149265,1050215249,207203664672,1041958189,275882576544,937168799,69483962940,138351149526,881723263,275725877713,69459646290,754585513,736889163,275586287107,412833553704,639569309,650053129,275504760948,206634488877,69295801415,69249994200,137891484906,69286035925,69265720736,532809800,541983575,137956362472,412830597254,137894104472,499713199,505282919,206636190133,69217551336,444599588,483001700,137917039597,550099813702,69047422560,137833480911,365365224,137724956560,371524379,365298539,348219310264,302384819,549854119037,206372408258,137720430961,282460244,206440235183,278135029,256181859,210710562317,251987514,68970742870,137700049010,258211929,137684058897,68967465270,238223450,230687614,223151175,233963700,228721250,481178158496,200213050,137627370572,275068224157,206324827677,191693299,68898390336,343757554793,177537213,275045351553,68870538336,138609875,137597812960,137562424760,142541549,137533654261,110101284,206269842058,137556918346,94045200,137517859810,206257389833,137533259866] 75 [(25,50),(0,75),(80,120),(35,40),(85,115),(10,65)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good77 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+77)) :=
  ⟨unpack [140144033856,2069066987,2458014462,2708146826,140117934311,2560037034,2386365626,276682199863,2037062649,139207982316,208133883352,139091852809,207714992695,276741163881,139173241156,70252761035,138521819198,138688800434,1072051574,276268647018,276016344656,1311119344,1187063376,138434983501,138761014573,276192430393,138461065309,1289487512,1002123012,69659142045,138268388391,138501034741,550705634039,344626496044,482042840076,904137074,69553624275,275679287233,774838554,680466749,792068354,138129577681,675416962,618858626,137931200284,138053879446,412936700017,584322137,137940505861,588382814,471077751,69283479805,69259561350,536939019,344132684081,455216487,358552549,412734852630,73385119976,137802748084,137828764573,275283116268,412706669392,335415876,137805038909,250546179,68967073875,137717351198,137705882698,250741459,240387001,68950033130,68929259095,186975939,210436462,68913005850,68921852762,161941174,177799584,206320501037,161939674,155844851,137582019421,120128774,137564521459,134087112,214860498087,137569436211,126222762,125239754,126877837,105907214,343711482544,123601204,114557654,137553510573,109969601,206263353867,206266957877,102629864,68791108530,91947226] 77 [(1,76),(26,51),(16,61),(91,111),(11,66),(31,46)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good78 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+78)) :=
  ⟨unpack [] 78 [(3,75),(28,50),(78,0)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good79 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+79)) :=
  ⟨unpack [] 79 [(28,51),(3,76),(78,1)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good80 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+80)) :=
  ⟨unpack [140224833291,483819591255,139967663481,345674821179,139370640161,1869088304,1618089335,1639645528,138921650425,138823017325,1207185104,551154614427,69875478464,482421705681,70082955210,1236998210,69913875246,207350140502,960112839,138537997282,207087674692,1107822509,207157858322,275903218323,275732759547,620634635,824707669,413104867119,275628953203,769395319,490346123522,206753829818,138035663671,582881278,622855328,553128219,137984479675,275490669383,572720429,137981594207,424678749,520358710,137959572086,482345859,420089459,206569605232,420676139,400426109,354880044,371524514,69036018721,328337435,265358753,345309839,206455964843,284100059,231607003,279773464,206419264907,253560278,262471685,245761335,481257521516,247988569,137682419732,68953768746,224723934,343819551190,137661120982,275087295423,206111260,343802511679,68926898355,199820128,206351696786,137609938050,275049284204,137577170366,137587000291,68841309755,412430894060,133300878,68842947064,124518839,206285242417,210573984298,90703144,137537258461,73128477092,68824007390,68819682014,68814504746,279276683509,96273028] 80 [(90,115),(15,65),(30,50),(25,55),(5,75),(0,80)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good82 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+82)) :=
  ⟨unpack [71562499710,71154352220,423559433572,2587106639,277207139713,139996565611,277362580925,2429823714,2513372882,139786006828,70731650142,139238135306,414089826575,2122918106,422785596914,276809327876,139402483181,1954679339,551542197794,276692142713,413887502660,1586365724,276181824376,1430522381,70144624265,138828187328,138445009579,1280315834,69983736918,276068113176,276041046300,1192170169,138619322656,905456082,482066634459,1047136159,1044186881,69515814375,793058882,920848132,138329786161,825169082,275688460575,790762332,138077668279,553980109,344106472719,206703234814,275445319038,535497604,69138650793,137969535154,481430329,206664434640,137848295654,69186619920,348370175383,137919071079,441125524,376705331,206518751689,275308022498,448987889,437650631,137835512954,380635044,398852434,286265139,275162204925,549919522887,206442924202,137668725679,275159777801,206420117072,279431284396,275127994251,268239981,137694086728,274006232,68988895995,275140117658,137701295003,249431482,266797207,218761379,223676331,68960388468,243663481,137678029396,68894001615,227475707,137644605926,68909269815,156697707,137590866861,137580708953,132251981,137556460436,111281206,412430434660,116720357,68843208717,274999214358,141841597174,68837310585,68832264668,206250705989,412414378272,68824400525,206241399802,84935604,68812931675,83755881,68798186350,279241884624,137524871704] 82 [(16,66),(91,116),(31,51),(86,121),(101,106),(21,61)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good83 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+83)) :=
  ⟨unpack [102039837] 83 [(3,80),(28,55),(78,5)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good84 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+84)) :=
  ⟨unpack [] 84 [(28,56),(3,81),(78,6)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good85 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+85)) :=
  ⟨unpack [2637447349,71235746406,2615808689,139670146666,139876905317,2234781545,277000627628,551727477408,349863349996,1950291493,1327054009,1576803599,1497109049,138839463191,1398148929,1407058995,138603802090,276114907473,69982361281,1133782304,1133779804,275925181833,275784543637,1172047154,69790996956,1113392118,1006966309,275942146137,913578709,275881198012,550685379331,672999343,138302392567,753340519,138182461266,718930219,138124724665,275520750887,69357142656,275487001068,206729842376,472848345,69320770990,592775120,69275225656,137900004992,476779670,137933689506,542968049,486214218,466225214,426970220,375525620,275301534408,430179114,382339679,275289408487,275240258362,395771993,69092705906,275171184164,142084147136,137723055617,206512914901,206506688747,137674492390,285082029,281149470,68932733654,137715778090,73256929286,269287618,137706995742,137657518242,213583993,249627368,275126616364,206389380326,275092211463,174590439,192350345,137622063390,237502634,343768369248,221118634,210043639,348092170560,178259245,137615180040,170656343,154337689,343744119373,148439595,210590630122,125436314,105513949,96339094,121897199,137555542516,117965045,73130115416,114360644,68829577656,111083870,99222014,101253494,84869869] 85 [(30,55),(5,80),(35,50),(20,65),(40,45),(15,70)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good87 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+87)) :=
  ⟨unpack [2525844302,2804813519,2706048149,346170852016,71174007315,2441750289,2297773689,139727025133,2055752561,277085368130,2071015994,70870435920,1531991027,70656135738,139217667846,139164910149,413504126318,207586656592,138782511916,958675136,344855746057,1124804261,1244927202,413500644165,1260782636,275955066408,69924554022,1129712249,1046025327,69795119935,138437268811,842212902,275920323696,275907872471,138444014524,138314062226,652289136,618916742063,722734886,206797275419,540414577,497489427,206717324687,503517411,490934802,503058144,206639010019,412842003065,453579359,137980675346,137897446774,275355076923,436011136,344021795324,343609061,420938144,137790098408,400818799,137716895796,137821749496,343964583091,239406511,326762577,68960193480,343871522866,296419436,68998202022,273482561,266470052,263323984,68981817540,194840936,224527644,68954292525,196151186,275103744878,211551636,68916479790,68935156888,220397999,137598601399,481204502876,200278277,137607578641,206323778669,174194839,137606791774,137607250058,132121802,219192492240,137543878099,140771594,137545188524,343713251891,117375552,343716528141,68835344695,274992660821,137522906326,114426009,110821552,206267744467,93455152,274980339855,94569084,75891714,88998614,68797006797,274948883380,68789797822] 87 [(6,81),(31,56),(41,46),(16,71),(91,121),(96,116)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good88 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+88)) :=
  ⟨unpack [] 88 [(3,85),(28,60),(78,10)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good89 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+89)) :=
  ⟨unpack [] 89 [(28,61),(3,86),(78,11)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good90 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+90)) :=
  ⟨unpack [2826182783,139964993530,2255055014,2691896969,139853646052,2635539030,208831976663,140027235405,70897585175,139366058377,139441356105,139683561577,414238064371,139614423931,2167931480,139152346405,1820931430,1636712594,1917256129,70362804405,414131487290,70248369915,1440481355,69835502869,349111331006,1089221030,138677526591,138695610216,1187453584,1122898308,980034254,69827035680,798239104,1026886559,138165101627,69469869780,344372285899,646848234,700256555,138115877230,73652766287,623839509,138051323556,138003156811,344204576135,589760644,137995947455,585893280,137999878855,69148350345,492769759,556009308,275442106952,503647555,494471655,137773519126,422641919,137852158252,137776073656,275249496478,69090672719,137694547541,317784158,304677944,210757419437,210752897288,275105319524,275142673868,217188908,272892024,236586739,258867805,223479839,412566487655,224462669,137668330952,229049405,206381908313,412507571330,73188050465,206337606797,137607710077,412460975760,174588774,180486354,146146480,137597222927,348010579405,152305908,141165433,149684514,275003671127,121504304,125173964,274977522774,121897114,110691074,119865558,117571983,119603219,104137408,113639433,274967298793,73109733761,274964415028] 90 [(95,120),(20,70),(10,80),(5,85),(15,75),(0,90)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good92 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+92)) :=
  ⟨unpack [483844954224,277509059360,415076648385,2655720889,139696552888,139543393744,2112762791,70978569450,2013667074,1789667041,143205412559,1306994404,1418072019,1412829041,1310925224,482411484236,1397751874,138752821011,69986489520,550671234404,207466922105,147309527268,138709566216,1230506174,138606024706,1169232797,69611499580,138586229794,69884248152,69692430433,799612197,69501847830,275551031883,697696847,211078681126,609683199,567447391163,138004074263,616432134,69320180040,596247039,138032775841,69218603758,275369824641,559547916,275407962588,412765851515,519569741,446041847,69179081302,376049594,137884665221,69048667902,384108797,372116116,398853644,137838593388,317066294,349700894,277612319,277414484,211749597,68947085625,238421894,255984759,262864994,210700862728,412538439525,252838791,237634072,229770084,230752597,209912991,68924670933,137598076896,137578940491,275060293760,177341097,180289749,177013149,157155389,138150916,137577299994,121439174,68830626933,137566158869,68846026820,137564193041,68819813520,68831281995,343703749471,412420473300,68837507110,115736672,113770672,88867409] 92 [(96,121),(21,71),(41,51),(26,66),(1,91),(16,76)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good93 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+93)) :=
  ⟨unpack [137634711673] 93 [(3,90),(28,65),(78,15)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good94 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+94)) :=
  ⟨unpack [] 94 [(28,66),(3,91),(78,16)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good95 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+95)) :=
  ⟨unpack [2867864315,209023664248,208216617302,212893585102,2580488259,2239384865,1916954259,139827353041,345616225699,1775379890,139132742021,276159739793,207295493367,1372263773,276221662242,482367050046,344765176999,138572406421,1104289709,74083345186,923676198,138608773756,138510404176,138500965287,1036127379,138406200370,69477074226,716574073,507911134,69352820820,674694615,138085728391,596709044,138075964637,69258449784,275496829513,206753499273,544215164,138034610656,562236098,578945948,344071214049,548538649,279601747463,412773585785,137957344962,137944171621,137943580956,137868480145,405934073,137895412162,69081894801,275261623009,397738394,295898939,367658315,365625589,137780986966,69044208805,261818024,275089197242,226035098,235209648,241434698,68958945659,205391699,211354740,275096142384,275087622678,211026224,188745140,348084372591,206353072632,150341469,68911431784,185729073,135661424,206334067148,68880630260,68853826920,152961698,137596502020,146080389,68865950101,343733698870,137563078870,68831150909,106169240,106103619,343700865569,90113009,100270769,206263287992,343692018078,137515238306] 95 [(35,60),(10,85),(0,95),(45,50),(20,75),(25,70)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good97 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+97)) :=
  ⟨unpack [2576108396,2750949129,2545305921,2475697142,139876964576,2330533849,414523989387,70647097275,70737724680,1846356696,70336658853,1694971046,1783964017,1577990696,1646332642,1032928249,276306463053,70132305490,1185294774,1370424792,1181165834,482213767069,138616055521,276163925578,138522668546,69932294250,276170998408,1288963146,344580305151,138443172006,993732939,1076173294,619317172991,1113327964,138325533193,1039270896,138439755464,988348442,206972261132,804852692,275663753986,344361271744,138158737893,529274267,641138771,640483334,275502532611,412897575640,137961672501,69228564657,69162898595,437982154,275405537748,137936767516,464194146,452723354,137844359971,137727185068,137807005781,137788655521,137720958441,69062754425,137766699964,73305819426,69042307103,137715581714,275138151936,278593679,68996759653,218630667,68976903580,199756509,68925131182,239076834,348141257560,247268209,210694112375,234487946,141935511110,215483421,137653650226,68902389528,137640019143,68887775157,275075891963,197984392,137625468964,151586171,137586148816,68880433403,137036609,137582870716,68859789720,137545843736,113443442,102761396,92931146,104268484,137543549464,274956747915,137524675601,68809458457,68820598785,89850444,274957271868] 97 [(11,86),(36,61),(21,76),(1,96),(101,121),(26,71)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good98 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+98)) :=
  ⟨unpack [102039617] 98 [(28,70),(3,95),(78,20)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good99 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+99)) :=
  ⟨unpack [] 99 [(28,71),(3,96),(78,21)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good100 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+100)) :=
  ⟨unpack [2796105329,2422231619,2569677750,414875655145,208430515396,277110984208,276964514607,2112883550,413948333220,139356474631,1876890463,349585807930,1568540163,207343660383,550888222426,1390021244,276168973568,69940093386,70001692815,138666775841,138383602491,902772100,69842703955,482058379816,138459683247,1092747863,899752713,413284768604,138481565806,138215564622,906363725,138269229410,633408050,138088744072,138044770660,69235250411,612042069,138056958031,585829213,412909240935,138032644981,568133429,525274404,481528123026,550191237826,137983885426,275408356273,137928444801,517734475,344091853355,137806549710,482935079,69104504386,69147034549,359795604,286982463,68927556435,206412383983,68955342675,265748609,137692906497,68954425036,275133825594,192940604,255590824,249037624,137669903660,201459589,237240389,68949181320,233308625,205129384,217580625,210669929528,412529853191,275089589219,211354350,195233149,206314407983,206700624,172360475,485451497511,343733044169,120194413,123798088,343717970434,274998821119,210547770533,121569350,68834754724,98894663,137523430491,100860463,97256038,100204624,95617384,137536209085,76022625,137521529516] 100 [(0,100),(25,75),(10,90),(15,85),(35,65),(40,60)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good102 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+102)) :=
  ⟨unpack [483456667146,212512760780,71066857287,345290072206,1613907959,139143293116,414051145842,139074803626,276021720720,138735985586,1410534226,344975474794,138813767986,74388276041,207437435897,1297155944,138697641391,276099369620,69952602150,1111230894,74096316683,138526589284,138503782973,275670967503,413058278650,69515609640,138161361473,69353408112,639697062,584453569,206672106242,595919294,69297570410,69201035415,137892660676,206507807002,137877586898,550058132064,275280364656,549948230050,549954127225,69062624523,275123408468,292686439,311690937,275143526845,254478724,137731310126,282002126,281674351,69002330448,217975234,137681307473,412527429842,68980047948,137696248059,247464862,137618065973,206335117895,230229151,68906322198,137654765023,215352654,275087491945,184551014,206351172420,137598731898,186974289,206324957670,137556133406,137574810473,145359151,123929539,275012649438,412407366935,131793437,68843864390,118358187,116719919,109642354,412418310167,73128870069,90178612,104727226,100664062,137548791931,137537782473,206258438670,137541255451,210544689580,90833312,94109812,93782094] 102 [(26,76),(1,101),(106,121),(11,91),(111,116),(16,86)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good103 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+103)) :=
  ⟨unpack [] 103 [(3,100),(28,75),(78,25)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good104 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+104)) :=
  ⟨unpack [] 104 [(3,101),(28,76),(78,26)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good105 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+105)) :=
  ⟨unpack [2255448260,2422220884,2391736435,2131178603,551792346352,482875285187,1774985219,70299487680,138829965407,276139747422,138594038282,70064216789,1070150909,138784672266,1333003469,138711275101,1249449794,1216026599,619494052128,1037706344,276054540922,138572992075,1124205903,275853418628,348934379290,849290828,138310853506,207196456386,275824576554,856820078,275723321433,275494281229,69522883230,138162803101,771294264,716898978,576723135,644878344,599593649,69385584664,627509389,642515028,138045426825,69243114921,625477353,275510592178,206767589693,275489294028,69313562605,600310284,137957019721,138002171400,275366416422,137955314200,409932999,485951494,400359769,342428135,340461854,368575203,137789244576,332858909,328664510,412646507290,301138310,275142280488,237832278,273613339,248645228,250021294,210678122588,137682748576,210701386223,275088279403,137677832676,224788485,137659810332,137659154856,343768696709,187433559,159843853,175309885,172622819,68850485135,137620750546,137564456782,206319256061,275040043347,137563801132,206317683007,137596240282,144507024,68825908635,139591874,68851794300,274971624743,115344110,206255097018,137560195236,115343860,68807296171,137545449907,274982437179,94306853,68817125546,137536208916,68811162060,206253457518] 105 [(40,65),(15,90),(0,105),(5,100),(25,80),(45,60)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good107 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+107)) :=
  ⟨unpack [2845311144,2745835799,71340472267,71444206500,414838101323,2154250932,2268408106,2238584031,2060203909,2224031409,1958424156,139325934253,486753970842,482383962783,276311704353,1356796334,70094619330,138635715929,138416502254,138702882554,138595736511,276024328725,1023088384,1043399754,138338637706,138342763754,915932732,138333063003,275735646200,69520856042,836765414,619015831598,460593859,138056501353,206770733372,138017505403,556794057,69221549943,137920841956,412672267115,69105684142,550081398419,206562198592,69093099318,69058497435,69054564742,137797305003,275228066350,281544932,69008557745,292357209,69011636280,288096682,274466054,69002002693,255985274,137690023496,68968056267,262210214,238290684,262012999,238421231,137649391679,217646054,68936467295,206357529589,208601281,348070675108,137565963728,147653531,343734550844,137565635278,120652619,68847796405,137558295254,68829971420,94569756,343719673962,114557624,105907044,117178731,96732039,412400812715,137530770179,137532736071,68810769000,137531097654,99024982,274975293651,81330932] 107 [(41,66),(16,91),(1,106),(36,71),(11,96),(6,101)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good108 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+108)) :=
  ⟨unpack [] 108 [(3,105),(28,80)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good109 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+109)) :=
  ⟨unpack [] 109 [(28,81),(3,106),(78,31)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good110 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+110)) :=
  ⟨unpack [2028369845,277519939533,2044684834,140037064590,2557875114,71218044465,71049557505,139770081166,693003556799,413992307150,1498171899,1911622418,1755064739,139007900206,551496717852,482434497681,138944316216,1413944970,1365447395,69999070881,1232738049,344522765224,482243777595,1236992720,69876455604,1196297119,138547828991,1071186169,413250690775,69492812631,138431169792,936841944,138216219667,275831392653,73795575975,207021871228,877855394,784073589,69319793931,558371894,491460493,138018227986,69176857729,443290939,146564974834,275360911289,412841149436,401085170,137920973311,137947185611,407638295,137853734166,137893774417,554359130423,137783611490,206588281562,137853403981,137844229115,378799364,137706999167,69067473110,69039292956,137724362811,412575008130,271909368,68989812840,275110496278,137692513546,206422868407,261095568,259850645,137689629617,250610493,275098108543,222167520,68932141280,211026169,481197556222,343797203248,192938918,183829539,173606243,206331773178,157287470,137601155867,137570288766,137590341667,124781669,68841374681,123863684,129106045,128712839,127139895,123142619,68823614500,343706174004,137556262917,68828856729,103546964,68819025979,68816077170] 110 [(5,105),(30,80),(0,110),(15,95),(50,60),(10,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good112 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+112)) :=
  ⟨unpack [625449767047,414950169970,277496925843,2573994877,689194805846,350283640812,2500722939,139764566436,1905544719,2170756644,70857790140,1828206802,1720845014,1440351379,70135910172,138767239656,1273430654,138609171001,986393044,138594746499,138471546449,1122828311,69656842365,284340326860,207008172632,275712707643,279984932842,275627709321,138082064821,138174466958,755171961,138061613441,137893649071,69258907213,550255920115,344094544344,561710927,536152877,138005709208,206698842610,501876314,481478577138,206622492312,422579294,69087002925,137767684349,137789113681,137741929216,351338814,69051810195,137715582731,69010195013,137695922124,68995580760,277741786,277086411,265290586,137671018546,68981490472,68986601605,68984439222,68980179297,416831440656,236979574,250216711,343842553904,227606711,412488303543,174522911,170262711,137594471083,68852580463,120455924,343719346707,68818175213,127336586,120652402,137563013531,124584252,274991481633,68823548922,116523536,137560064041,137555673574,107217739,137556656506,137556001161,99025864,91948104,97387439,137551085761,206266630560,107020561,68824530965,68805853722] 112 [(31,81),(6,106),(116,121),(36,76),(21,91),(41,71)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good113 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+113)) :=
  ⟨unpack [] 113 [(28,85),(3,110)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good114 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+114)) :=
  ⟨unpack [115213905] 114 [(3,111),(28,86),(78,36)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good115 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+115)) :=
  ⟨unpack [414817671124,140294685877,2757756530,277546796388,2488020674,2411730244,2192115344,2055154714,139457143727,74983810301,1713062274,139294942006,1804871455,138848249926,1540751989,1491206258,1412238983,1420494494,138594365052,70100321616,1307708304,69849917544,1210392183,69991140194,138724769981,1256325330,1207175455,138620178155,138567419605,1060701230,776612594,275806818252,344528980654,832968230,846336733,776931654,720900980,69269987255,618334605,563286330,486938530,487593830,138036315121,566233955,69310546095,452466079,137949481096,511771989,69142450590,459017633,137875426877,69173316555,69115580770,432144959,137833745030,69129078705,404947633,69081891940,137695857706,137758769677,137743041921,481286686907,206399933238,283051558,69009080395,278135933,137668921536,68947806375,242811854,216204233,68931092640,68921983616,170001209,166068883,155320455,412447604925,73117271490,137573958127,130089314,137559868102,121831964,137563734055,68835475920,137554886980,412407234874,98239194,68810179425,206261321838,98566529,68800348944,94699705,89391599] 115 [(5,110),(55,60),(35,80),(10,105),(30,85),(15,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good117 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+117)) :=
  ⟨unpack [2619556589,2729320314,2571054947,625206111736,1910593016,277093102843,276892691148,688621692176,276473926110,1987117947,692745933310,345376566769,1789661609,70300275775,276278481233,482392807593,138787231288,142908533234,138797253721,1350435809,276224213748,207504278177,1185096784,1299319424,138656158913,1200034147,69800238108,138285887038,1122373149,413383985632,869204619,138237579094,629541947,598871816,138077472138,550231151304,608570069,561713039,619053197,275478087410,553651416,492901064,69264148755,495324066,481439125699,448990724,497157544,437325539,484836791,480903269,440928391,367857816,343924478677,137834532191,69067870483,412737996813,344787394,69092901427,318048516,412555152210,137669183941,238749904,275120839,283732476905,258933922,238749529,190122824,68981489927,137681634296,137683927313,68922836985,275107348591,137649718594,275048171760,223347309,137664594013,210895679,204014069,203882522,68905009158,179307022,68885807452,164889004,343716202021,152567849,137572713551,148177394,120127909,343716200646,68838293930,114753899,343709974721,101974834,68826693858,137534702291,102957322,68821254277,68818633077,68816994655] 117 [(36,81),(6,111),(56,61),(11,106),(16,101),(41,76)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good118 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+118)) :=
  ⟨unpack [209322516] 118 [(3,115),(28,90),(78,40)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good119 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+119)) :=
  ⟨unpack [95748158] 119 [(3,116),(28,91),(78,41)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good120 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+120)) :=
  ⟨unpack [208158946042,277581274603,2733181069,2238995723,277491756417,2432976923,71263857609,139455124270,2117091464,70769131201,350013365224,483079753746,414251814131,70602267234,1670132273,624068214589,1586632879,1130446798,1258236029,138627459901,1153051994,275974008928,138775825951,1266161999,276205600917,1241519773,1108879199,138702097701,413235031595,69665761909,69772976076,69887591190,1153698314,69829266260,933896084,1026296154,807085614,413281228031,1023345065,69592356605,138296759145,138280046921,756553898,138195570496,644487399,138139798570,138126691945,701827149,628100024,138019212961,138061152816,619316165,614990624,610402348,137998634337,436801814,507904165,435490415,487523848,412778890175,412730985035,351932349,137818409337,69054631159,137825616562,373228999,68999644201,277152923,137693497195,267322639,273875714,206421493042,253887048,254607615,253952084,137660729146,68954096005,192022565,233898398,275107610809,195626615,68941971585,68931093234,137640411345,137625076087,137594209691,164103114,134677065,73111110841,122552665,137562816712,123469898,206279606462,117965184,206278361102,348008939615,137557508320,137541452645,343704207924,110362648,109117689] 120 [(10,110),(35,85),(45,75),(25,95),(0,120),(20,100)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good122 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+122)) :=
  ⟨unpack [551770814230,2043506239,2523021471,2379172719,2675378659,71372443850,414786991525,2501912742,2319205071,1989103779,139519795701,2143553296,138912744386,139014319068,413577323487,1252138417,988165519,550930749082,1208682099,818948344,1039599064,69524661978,207129744050,967709292,762585024,853805846,612639209,823198892,275664078161,275588382728,69316711400,560206359,344209687126,561712742,73618097381,206738294829,275422906678,541067514,548275667,69197107375,275423036643,69258249180,137962129043,137935585841,378016499,275283447758,422579471,69144546360,69141923453,402261446,344788142,331353542,359007944,69090149075,371982492,137803202826,343947412089,137772401086,290719517,285474917,137675409793,248907846,268567709,254674642,265159819,267584171,252052242,249889446,237634704,137674097068,343829447239,206377518404,275107349286,68891576703,68942693075,283686601625,177145221,159778321,176161571,169607764,155517971,164692321,123602267,137574810106,137569108346,120783546,68844061140,68845502570,206283800722,115540696,275001311390,119144474,68827677390,115212404,137542566536,146119197633,77857839,210553864600,99484046,137536667681,68812931190] 122 [(36,86),(11,111),(26,96),(46,76),(21,101),(31,91)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good123 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+123)) :=
  ⟨unpack [] 123 [(3,120),(28,95),(78,45)] (by decide +kernel)⟩

set_option maxRecDepth 16000 in
private def good124 : PLift (∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+124)) :=
  ⟨unpack [] 124 [(3,121),(28,96),(78,46)] (by decide +kernel)⟩

private theorem block0 (m : ℕ) (hm : m < 25) :
    ∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+(5*m+0)) := by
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
  · exact good100.down
  · exact good105.down
  · exact good110.down
  · exact good115.down
  · exact good120.down

private theorem block2 (m : ℕ) (hm : m < 25) :
    ∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+(5*m+2)) := by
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
  · exact good102.down
  · exact good107.down
  · exact good112.down
  · exact good117.down
  · exact good122.down

private theorem block3 (m : ℕ) (hm : m < 25) :
    ∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+(5*m+3)) := by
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
  · exact good103.down
  · exact good108.down
  · exact good113.down
  · exact good118.down
  · exact good123.down

private theorem block4 (m : ℕ) (hm : m < 25) :
    ∀ q, 8000 ≤ q → q < 8000000 → Good (125*q+(5*m+4)) := by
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
  · exact good104.down
  · exact good109.down
  · exact good114.down
  · exact good119.down
  · exact good124.down

theorem covers0 : Covered 0 2 := by
  intro n h₁ h₂ h₃
  rcases h₃ with h | h
  · have g := block0 (n%125/5) (by omega) (n/125) (by omega) (by omega)
    rwa [show 125*(n/125)+(5*(n%125/5)+0)=n by omega] at g
  · have g := block2 (n%125/5) (by omega) (n/125) (by omega) (by omega)
    rwa [show 125*(n/125)+(5*(n%125/5)+2)=n by omega] at g

theorem covers3 : Covered 3 4 := by
  intro n h₁ h₂ h₃
  rcases h₃ with h | h
  · have g := block3 (n%125/5) (by omega) (n/125) (by omega) (by omega)
    rwa [show 125*(n/125)+(5*(n%125/5)+3)=n by omega] at g
  · have g := block4 (n%125/5) (by omega) (n/125) (by omega) (by omega)
    rwa [show 125*(n/125)+(5*(n%125/5)+4)=n by omega] at g

end Cert125

theorem OMA.solution : OMA.R_oeis_a303389_R1_H2_R1.H1 := 
  OMA.R_oeis_a303389_R1_H2_R1_H1_R1.main (Cert125.first Cert125.covers0) (Cert125.second Cert125.covers3)
