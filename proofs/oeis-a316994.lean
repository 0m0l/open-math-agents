/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 9f5f2750fbcec671ca732417831a7f11aaff8e6d).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a316994.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a316994

open OMA.S_oeis_a316994 Finset Filter
open scoped Topology
namespace Trial

theorem dropbin (x j : ℕ) : Nat.digits 2 (x/2^j) = (Nat.digits 2 x).drop j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rcases x with _|x
    · simp
    rw [pow_succ',← Nat.div_div_eq_div_mul,ih,Nat.digits_of_two_le_of_pos (by decide) (Nat.succ_pos x)]
    rfl

theorem infDiv (x j : ℕ) : Nat.digits 2 (x/2^j) <:+: Nat.digits 2 x := by
  rw [dropbin]; exact (List.drop_suffix _ _).isInfix

theorem lowbits (x h L : ℕ) (hm : x % 2^L = h) : Nat.digits 2 h <:+: Nat.digits 2 x := by
  have hlt : h < 2^L := hm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have len := (Nat.digits_length_le_iff (by decide : 1<2) h).mpr hlt
  let q := x/2^L
  have eqx : h+2^L*q=x := by rw [← hm]; exact Nat.mod_add_div _ _
  by_cases hq : q=0
  · simp [hq] at eqx; rw [eqx]
  · have he := Nat.digits_append_zeroes_append_digits (b:=2) (n:=h) (m:=q) (k:=L-(Nat.digits 2 h).length) (by decide) (Nat.pos_of_ne_zero hq)
    rw [Nat.add_sub_of_le len,eqx] at he
    exact ⟨[],_,by simpa [List.append_assoc] using he⟩

theorem floorFits (s k : ℕ) (hk : 0<k) : let v := s/(2^k-1); Nat.digits 2 v <:+: Nat.digits 2 (s+v) := by
  let d := 2^k-1
  have hk' : 1 < 2^k := one_lt_pow₀ (by decide) (by omega)
  have hd : d+1=2^k := by dsimp [d]; omega
  let v := s/d
  have e := Nat.mod_add_div s d
  have r := Nat.mod_lt s (show 0<d by omega)
  have es : s+v = s%d+2^k*v := by rw [←hd,add_mul,one_mul]; change _=s%d+(d*(s/d)+v); omega
  have ed : (s+v)/2^k = v := by rw [es,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  simpa only [ed] using infDiv (s+v) k

def F (S : ℕ → ℕ) (k n : ℕ) := S n / (2^k-1)
def P (S a : ℕ → ℕ) (k : ℕ) (x : ℝ) := ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ n ≥ N, ∃ p ≥ N, F S k n < a n ∧ |(S n:ℝ)/2^p-x| < e

def stock (a f : ℕ → ℕ) (n : ℕ) := ((range n).filter fun i => f n ≤ a i).card

theorem conserve {a f : ℕ → ℕ} {n : ℕ} (hf : f n < f (n+1))
    (hp : f n < a n → ∃ i < n, a i = f n) :
    stock a f (n+1) ≤ stock a f n ∧ (stock a f (n+1) = stock a f n →
      ∀ i < n, f n ≤ a i → a i < f (n+1) → a i = f n ∧ f n < a n) := by
  let old := (range n).filter fun i => f n ≤ a i
  let keep := (range n).filter fun i => f (n+1) ≤ a i
  let gone := old \ keep
  have sub : keep ⊆ old := by intro i h; obtain ⟨hr,hl⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hr, by omega⟩
  have part : gone.card + keep.card = old.card := card_sdiff_add_card_eq_card sub
  have cnt : stock a f (n+1) = keep.card + (if f (n+1) ≤ a n then 1 else 0) := by
    by_cases h : f (n+1) ≤ a n <;> simp [stock,keep,range_add_one,filter_insert,h]
  change stock a f (n+1) ≤ old.card ∧ _
  have memgone {i} (hi : i < n) (hl : f n ≤ a i) (hu : a i < f (n+1)) : i ∈ gone := by simp [gone,old,keep,hi,hl, Nat.not_le_of_lt hu]
  by_cases H : f (n+1) ≤ a n
  · rw [if_pos H] at cnt
    obtain ⟨j,hj,ej⟩ := hp (by omega)
    have hjg := memgone hj ej.ge (by omega)
    have pos := card_pos.mpr ⟨j,hjg⟩
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have one : gone.card = 1 := by omega
    obtain ⟨t,ht⟩ := card_eq_one.mp one
    have hig := memgone hi hl hu
    rw [ht,mem_singleton] at hjg hig
    exact ⟨by simpa [hig,hjg] using ej, by omega⟩
  · rw [if_neg H] at cnt
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have pos := card_pos.mpr ⟨i,memgone hi hl hu⟩
    omega

theorem transport {a f g : ℕ → ℕ}
    (hg : Monotone g) (hgt : Tendsto g atTop atTop)
    (hstep : ∀ᶠ n in atTop, g n < g (n+1) ∧ (g n < a n → ∃ i < n, a i = g n))
    (hbad : ∀ᶠ n in atTop, f n < a n → ∃ i < n, a i = f n)
    (hlt : ∀ᶠ n in atTop, g n < f n) :
    ∀ᶠ n in atTop, f n < a n → ∃ m ≥ n, g m = f n ∧ g m < a m := by
  classical
  have hc := @conserve a g
  obtain ⟨N,hN⟩ := eventually_atTop.mp hstep
  have he : ∃ n, ∃ j ≥ N, stock a g j = n := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨J,hJ,ej⟩ := Nat.find_spec he
  have anti : Antitone (fun i => stock a g (N+i)) := antitone_nat_of_succ_le (fun i => (@hc (N+i) (hN (N+i) (by omega)).1 (hN _ (by omega)).2).1)
  have eqj {m : ℕ} (hm : J ≤ m) : stock a g m = Nat.find he := by
    apply le_antisymm
    · rw [← ej]; simpa [Nat.add_sub_of_le (show N ≤ m by omega), Nat.add_sub_of_le hJ] using anti (show J-N ≤ m-N by omega)
    · exact Nat.find_min' he ⟨m,by omega,rfl⟩
  filter_upwards [eventually_ge_atTop J, hbad, hlt] with n hn hfn hl hb
  obtain ⟨i,hi,ei⟩ := hfn hb
  obtain ⟨K,hK⟩ := tendsto_atTop_atTop.mp hgt (f n+1)
  have ex : ∃ l, f n < g l := ⟨K,hK K le_rfl⟩
  let l := Nat.find ex
  have lt : f n < g l := Nat.find_spec ex
  have nl : n < l := by by_contra! hz; have := hg hz; omega
  let m := l-1
  have mn : n ≤ m := by dsimp [m]; omega
  have ml : m+1=l := by dsimp [m]; omega
  have low : g m ≤ f n := Nat.le_of_not_gt (Nat.find_min ex (show m < l by omega))
  have cc := (@hc m (hN m (by omega)).1 (hN m (by omega)).2).2
    ((eqj (m := m+1) (by omega)).trans (eqj (m := m) (by omega)).symm) i (by omega) (by omega) (by rwa [ml,ei])
  exact ⟨m,mn,cc.1.symm.trans ei,cc.2⟩

theorem future {a S : ℕ → ℕ} {k : ℕ} (hk : 0<k) (inc : ∀ n, S (n+1)=S n+a n) (ha : Tendsto a atTop atTop) (hs : Tendsto S atTop atTop) (block : ∀ n>0, 0<F S k n → F S k n < a n → ∃ i<n, a i=F S k n) :
    ∀ᶠ n in atTop, (F S k n < F S k (n+1) ∧ (F S k n < a n → ∃ i<n, a i=F S k n)) ∧ F S (k+1) n < F S k n := by
  let d := 2^k-1
  have hh : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have hd : d+1=2^k := by dsimp [d]; omega
  have dp : 0<d := by omega
  have he : 2^(k+1)-1=2*d+1 := by rw [pow_succ]; omega
  filter_upwards [(tendsto_atTop.1 ha d),(tendsto_atTop.1 hs (2*d+1)),eventually_ge_atTop 1] with n hA hS hn
  have dl : d ≤ S n := by omega
  have h1 : 0 < S n/d := Nat.div_pos dl dp
  refine ⟨⟨?_,block n hn h1⟩,?_⟩
  · change S n/d < S (n+1)/d
    rw [inc]; have := Nat.div_le_div_right (c:=d) (Nat.add_le_add_left hA (S n)); rwa [Nat.add_div_right _ dp] at this
  · unfold F; rw [he]; change S n/(2*d+1)<S n/d
    have le : S n/(2*d+1) ≤ S n/(d*2) := Nat.div_le_div_left (by omega) (by omega)
    rw [← Nat.div_div_eq_div_mul] at le
    omega

theorem errorMove {A B d b v r s w x e : ℝ} (ac : r + d*v = A) (bc : s + b*v = B) (ar : r < d) (br : s < b) (rn : 0 ≤ r) (sn : 0 ≤ s) (d1 : 1 ≤ d) (be : b = 2*d+1) (wp : 0 < w) (pp : b*8 < e*w) (ha : |A/w-x| < e/4) : |B/(w*2)-(x+x/(2*d))| < e := by
  have dp : 0<d := by linarith
  have bp : 0<b := by linarith
  have hl := (lt_div_iff₀ wp).mp (show x-e/4 < A/w from by have := (abs_lt.mp ha).1; linarith)
  have hu := (div_lt_iff₀ wp).mp (show A/w < x+e/4 from by have := (abs_lt.mp ha).2; linarith)
  have eqr : d*B=b*A+d*s-b*r := by rw [←bc,←ac]; ring
  have g1 : -b*d < d*B-b*A := by nlinarith [mul_lt_mul_of_pos_left ar bp,mul_nonneg dp.le sn]
  have g2 : d*B-b*A < b*d := by nlinarith [mul_lt_mul_of_pos_left br dp,mul_nonneg bp.le rn]
  have ep : 0 < e*w := by linarith
  have e1 := mul_lt_mul_of_pos_left hl bp
  have e2 := mul_lt_mul_of_pos_left hu bp
  have g3 := mul_lt_mul_of_pos_right pp dp
  have g4 := mul_nonneg (show 0 ≤ 3*d-b from by linarith) ep.le
  rw [abs_lt]; constructor <;> (field_simp; nlinarith only [g1,g2,e1,e2,g3,g4,show b*x*w=(2*d+1)*x*w from by rw [be]])

theorem grow {S a : ℕ → ℕ} {k : ℕ} {x : ℝ} (hk : 0<k) (hx : P S a k x)
  (tr : ∀ᶠ n in atTop, F S k n < a n → ∃ m ≥ n, F S (k+1) m = F S k n ∧ F S (k+1) m < a m) :
  P S a (k+1) x ∧ P S a (k+1) (x+x/(2*((2:ℝ)^k-1))) := by
  let d := 2^k-1
  let b := 2^(k+1)-1
  have hh : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have hd : d+1=2^k := by dsimp [d]; omega
  have hb : b=2*d+1 := by dsimp [b]; rw [pow_succ]; omega
  have hdp : 0<d := by omega
  constructor
  · intro e he N
    obtain ⟨n,hn,p,hp,ht,ha⟩ := hx e he N
    exact ⟨n,hn,p,hp,lt_of_le_of_lt (Nat.div_le_div_left (by change d ≤ b; omega) hdp) ht,ha⟩
  · intro e he N
    obtain ⟨J,hJ⟩ := eventually_atTop.mp tr
    obtain ⟨Q,hQ⟩ := pow_unbounded_of_one_lt ((b:ℝ)*8/e) (by norm_num : (1:ℝ)<2)
    obtain ⟨n,hn,p,hp,ht,ha⟩ := hx (e/4) (by positivity) (max N (max J Q))
    obtain ⟨m,hm,ef,hm'⟩ := hJ n (by omega) ht
    refine ⟨m,by omega,p+1,by omega,hm',?_⟩
    let v := F S k n
    have A : S n % d+d*v=S n := Nat.mod_add_div _ _
    have B : S m % b+b*v=S m := by dsimp only [v]; rw [← ef]; exact Nat.mod_add_div _ _
    have Ar := Nat.mod_lt (S n) hdp
    have Br := Nat.mod_lt (S m) (by omega : 0<b)
    have D : (d:ℝ)+1=2^k := by exact_mod_cast hd
    have E : (b:ℝ)=2*d+1 := by exact_mod_cast hb
    have dpos : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have ppos : (0:ℝ)<2^p := by positivity
    have pp : (b:ℝ)*8 < e*2^p := by
      have hle : (2:ℝ)^Q ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [(div_lt_iff₀ he).mp (lt_of_lt_of_le hQ hle)]
    have ac : ((S n % d : ℕ):ℝ)+(d:ℝ)*v=S n := by exact_mod_cast A
    have bc : ((S m % b : ℕ):ℝ)+(b:ℝ)*v=S m := by exact_mod_cast B
    rw [pow_succ,←D,add_sub_cancel_right]
    exact errorMove ac bc (by exact_mod_cast Ar) (by exact_mod_cast Br) (by positivity) (by positivity) dpos E ppos pp ha

theorem geometry (P : ℕ → ℝ → Prop) (grow : ∀ k>0, ∀ x, P k x → P (k+1) x ∧ P (k+1) (x+x/(2*((2:ℝ)^k-1))))
    {k : ℕ} (hk : 0<k) {x t : ℝ} (hx : P k x) (hpos : 0 < x) (hlo : x ≤ t)
    (hhi : t ≤ x+x/((2:ℝ)^k-1)) (ht : 8*t < ((2:ℝ)^k-1)^2) :
    ∃ j y, P j y ∧ |y-t| < 1/4 := by
  by_contra! H
  have ind (i : ℕ) : ∃ y, P (k+i) y ∧ 0<y ∧ y ≤ t ∧ t ≤ y+y/((2:ℝ)^(k+i)-1) := by
    induction i with
    | zero => simpa using ⟨x,hx,hpos,hlo,hhi⟩
    | succ i ih =>
      obtain ⟨y,hy,yp,yl,yu⟩ := ih
      let d : ℝ := 2^(k+i)-1
      have d0 : 0<d := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
      have dle : (2:ℝ)^k-1 ≤ d := sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (show k ≤ k+i by omega)) _
      have dsmall : 8*t < d^2 := ht.trans_le (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) dle _)
      have he : (2:ℝ)^(k+i+1)-1=2*d+1 := by dsimp [d]; rw [pow_succ]; ring
      let z := y+y/(2*d)
      obtain ⟨pl,pr⟩ := grow _ (by omega) y hy
      change P (k+i+1) z at pr
      change t ≤ y+y/d at yu
      change ∃ u, P (k+i+1) u ∧ 0<u ∧ u ≤ t ∧ t ≤ u+u/((2:ℝ)^(k+i+1)-1)
      rw [he]
      by_cases h : t ≤ y+y/(2*d+1)
      · exact ⟨y,pl,yp,yl,h⟩
      · have hzg : z < t+1/4 := by
          dsimp [z]; push Not at h
          have gap : y/(2*d) - y/(2*d+1) < 1/4 := by
            field_simp [ne_of_gt d0,show 2*d+1 ≠ 0 by positivity]
            nlinarith
          linarith
        have zle : z ≤ t := by
          by_contra! hz
          have hh := H _ _ pr
          rw [abs_of_pos (sub_pos.mpr hz)] at hh
          linarith
        have eqn : z + z/(2*d+1)=y+y/d := by dsimp [z]; field_simp; ring
        exact ⟨z,pr,by dsimp [z]; positivity,zle,eqn ▸ yu⟩
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (4*t+2) (by norm_num : (1:ℝ)<2)
  obtain ⟨y,hy,yp,yl,yu⟩ := ind i
  have hh := H _ _ hy
  rw [abs_of_nonpos (by linarith : y-t ≤ 0)] at hh
  have big : 4*t+2 < (2:ℝ)^(k+i) := hi.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have : y/((2:ℝ)^(k+i)-1)<1/4 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem seed {S a : ℕ → ℕ} {k C : ℕ} (hC : C>0) (hs : Tendsto S atTop atTop) (freq : ∀ N, ∃ n ≥ N, F S k n < a n) : ∃ x : ℝ, (C:ℝ) ≤ x ∧ x ≤ 2*C ∧ P S a k x := by
  have aux (i : ℕ) : ∃ n ≥ i, ∃ p ≥ i, F S k n < a n ∧ C*2^p ≤ S n ∧ S n < 2*C*2^p := by
    obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp hs (C*2^i)
    obtain ⟨n,hn,h⟩ := freq (max N i)
    have hle := hN n (by omega)
    let q := S n / C
    have qi : 2^i ≤ q := (Nat.le_div_iff_mul_le hC).mpr (by rwa [mul_comm])
    let p := Nat.log 2 q
    have hp : i ≤ p := Nat.le_log_of_pow_le (by decide) qi
    have lb := Nat.pow_log_le_self 2 (show q ≠ 0 from by have := Nat.two_pow_pos i; omega)
    have ub := Nat.lt_pow_succ_log_self (by decide : 1<2) q
    change q < 2^(p+1) at ub
    have ub' := (Nat.div_lt_iff_lt_mul hC).mp ub
    rw [pow_succ] at ub'
    refine ⟨n,by omega,p,hp,h,?_,by nlinarith only [ub']⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hC).mp lb
  choose n hn p hp hbad hlo hhi using aux
  let z (i : ℕ) : ℝ := S (n i)/ (2:ℝ)^(p i)
  have zmem i : z i ∈ Set.Icc (C:ℝ) (2*C) := by
    have pos : 0 < (2:ℝ)^(p i) := by positivity
    exact ⟨(le_div_iff₀ pos).mpr (by exact_mod_cast hlo i),(div_le_iff₀ pos).mpr (by exact_mod_cast (hhi i).le)⟩
  obtain ⟨x,hx,φ,hφ,hlim⟩ := isCompact_Icc.isSeqCompact zmem
  refine ⟨x,hx.1,hx.2,?_⟩
  intro e he N
  obtain ⟨I,hI⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) e he)
  let i := φ (max N I)
  have big : max N I ≤ i := hφ.id_le _
  exact ⟨n i,(by grind),p i,(by grind),hbad i, by simpa [i,z,Real.dist_eq] using hI (max N I) (le_max_right ..)⟩

theorem badfreq {S a : ℕ → ℕ} (inc : ∀ n, S (n+1)=S n+a n) (hs : Tendsto S atTop atTop) {N h B k : ℕ} (hh : 0<h) (hb : h<B) (hd : h ≤ 2^k-1) (avoid : ∀ n ≥ N, ∀ p : ℕ, (S n+h)/2^p % B ≠ h) : ∀ J, ∃ n ≥ J, F S k n < a n := by
  intro J
  by_contra! H
  let I := max J N
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (S I+h) (by decide : 1<(2:ℕ))
  have sm : S I+h < h*2^p := by have := Nat.mul_le_mul_right (2^p) hh; omega
  obtain ⟨T,hT⟩ := tendsto_atTop_atTop.mp hs (h*2^p)
  have ex : ∃ l, h*2^p ≤ S (I+l)+h := ⟨T,by have := hT (I+T) (by omega); omega⟩
  have e := Nat.find_spec ex
  obtain ⟨u,hu⟩ : ∃ u, Nat.find ex = u+1 := Nat.exists_eq_succ_of_ne_zero (by intro z; simp [z] at e; omega)
  have lt : S (I+u)+h < h*2^p := Nat.lt_of_not_ge (Nat.find_min ex (show u<Nat.find ex by omega))
  rw [hu,← add_assoc,inc] at e
  have hd' : 0<2^k-1 := by omega
  have amax := H (I+u) (by dsimp [I]; omega)
  have div : F S k (I+u) ≤ 2^p := by
    unfold F
    apply Nat.le_of_lt; apply (Nat.div_lt_iff_lt_mul hd').mpr
    have h1 := Nat.mul_le_mul_right (2^p) hd
    rw [mul_comm]; omega
  have he : (S (I+u+1)+h)/2^p = h := by
    rw [inc]; apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.add_mul]; omega
  exact avoid (I+u+1) (by dsimp [I]; omega) p (by rw [he,Nat.mod_eq_of_lt hb])

theorem location {B D h : ℕ} {x : ℝ} (hh : h<B) (dlarge : 1024*(B+1)<D) (xl : ((4*D*B:ℕ):ℝ) ≤ x) (xu : x ≤ 2*((4*D*B:ℕ):ℝ)) : ∃ z : ℕ, z%B=h ∧ x ≤ z+1/2 ∧ (z:ℝ)+1/2 ≤ x+x/((D:ℝ)-1) ∧ 8*((z:ℝ)+1/2) < ((D:ℝ)-1)^2 := by
  let q := ⌊x / B⌋₊
  have bp : (0:ℝ)<B := by exact_mod_cast (Nat.zero_lt_of_lt hh)
  have dp : (1024:ℝ)*(B+1)<D := by exact_mod_cast dlarge
  have hd : 0<(D:ℝ)-1 := by linarith
  have he : (h:ℝ)+1 ≤ B := by exact_mod_cast hh
  push_cast at xl xu
  have xp : 0 ≤ x := le_trans (by positivity) xl
  have lo := (le_div_iff₀ bp).mp (Nat.floor_le (a:=x/(B:ℝ)) (by positivity))
  have hi := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one (x/(B:ℝ)))
  let z := (q+1)*B+h
  refine ⟨z,by dsimp [z]; simp [Nat.add_mod,Nat.mod_eq_of_lt hh],?_,?_,?_⟩
  all_goals change (q:ℝ)*B ≤ x at lo
  all_goals change x < ((q:ℝ)+1)*B at hi
  all_goals dsimp [z]; push_cast
  · linarith [Nat.cast_nonneg (α:=ℝ) h]
  · have hl : 2*(B:ℝ) ≤ x/((D:ℝ)-1) := (le_div_iff₀ hd).mpr (by nlinarith only [xl,mul_nonneg bp.le hd.le,bp])
    linarith
  · have eg := mul_pos (show (0:ℝ)<D from by linarith) (show (0:ℝ)<D-100*B-2 from by linarith)
    nlinarith only [eg,xu,lo,he,dp,bp]

theorem nohit {S a : ℕ → ℕ} {N h B j z : ℕ} {y : ℝ} (avoid : ∀ n ≥ N, ∀ p : ℕ, (S n+h)/2^p % B ≠ h) (hy : P S a j y) (ey : |y-((z:ℝ)+1/2)| < 1/4) (ez : z%B=h) : False := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (8*(h:ℝ)) (by norm_num : (1:ℝ)<2)
  obtain ⟨n,hn,p,hp,hb,ht⟩ := hy (1/8) (by norm_num) (max J N)
  have hj := hJ.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show J≤p by omega))
  have pp : (0:ℝ)<2^p := by positivity
  rw [abs_lt] at ey ht
  have lo := (lt_div_iff₀ pp).mp (show (z:ℝ)<S n/(2:ℝ)^p from by linarith)
  have hi := (div_lt_iff₀ pp).mp (show (S n:ℝ)/2^p<z+7/8 from by linarith)
  apply avoid n (by omega) p
  suffices he : (S n+h)/2^p=z by rwa [he]
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast (show (z:ℝ)*2^p ≤ (S n:ℝ)+h from by linarith [Nat.cast_nonneg h (α:=ℝ)])
  · exact_mod_cast (show (S n:ℝ)+h < (z+1)*2^p from by linarith)

theorem contr (S a : ℕ → ℕ) (h B N : ℕ) (hh : 0<h) (hb : h<B) (inc : ∀ n, S (n+1)=S n+a n) (hs : Tendsto S atTop atTop) (ha : Tendsto a atTop atTop) (block : ∀ k>0, ∀ n>0, 0<F S k n → F S k n < a n → ∃ i<n, a i=F S k n) (avoid : ∀ n ≥ N, ∀ p : ℕ, (S n+h)/2^p % B ≠ h) : False := by
  have mon : Monotone S := monotone_nat_of_le_succ (fun n => by rw [inc]; omega)
  have gr (k : ℕ) (hk : 0<k) (x : ℝ) (hx : P S a k x) : P S a (k+1) x ∧ P S a (k+1) (x+x/(2*((2:ℝ)^k-1))) := by
    apply grow hk hx
    have fut {j : ℕ} (hj : 0<j) := future hj inc ha hs (block j hj)
    apply transport (fun i j h => Nat.div_le_div_right (mon h)) _ ((fut (j:=k+1) (by omega)).mono fun _ η => η.1) ((fut hk).mono fun _ η => η.1.2) ((fut hk).mono fun _ η => η.2)
    apply tendsto_atTop_atTop.mpr
    intro z
    obtain ⟨J,hJ⟩ := tendsto_atTop_atTop.mp hs (z*(2^(k+1)-1))
    exact ⟨J,fun n hn => (Nat.le_div_iff_mul_le (by rw [pow_succ]; have := Nat.two_pow_pos k; omega : 0<2^(k+1)-1)).mpr (hJ n hn)⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1024*(B+1)) (by decide : 1<(2:ℕ))
  have kp : 0<k := by
    by_contra! hz
    have ek : k=0 := by omega
    rw [ek,pow_zero] at hk
    omega
  have hc : 0<4*2^k*B := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨x,xl,xu,hx⟩ := seed hc hs (badfreq (k:=k) inc hs hh hb (by omega) avoid)
  obtain ⟨z,ez,lo,hi,ht⟩ := location hb hk xl xu
  push_cast at hi ht
  obtain ⟨j,y,hy,ey⟩ := geometry _ gr kp hx ((by exact_mod_cast hc : (0:ℝ)<(4*2^k*B:ℕ)).trans_le xl) lo hi ht
  exact nohit avoid hy ey ez

noncomputable def b : ℕ → ℕ
  | 0 => 2
  | k+1 => next (terms k)

def cand (l : List ℕ) (v : ℕ) : Prop :=
  0 < v ∧ v ∉ l ∧ Nat.digits 2 v <:+: Nat.digits 2 (l.sum+v)

theorem existsCand (n : ℕ) : (Set.Nonempty {v | cand (terms n) v}) ∧ 0 < (terms n).sum := by
  induction n with
  | zero =>
    refine ⟨⟨1,?_⟩,by decide⟩
    change 0 < 1 ∧ 1 ∉ [2] ∧ Nat.digits 2 1 <:+: Nat.digits 2 3
    decide
  | succ n ih =>
    have hm : cand (terms n) (next (terms n)) := Nat.sInf_mem ih.1
    have hp := hm.1
    have hs : (terms (n+1)).sum = next (terms n) + (terms n).sum := rfl
    have hu : (terms (n+1)).sum ∉ terms (n+1) := by
      intro hv
      change (terms (n+1)).sum ∈ next (terms n) :: terms n at hv
      rw [hs] at hv
      rcases List.mem_cons.mp hv with hv | hv
      · have := ih.2
        omega
      · have := List.le_sum_of_mem hv
        omega
    have hpos : 0 < (terms (n+1)).sum := by omega
    refine ⟨⟨_,hpos,hu,?_⟩,hpos⟩
    let s := (terms (n+1)).sum
    change Nat.digits 2 s <:+: Nat.digits 2 (s+s)
    simpa only [show (s+s)/2^1 = s by omega] using infDiv (s+s) 1

theorem selectCand (n : ℕ) : IsLeast {v | cand (terms n) v} (b (n+1)) :=
  ⟨Nat.sInf_mem (existsCand n).1, fun _ h => Nat.sInf_le h⟩

theorem occurs (n v : ℕ) : v ∈ terms n ↔ ∃ i < n+1, b i = v := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨0,by omega,by simpa [b,terms,eq_comm] using h⟩
    · rintro ⟨i,hi,he⟩
      have : i=0 := by omega
      subst i
      change 2 = v at he
      simpa [terms] using he.symm
  | succ n ih =>
    change v ∈ b (n+1) :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h | ⟨i,hi,he⟩)
      · exact ⟨n+1,by omega,h.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases e : i=n+1
      · exact Or.inl (e ▸ he.symm)
      · exact Or.inr ⟨i,by omega,he⟩

theorem sums (n : ℕ) : (terms n).sum = (range (n+1)).sum b := by
  induction n with
  | zero => simp [terms,b]
  | succ n ih =>
    change b (n+1) + (terms n).sum = _
    rw [sum_range_succ,←ih,add_comm]

theorem termsLength (n : ℕ) : (terms n).length=n+1 := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms,ih,add_assoc]

theorem aShift (n : ℕ) : a (n+1) = b n := by
  cases n with
  | zero => decide
  | succ n =>
    unfold a
    rw [List.getD_reverse _ (by simp [termsLength])]
    simp [termsLength,terms,b]

end Trial

open Trial

theorem OMA.solution : type_of% @OMA.S_oeis_a316994.main := by
  let S (n : ℕ) := (range n).sum b
  have inc n : S (n+1)=S n+b n := sum_range_succ ..
  have pos n : 0 < b n := by
    cases n with
    | zero => decide
    | succ n => exact (selectCand n).1.1
  have diff {i j : ℕ} (hij : i<j) : b i ≠ b j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    intro he
    exact (selectCand j).1.2.1 ((occurs j _).mpr ⟨i,hij,he⟩)
  have inj : Function.Injective b := by
    intro i j eqn
    rcases lt_trichotomy i j with hi|he|hg
    · exact (diff hi eqn).elim
    · exact he
    · exact (diff hg eqn.symm).elim
  have ha := inj.nat_tendsto_atTop
  have hs : Tendsto S atTop atTop := (strictMono_nat_of_lt_succ (fun i => by rw [inc]; have := pos i; omega)).tendsto_atTop
  have surj (h : ℕ) (hh : 0<h) : ∃ i, b i = h := by
    by_contra hm
    let L := (Nat.digits 2 h).length
    let B := 2^L
    obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp ha (h+1)
    apply Trial.contr S b h B (N+1) hh (Nat.lt_base_pow_length_digits (by decide : 1<2)) inc hs ha
    · intro k hk n hn hp hb
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      by_contra! hf
      have hmem : F S k (m+1) ∉ terms m := by
        intro hmem
        obtain ⟨i,hi,he⟩ := (occurs m _).mp hmem
        exact hf i hi he
      have hfit : Nat.digits 2 (F S k (m+1)) <:+: Nat.digits 2 ((terms m).sum+F S k (m+1)) := by
        rw [sums]
        exact floorFits (S (m+1)) k hk
      exact hb.not_ge ((selectCand m).2 ⟨hp,hmem,hfit⟩)
    · intro n hn p he
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hmem : h ∉ terms m := by
        intro hmem
        obtain ⟨i,_,ei⟩ := (occurs m h).mp hmem
        exact hm ⟨i,ei⟩
      have hfit : Nat.digits 2 h <:+: Nat.digits 2 ((terms m).sum+h) := by
        rw [sums]
        exact (lowbits _ _ L he).trans (infDiv (S (m+1)+h) p)
      have le := (selectCand m).2 ⟨hh,hmem,hfit⟩
      have := hN (m+1) (by omega)
      omega
  have apost (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [aShift]
    exact pos i
  refine ⟨apost,fun n hn => apost n hn, ?_, ?_⟩
  · intro n hn m hm eq
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [aShift,aShift] at eq
    exact congrArg Nat.succ (inj eq)
  · intro h hh
    obtain ⟨i,hi⟩ := surj h hh
    exact ⟨i+1,show 1 ≤ i+1 by omega,(aShift i).trans hi⟩