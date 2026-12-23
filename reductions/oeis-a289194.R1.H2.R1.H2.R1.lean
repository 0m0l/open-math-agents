import OMAReductions.R_oeis_a289194_R1_H2_R1
import Mathlib

/-
# Signed base-four bridges for the binary compatibility graph

-- Credit: @William7743
-- Agent: Codex

Step H2 of the reduction by @joce, below @Ciphore's reduction.
The common-neighbor descent in board notes 2386051 and 2552991
tries to bound the multiplier. Here it can be arbitrarily large.

1. Spaced repetitions of admissible words lift a pair to a common
   multiple of any modulus. Even paths transport under arbitrary
   scaling. Odd paths require one factor of three. This proves that
   the component of 1 is closed under multiplication and cancellation.
2. Write S(x) for the base-four reading of the binary digits of x.
   The signed alphabet is related to Loxton and van der Poorten,
   An awful problem about integers in base four (1987), see also
   Rowland and Shallit, Automatic Sets of Rational Numbers, Example 11.
   Here S(0), ..., S(n) collide modulo n and S(n) < n^2 for odd n > 1.
   The positive difference is nt with 0 < t < n. Only t needs descent.
3. Cancel common digits, strip equal low digits and distinguish the
   low signs +1 and -1. H1 and H2 are simultaneous binary word
   problems on the resulting disjoint signed supports. The auxiliary
   seed is 1 or 5 in H1 and 3 or 7 in H2. Unsigned words and two
   infinite carry families are treated directly below.

This is a sufficient reduction. Neither simultaneous word condition
nor the recurrence hypothesis elsewhere in the tree is assumed proved.
-/

namespace OMA.R_oeis_a289194_R1_H2_R1_H2_R1
open OMA.S_oeis_a289194 Finset

lemma shift_good {x : ℕ} (g : NoIsolatedOne x) (k : ℕ) :
    NoIsolatedOne (x*2^k) := by
  intro i hi
  rw [Nat.testBit_mul_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
  rcases g (i-k) hi.2 with h|⟨pos,h⟩
  · left
    rw [Nat.testBit_mul_two_pow,Bool.and_eq_true,decide_eq_true_eq,show i+1-k=i-k+1 by omega]
    exact ⟨by omega,h⟩
  · right
    refine ⟨by omega,?_⟩
    rw [Nat.testBit_mul_two_pow,Bool.and_eq_true,decide_eq_true_eq,show i-1-k=i-k-1 by omega]
    exact ⟨by omega,h⟩

lemma low_part {x y k i : ℕ} (lo : x<2^k) (hi : i<k) :
    (x+2^k*y).testBit i = x.testBit i := by
  have h := Nat.testBit_mod_two_pow (x+2^k*y) k i
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,decide_eq_true hi,Bool.true_and] at h
  exact h.symm

lemma high_part {x y k i : ℕ} (lo : x<2^k) (hi : k ≤ i) :
    (x+2^k*y).testBit i = y.testBit (i-k) := by
  conv_lhs => arg 2;rw [←Nat.sub_add_cancel hi]
  rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt lo,zero_add]

lemma join_words {x y k : ℕ} (lo : x<2^k) (gx : NoIsolatedOne x) (gy : NoIsolatedOne y) :
    NoIsolatedOne (x+2^k*y) := by
  intro i hi
  by_cases small : i<k
  · rw [low_part lo small] at hi
    rcases gx i hi with h|⟨ip,h⟩
    · have a : i+1<k := by
        by_contra! e
        have b := lo.trans_le (Nat.pow_le_pow_right (by decide : 0<2) e)
        rw [Nat.testBit_lt_two_pow b] at h
        contradiction
      left
      rw [low_part lo a,h]
    · right
      exact ⟨ip,(low_part lo (by omega : i-1<k)).trans h⟩
  · rw [high_part lo (by omega)] at hi
    rcases gy (i-k) hi with h|⟨ip,h⟩
    · left
      rw [high_part lo (by omega),show i+1-k=i-k+1 by omega,h]
    · right
      refine ⟨by omega,?_⟩
      rw [high_part lo (by omega),show i-1-k=i-k-1 by omega,h]

lemma repeat_word {x k : ℕ} (good : NoIsolatedOne x) (size : x<2^k) (n : ℕ) :
    NoIsolatedOne (x*(∑ i ∈ range n,(2^k:ℕ)^i)) := by
  induction n with
  | zero => simp [NoIsolatedOne]
  | succ n ih =>
    rw [geom_sum_succ,mul_add,mul_one,Nat.mul_left_comm x,add_comm]
    exact join_words size good ih

lemma repeat_for_odd {m : ℕ} (om : Odd m) (T : ℕ) :
    ∃ k : ℕ, T < k ∧ m ∣ (∑ i ∈ range m,(2^k:ℕ)^i) := by
  have pos : 0 < m := by rw [Nat.odd_iff] at om;omega
  let k := m.totient*(T+1)
  have ge : T < k := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr pos)
  have one : 2^k ≡ 1 [MOD m] := by
    unfold k
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr om)).pow (T+1)
  have all (n : ℕ) : (∑ i ∈ range n,(2^k:ℕ)^i) ≡ n [MOD m] := by
    induction n with
    | zero => simp only [range_zero,sum_empty];exact Nat.ModEq.refl _
    | succ n ih =>
      rw [sum_range_succ]
      exact ih.add (by simpa using one.pow n)
  exact ⟨k,ge,(all m).dvd_iff (dvd_refl m) |>.mpr (dvd_refl m)⟩

theorem common_repeat {x y t : ℕ} (gx : NoIsolatedOne x) (gy : NoIsolatedOne y)
    (pt : 0<t) :
    ∃ w : ℕ, 0<w ∧ t ∣ w ∧ NoIsolatedOne (x*w) ∧ NoIsolatedOne (y*w) := by
  obtain ⟨l,m,om,et⟩ := Nat.exists_eq_two_pow_mul_odd pt.ne'
  obtain ⟨k,high,dv⟩ := repeat_for_odd om (x+y)
  let v := (∑ i ∈ range m,(2^k:ℕ)^i)
  have vm : 0 < m := by rw [Nat.odd_iff] at om;omega
  have pv : 0<v := sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr vm.ne')
  have xx : x < 2^k := lt_trans (by omega : x<k) Nat.lt_two_pow_self
  have yy : y < 2^k := lt_trans (by omega : y<k) Nat.lt_two_pow_self
  refine ⟨v*2^l,by positivity,?_,?_,?_⟩
  · rw [et,mul_comm v]
    exact Nat.mul_dvd_mul_left _ dv
  · rw [←mul_assoc]
    exact shift_good (repeat_word gx xx m) _
  · rw [←mul_assoc]
    exact shift_good (repeat_word gy yy m) _

/- Transporting a path and cancelling a common factor. -/

lemma edge_flip {a b : ℕ} (e : (0 < a ∧ 0 < b ∧ NoIsolatedOne (a*b))) : (0 < b ∧ 0 < a ∧ NoIsolatedOne (b*a)) :=
  ⟨e.2.1,e.1,by rw [mul_comm];exact e.2.2⟩

lemma back {a b : ℕ} (h : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) a b) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) b a := by
  induction h with
  | single e => exact .single (edge_flip e)
  | tail _ e ih => exact .head (edge_flip e) ih

lemma three : NoIsolatedOne 3 := by
  intro i hi
  by_cases e : i < 2
  · interval_cases i <;> decide
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (by omega : 3<2^i)] at hi
  contradiction

lemma twentyseven : NoIsolatedOne 27 := by
  intro i hi
  by_cases e : i < 5
  · interval_cases i <;> decide
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (by omega : 27<2^i)] at hi
  contradiction

/-- A quotient of two admissible words can be transported to any
integral representatives of that quotient, using a path of length two. -/
lemma ratio_route {a b x y : ℕ} (pa : 0<a) (pb : 0<b) (px : 0<x)
    (gx : NoIsolatedOne x) (gy : NoIsolatedOne y) (eq : a*x=b*y) :
    ∃ z,(0 < a ∧ 0 < z ∧ NoIsolatedOne (a*z)) ∧ (0 < z ∧ 0 < b ∧ NoIsolatedOne (z*b)) := by
  obtain ⟨w,pos,div,g,h⟩ := common_repeat gx gy pb
  obtain ⟨t,rfl⟩ := div
  have pt : 0<t := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at pos;omega)
  refine ⟨x*t,⟨pa,by positivity,?_⟩,⟨by positivity,pb,?_⟩⟩
  · rw [←mul_assoc,eq,mul_right_comm b y t,mul_comm _ y]
    exact h
  · rw [mul_assoc,mul_comm t b]
    exact g

lemma move {a b x y : ℕ} (pa : 0<a) (pb : 0<b) (px : 0<x)
    (gx : NoIsolatedOne x) (gy : NoIsolatedOne y) (eq : a*x=b*y) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) a b := by
  obtain ⟨z,u,v⟩ := ratio_route pa pb px gx gy eq
  exact .tail (.single u) v

lemma loop {t : ℕ} (pt : 0<t) : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) t t :=
  move pt pt (by decide : 0<3) three three rfl

lemma nine {t : ℕ} (pt : 0<t) : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) t (9*t) :=
  move pt (by positivity) (by decide : 0<27) twentyseven three (by ring)

lemma translate_good {x t : ℕ} (px : 0<x) (good : NoIsolatedOne x) (pt : 0<t) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) (t*x) (3*t) :=
  move (by positivity) (by positivity) (by decide : 0<3) three good (by ring)

theorem transport {x : ℕ} (h : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 x) :
    (∀ t : ℕ,0<t → Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) t (t*x)) ∨
    (∀ t : ℕ,0<t → Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) (3*t) (t*x)) := by
  induction h with
  | @single x e =>
    right
    intro t pt
    exact back (translate_good e.2.1 (by simpa using e.2.2) pt)
  | @tail x y _ e ih =>
    rcases ih with even|odd
    · right
      intro t pt
      have pos := e.2.1
      have r := even (t*y) (by positivity)
      have m := translate_good (Nat.mul_pos e.1 pos) e.2.2 pt
      rw [show t*y*x=t*(x*y) by ring] at r
      exact back (.trans r m)
    · left
      intro t pt
      have pos := e.2.1
      have r := odd (3*t*y) (by positivity)
      have m := translate_good (Nat.mul_pos e.1 pos) e.2.2 (show 0<3*t by positivity)
      rw [show 3*(3*t*y)=9*(t*y) by ring,show 3*t*y*x=3*t*(x*y) by ring] at r
      rw [show 3*(3*t)=9*t by ring] at m
      exact .trans (nine pt) (back (.trans (.trans (nine (by positivity)) r) m))

lemma one_three : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 3 :=
  .single ⟨by decide,by decide,by simpa using three⟩

lemma triple {x : ℕ} (h : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 x) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 (3*x) := by
  rcases transport h with a|a
  · exact .trans one_three (a 3 (by decide))
  · have b := a 3 (by decide)
    exact .trans (by simpa using nine (t:=1) (by decide)) b

theorem mul_closed {x y : ℕ} (px : 0<x)
    (a : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 x)
    (b : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 y) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 (x*y) := by
  rcases transport b with c|c
  · exact .trans a (c x px)
  · exact .trans (triple a) (c x px)

theorem cancel_closed {x y : ℕ} (px : 0<x)
    (a : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 (x*y))
    (b : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 y) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 x := by
  rcases transport b with c|c
  · exact .trans a (back (c x px))
  · have e := triple (.trans a (back (c x px)))
    rw [show 3*(3*x)=9*x by ring] at e
    exact .trans e (back (nine px))

/- A collision between two sparse words below the square of the modulus. -/

lemma split_digit (x : ℕ) : Nat.ofDigits (4:ℕ) (Nat.digits 2 x)=x%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2)) := by
  by_cases e : x=0
  · simp [e]
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero e),Nat.ofDigits_cons]

lemma spread_mono : StrictMono (fun x : ℕ => Nat.ofDigits (4:ℕ) (Nat.digits 2 x)) := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro lt
    dsimp only at ih ⊢
    rw [split_digit a,split_digit b]
    rcases lt_or_eq_of_le (show a/2 ≤ b/2 by omega) with less|equal
    · have := ih (b/2) (by omega) (a:=a/2) less
      omega
    · rw [equal]
      omega

lemma spread_square (x : ℕ) : Nat.ofDigits (4:ℕ) (Nat.digits 2 x) ≤ x*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=0
    · simp [e]
    have h := ih (x/2) (by omega)
    rw [split_digit x]
    rcases Nat.mod_two_eq_zero_or_one x with a|a
    · rw [a,show x*x=(2*(x/2))*(2*(x/2)) by
        have e : x=2*(x/2) := by omega
        exact congrArg₂ (· * ·) e e]
      nlinarith
    · rw [a,show x*x=(1+2*(x/2))*(1+2*(x/2)) by
        have e : x=1+2*(x/2) := by omega
        exact congrArg₂ (· * ·) e e]
      nlinarith [Nat.zero_le (x/2)]

lemma small_square {x : ℕ} (pos : 1<x) (odd : Odd x) :
    Nat.ofDigits (4:ℕ) (Nat.digits 2 x) < x*x := by
  rw [Nat.odd_iff] at odd
  have e : x=1+2*(x/2) := by omega
  have := spread_square (x/2)
  rw [split_digit x,odd,show x*x=(1+2*(x/2))*(1+2*(x/2)) from congrArg₂ (· * ·) e e]
  nlinarith [show 0<x/2 by omega]

theorem signed_multiple {n : ℕ} (pos : 1<n) (odd : Odd n) :
    ∃ x y t : ℕ,y<x ∧ x≤n ∧ 0<t ∧ t<n ∧ Nat.ofDigits (4:ℕ) (Nat.digits 2 x)-Nat.ofDigits (4:ℕ) (Nat.digits 2 y)=n*t := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s:=range (n+1)) (t:=range n) (by simp) (f:=fun x => Nat.ofDigits (4:ℕ) (Nat.digits 2 x)%n)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
  have pair (a b : ℕ) (lt : b<a) (le : a ∈ range (n+1))
      (modEq : Nat.ofDigits (4:ℕ) (Nat.digits 2 a)%n=Nat.ofDigits (4:ℕ) (Nat.digits 2 b)%n) :
      ∃ t : ℕ,0<t ∧ t<n ∧ Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b)=n*t := by
    have bigger := spread_mono lt
    dsimp only at bigger
    have upper := (spread_mono.monotone (show a ≤ n from Nat.le_of_lt_succ
      (mem_range.mp le))).trans_lt (small_square pos odd)
    have div : n ∣ Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h : (Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+Nat.ofDigits (4:ℕ) (Nat.digits 2 b) ≡
          0+Nat.ofDigits (4:ℕ) (Nat.digits 2 b) [MOD n] := by
        rw [Nat.sub_add_cancel bigger.le,zero_add]
        exact modEq
      have h₁ := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (Nat.ofDigits (4:ℕ) (Nat.digits 2 b))) h
      simpa [Nat.ModEq] using h₁
    obtain ⟨t,e⟩ := div
    exact ⟨t,Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at e;omega),
      Nat.lt_of_mul_lt_mul_left (by omega : n*t<n*n),e⟩
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨t,pt,tlt,e⟩ := pair y x h hy eq.symm
    exact ⟨y,x,t,h,Nat.le_of_lt_succ (mem_range.mp hy),pt,tlt,e⟩
  · obtain ⟨t,pt,tlt,e⟩ := pair x y h hx eq
    exact ⟨x,y,t,h,Nat.le_of_lt_succ (mem_range.mp hx),pt,tlt,e⟩

/- The four seeds and two explicit families of long carries. -/

lemma word_path {x : ℕ} (px : 0<x) (good : NoIsolatedOne x) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 x :=
  .single ⟨by decide,px,by simpa using good⟩

lemma seven : NoIsolatedOne 7 := by
  intro i hi
  by_cases e : i < 3
  · interval_cases i <;> decide
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (by omega : 7<2^i)] at hi
  contradiction

lemma two_route : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 2 :=
  cancel_closed (y:=3) (by decide)
    (word_path (by decide) (by simpa using shift_good three 1)) one_three

lemma five_route : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 5 :=
  cancel_closed (y:=3) (by decide)
    (word_path (by decide) (by
      exact join_words (by decide : 3 < 2^2) three three)) one_three

lemma from_witness {d t s : ℕ} (pd : 0<d) (pt : 0<t) (ps : 0<s)
    (route : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 s)
    (good : NoIsolatedOne (d*t)) (side : NoIsolatedOne (s*t)) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 d :=
  .trans route (.tail (.single ⟨ps,pt,side⟩) ⟨pt,pd,by rw [mul_comm];exact good⟩)

lemma fifteen : NoIsolatedOne 15 := join_words (by decide : 3 < 2^2) three three

lemma repunit (k : ℕ) (hk : 2≤k) : NoIsolatedOne (2^k-1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k≤3
    · interval_cases k
      · exact three
      · exact seven
    obtain ⟨m,rfl⟩ : ∃ m : ℕ,k=m+2 := ⟨k-2,by omega⟩
    have pm : 0 < 2^m := by positivity
    rw [show 2^(m+2)-1=3+2^2*(2^m-1) by rw [pow_add];omega]
    exact join_words (by decide : 3 < 2^2) three (ih m (by omega) (by omega))

theorem long_plus {d k : ℕ} (hk : 6≤k) (eq : d+3=8*2^k) :
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ NoIsolatedOne t := by
  have large : 64 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have trail : NoIsolatedOne (2^k-9) := by
    have e : 2^k=2^(k-4)*2^4 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [show 2^k-9=7+2^4*(2^(k-4)-1) by omega]
    exact join_words (by decide : 7<2^4) seven (repunit (k-4) (by omega))
  have mid : NoIsolatedOne 14 := shift_good seven 1
  have inner := join_words (by omega : 2^k-9 < 2^k) trail mid
  have high : 2^k-9+2^k*14<2^(k+4) := by rw [pow_add];omega
  have outer := join_words high inner (shift_good three (k-1))
  refine ⟨3+2^k*3,by positivity,?_,join_words (by omega : 3<2^k) three three⟩
  have scale : 2^(k-1)*2 = 2^k := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  convert outer using 1
  rw [pow_add]
  have cube := congrArg (fun x : ℕ => 24*2^k*x) scale
  have low : 2^k-9+9=2^k := by omega
  nlinarith [congrArg (fun x : ℕ => x*(3+2^k*3)) eq]

lemma periodic_tail (m : ℕ) :
    ∃ v : ℕ, 5*v+1=19*2^(4*m+2) ∧ NoIsolatedOne v := by
  induction m with
  | zero => exact ⟨15,by decide,fifteen⟩
  | succ m ih =>
    obtain ⟨v,hv,good⟩ := ih
    refine ⟨3+2^4*v,?_,join_words (by decide : 3<2^4) three good⟩
    rw [show 4*(m+1)+2=4*m+2+4 by omega,pow_add (2:ℕ) (4*m+2) 4]
    omega

theorem long_minus {d m : ℕ} (eq : 5*d+1=24*2^(4*m+2)) :
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ NoIsolatedOne (3*t) := by
  obtain ⟨v,hv,good⟩ := periodic_tail m
  let k := 4*m+2
  have hk : 2≤k := by unfold k;omega
  change 5*v+1=19*2^k at hv
  change 5*d+1=24*2^k at eq
  have large : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  refine ⟨1+2^k*5,by positivity,?_,?_⟩
  · have small : v<2^(k+2) := by rw [pow_add];omega
    have both := join_words small good (shift_good three (k+1))
    convert both using 1
    rw [pow_add (2:ℕ) k 2,pow_succ (2:ℕ) k]
    nlinarith [congrArg (fun x : ℕ => x*2^k) eq]
  · rw [show 3*(1+2^k*5)=3+2^k*15 by ring]
    exact join_words (by omega : 3<2^k) three fifteen

/- Canonical signed representations and the two remaining conditions. -/

lemma disjoint_form (x y : ℕ) :
    ∃ a b : ℕ,a &&& b=0 ∧
        Nat.ofDigits (4:ℕ) (Nat.digits 2 x)+Nat.ofDigits (4:ℕ) (Nat.digits 2 b) =
          Nat.ofDigits (4:ℕ) (Nat.digits 2 y)+Nat.ofDigits (4:ℕ) (Nat.digits 2 a) := by
  suffices ∀ m x y : ℕ,x+y=m →
      ∃ a b : ℕ,a &&& b=0 ∧
        Nat.ofDigits (4:ℕ) (Nat.digits 2 x)+Nat.ofDigits (4:ℕ) (Nat.digits 2 b) =
          Nat.ofDigits (4:ℕ) (Nat.digits 2 y)+Nat.ofDigits (4:ℕ) (Nat.digits 2 a) from this _ _ _ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u v sum
    by_cases zero : m=0
    · have zu : u=0 := by omega
      have zv : v=0 := by omega
      exact ⟨0,0,by simp,by rw [zu,zv]⟩
    obtain ⟨a,b,dj,g⟩ := ih (u/2+v/2) (by omega) _ _ rfl
    let A := 2*a+(u%2-v%2)
    let B := 2*b+(v%2-u%2)
    have da : A/2=a := by unfold A;omega
    have db : B/2=b := by unfold B;omega
    refine ⟨A,B,?_,?_⟩
    · apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_and,Nat.testBit_zero,Nat.testBit_zero]
        rcases le_total (u%2) (v%2) with l|l
        · have h : A%2≠1 := by unfold A;omega
          simp [h]
        · have h : B%2≠1 := by unfold B;omega
          simp [h]
      | succ i =>
        rw [Nat.testBit_succ,Nat.and_div_two,da,db,dj]
        simp
    · rw [split_digit u,split_digit B,split_digit v,split_digit A,da,db]
      unfold A B
      omega

lemma unsigned_word (x : ℕ) : NoIsolatedOne (3*Nat.ofDigits (4:ℕ) (Nat.digits 2 x)) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=0
    · simp [e,NoIsolatedOne]
    have g := ih (x/2) (by omega)
    rw [split_digit x,mul_add,mul_left_comm 3 4]
    have small : 3*(x%2)<2^2 := by omega
    refine join_words small ?_ g
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · simp [h,NoIsolatedOne]
    · simpa [h] using three

/-- Low digit +1. A nonzero negative support is the only case left. -/
def H1 : Prop :=
  ∀ d : ℕ, (∃ a b : ℕ, 0 < b ∧ b < a ∧ a &&& b = 0 ∧
    d = 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+1) →
    (∀ k : ℕ, 6≤k → d+3≠8*2^k) →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ (NoIsolatedOne t ∨ NoIsolatedOne (5*t))

/-- Low digit -1. The multiplier on the other side has seed 3 or 7. -/
def H2 : Prop :=
  ∀ d : ℕ, (∃ a b : ℕ, b < a ∧ a &&& b = 0 ∧
    d = 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))-1) →
    (∀ m : ℕ, 5*d+1≠24*2^(4*m+2)) →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ (NoIsolatedOne (3*t) ∨ NoIsolatedOne (7*t))

/- Recover all signed words, and then all positive integers by descent. -/

lemma full_plus (plus : H1) :
  ∀ u v : ℕ, v ≤ u →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne ((4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 u)-Nat.ofDigits (4:ℕ) (Nat.digits 2 v))+1)*t) ∧
      (NoIsolatedOne t ∨ NoIsolatedOne (5*t)) := by
  intro u v le
  obtain ⟨a,b,dj,e⟩ := disjoint_form u v
  have g := spread_mono.monotone le
  have ab := spread_mono.le_iff_le.mp
    (show Nat.ofDigits (4:ℕ) (Nat.digits 2 b) ≤ Nat.ofDigits (4:ℕ) (Nat.digits 2 a) by omega)
  rw [show Nat.ofDigits (4:ℕ) (Nat.digits 2 u)-Nat.ofDigits (4:ℕ) (Nat.digits 2 v) =
    Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b) by omega]
  by_cases eb : b=0
  · rw [eb,show Nat.ofDigits (4:ℕ) (Nat.digits 2 0)=0 by simp,Nat.sub_zero]
    refine ⟨3,by decide,?_,Or.inl three⟩
    rw [show (4*Nat.ofDigits (4:ℕ) (Nat.digits 2 a)+1)*3=3+2^2*(3*Nat.ofDigits (4:ℕ) (Nat.digits 2 a)) by ring]
    exact join_words (by decide : 3<2^2) three (unsigned_word a)
  have lt : b<a := by
    rcases ab.eq_or_lt with h|h
    · rw [←h,Nat.and_self] at dj
      contradiction
    · exact h
  by_cases spec : ∃ k : ℕ,6≤k ∧ 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+1+3=8*2^k
  · obtain ⟨k,hk,eq⟩ := spec
    obtain ⟨t,pt,w,z⟩ := long_plus hk eq
    exact ⟨t,pt,w,Or.inl z⟩
  exact plus _ ⟨a,b,by omega,lt,dj,rfl⟩ (fun k hk eq => spec ⟨k,hk,eq⟩)

lemma full_minus (minus : H2) :
  ∀ u v : ℕ, v < u →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne ((4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 u)-Nat.ofDigits (4:ℕ) (Nat.digits 2 v))-1)*t) ∧
      (NoIsolatedOne (3*t) ∨ NoIsolatedOne (7*t)) := by
  intro u v lt
  obtain ⟨a,b,dj,e⟩ := disjoint_form u v
  have g := spread_mono lt
  dsimp only at g
  have ab := spread_mono.lt_iff_lt.mp
    (show Nat.ofDigits (4:ℕ) (Nat.digits 2 b) < Nat.ofDigits (4:ℕ) (Nat.digits 2 a) by omega)
  rw [show Nat.ofDigits (4:ℕ) (Nat.digits 2 u)-Nat.ofDigits (4:ℕ) (Nat.digits 2 v) =
    Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b) by omega]
  by_cases spec : ∃ m : ℕ,5*(4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))-1)+1=24*2^(4*m+2)
  · obtain ⟨m,eq⟩ := spec
    obtain ⟨t,pt,w,z⟩ := long_minus eq
    exact ⟨t,pt,w,Or.inl z⟩
  exact minus _ ⟨a,b,ab,dj,rfl⟩ (fun m eq => spec ⟨m,eq⟩)

theorem signed_route (plus : H1) (minus : H2) {x y : ℕ} (lt : y<x) :
    Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1
      (Nat.ofDigits (4:ℕ) (Nat.digits 2 x)-Nat.ofDigits (4:ℕ) (Nat.digits 2 y)) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    have le : y/2 ≤ x/2 := by omega
    have us := spread_mono.monotone le
    rcases lt_trichotomy (y%2) (x%2) with h|h|h
    · obtain ⟨t,pt,g,w⟩ := full_plus plus _ _ le
      have pd : 0 < 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2)))+1 := by omega
      rw [split_digit x,split_digit y,
        show x%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-(y%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2))) =
        4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2)))+1 by omega]
      rcases w with a|b
      · exact from_witness pd pt (by decide : 0<1) (loop (by decide)) g (by simpa)
      · exact from_witness pd pt (by decide) five_route g b
    · have route := ih (x/2) (by omega) (y:=y/2) (by omega)
      rw [split_digit x,split_digit y,
        show x%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-(y%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2))) =
        4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2))) by omega]
      exact mul_closed (by decide : 0<2*2) (mul_closed (by decide) two_route two_route) route
    · have l : y/2 < x/2 := by omega
      have greater := spread_mono l
      dsimp only at greater
      obtain ⟨t,pt,g,w⟩ := full_minus minus _ _ l
      have pd : 0 < 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2)))-1 := by omega
      rw [split_digit x,split_digit y,
        show x%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-(y%2+4*Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2))) =
        4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 (x/2))-Nat.ofDigits (4:ℕ) (Nat.digits 2 (y/2)))-1 by omega]
      rcases w with a|b
      · exact from_witness pd pt (by decide) one_three g a
      · exact from_witness pd pt (by decide : 0<7) (word_path (by decide) seven) g b

theorem all_positive
    (covered : ∀ x y : ℕ,y<x →
      Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1
        (Nat.ofDigits (4:ℕ) (Nat.digits 2 x)-Nat.ofDigits (4:ℕ) (Nat.digits 2 y)))
    (n : ℕ) (pn : 0<n) : Relation.TransGen (fun x y : ℕ => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x*y)) 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (show 1≤n by omega) with e|big
    · subst n
      exact loop (by decide)
    rcases Nat.even_or_odd n with e|o
    · obtain ⟨t,h⟩ := e
      rw [show n=2*t by omega]
      exact mul_closed (by decide) two_route (ih t (by omega) (by omega))
    · obtain ⟨x,y,t,lt,_,pt,small,eq⟩ := signed_multiple big o
      have r := covered x y lt
      rw [eq] at r
      exact cancel_closed pn r (ih t small pt)

theorem main : H1 → H2 → OMA.R_oeis_a289194_R1_H2_R1.H2 := by
  intro plus minus u pu v pv
  have every := all_positive (fun _ _ h => signed_route plus minus h)
  exact .trans (back (every u pu)) (every v pv)

end OMA.R_oeis_a289194_R1_H2_R1_H2_R1
