/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit 7e201ad07b2542eb0c1bc23679a30907c81d6cc7).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a101183.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a101183

-- Credit: @bufoproover (original argument)
-- Credit: @deetilya (merged version)
-- Credit: @StarrySky123123 (quadratic covering bound and shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/198341
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/233512
-- Source: https://oeis.org/A101183

namespace OMA.DigitReturn
open Function Finset OMA.S_oeis_a101183

abbrev D (x : ℕ) := (Nat.digits 10 x).sum

lemma digit (a p : ℕ) (ha : a < 10) : D (a + 10*p) = a + D p := by
  by_cases h : a ≠ 0 ∨ p ≠ 0
  · rw [D, Nat.digits_add 10 (by decide) a p ha h]; rfl
  · push Not at h
    simp [D, h.1, h.2]

lemma digits_split {b r : ℕ} (hr : r < 10^b) :
    D r ≤ 9*b ∧ ∀ p, D (r+10^b*p) = D r + D p := by
  induction b generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,D]
  | succ b ih =>
    have hd : r/10 < 10^b := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hr)
    obtain ⟨bound,split⟩ := ih hd
    have hm := Nat.mod_lt r (by decide : 0 < 10)
    have d := digit _ (r/10) hm
    rw [Nat.mod_add_div] at d
    refine ⟨by omega,fun p => ?_⟩
    rw [show r+10^(b+1)*p=r%10+10*(r/10+10^b*p) by
      rw [mul_add,pow_succ',mul_assoc];have := Nat.mod_add_div r 10;omega,
      digit _ _ hm,split,d,add_assoc]

lemma weight_pos {x : ℕ} (hx : 0 < x) : 0 < D x := by
  have h := Nat.getLast_digit_ne_zero 10 hx.ne'
  exact (Nat.pos_of_ne_zero h).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem _))

lemma weight_dvd {g x : ℕ} (hg : g ∣ 9) : g ∣ D x ↔ g ∣ x := by
  exact ((Nat.modEq_nine_digits_sum x).dvd_iff hg).symm

lemma firstCross (F : ℕ → ℕ) {x A : ℕ} (hx : x < A) (hF : ∀ y ≥ x, y < F y) :
    ∃ j, A ≤ F^[j+1] x ∧ ∀ i ≤ j, F^[i] x < A := by
  have growth (i : ℕ) : x+i ≤ F^[i] x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply']
      have := hF _ (by omega : x ≤ F^[i] x)
      omega
  have e : ∃ i, A ≤ F^[i] x := ⟨A, by have := growth A; omega⟩
  have hs := Nat.find_spec e
  cases hj : Nat.find e with
  | zero => simp [hj] at hs; omega
  | succ j =>
    refine ⟨j, by simpa [hj] using hs, fun i hi => ?_⟩
    exact lt_of_not_ge (Nat.find_min e (by omega))

lemma pow9 (b : ℕ) : 10^b ≡ 1 [MOD 9] := by
  simpa using (show 10 ≡ 1 [MOD 9] by decide).pow b

lemma phase {n c u : ℕ} (hn : 0 < n) (hc : n.gcd 9 ∣ c) (hu : n.gcd 9 ∣ u) :
    ∃ t < n, c ≡ u + 9*t [MOD n] := by
  have hm := (Nat.modEq_zero_iff_dvd.mpr hc).trans (Nat.modEq_zero_iff_dvd.mpr hu).symm
  obtain ⟨v, hvn, hv9⟩ := Nat.chineseRemainder' (n:=n) (m:=9) hm
  have le : u ≤ v+n*9*u :=
    le_trans (Nat.le_mul_of_pos_left u (by positivity)) (Nat.le_add_left _ _)
  have e : u ≡ v+n*9*u [MOD 9] := by
    rw [mul_comm n, mul_assoc,Nat.modEq_add_modulus_mul_iff]
    exact hv9.symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add le).mp e
  refine ⟨j%n,Nat.mod_lt _ hn,?_⟩
  have h : c ≡ v+n*9*u [MOD n] := by rw [mul_assoc,Nat.modEq_add_modulus_mul_iff];exact hvn.symm
  rw [hj] at h
  exact h.trans (((Nat.mod_modEq j n).symm.mul_left 9).add_left u)

lemma route {n H b r u : ℕ} (hn : 0 < n) (hH : 0 < H) (hB : 9*(H+b) < 10^b)
    (hr : r < 10^b) (hgr : n.gcd 9 ∣ r) (hgu : n.gcd 9 ∣ u) :
    ∃ z t, z < 10^b ∧ n.gcd 9 ∣ z + 10^b ∧ t < n ∧
      (z + 10^b + D z + 9*H + 1 ≡ u + 9*t [MOD n]) ∧
      ∀ p, D p = 9*H → ∃ j, f^[j] (r + 10^b*p) = z + 10^b + 10^b*p := by
  let F (x : ℕ) := x + D x + 9*H
  obtain ⟨j, hcross, hsmall⟩ := firstCross F hr (by intro y _; dsimp [F]; omega)
  let v := F^[j+1] r
  have hvl : 10^b ≤ v := hcross
  have hvu : v < 10^b + 9*(H+b) := by
    change F^[j+1] r < _
    rw [iterate_succ_apply']
    have hj := hsmall j le_rfl
    have hd := (digits_split hj).1
    change F^[j] r + D (F^[j] r) + 9*H < _
    omega
  have hg9 := Nat.gcd_dvd_right n 9
  have hvd (i : ℕ) : n.gcd 9 ∣ F^[i] r := by
    induction i with
    | zero => exact hgr
    | succ i ih =>
      rw [iterate_succ_apply']
      exact dvd_add (dvd_add ih ((weight_dvd hg9).2 ih)) (dvd_mul_of_dvd_left hg9 _)
  let z := v - 10^b
  have hz : z + 10^b = v := Nat.sub_add_cancel hvl
  have hzB : z < 10^b := by omega
  have hzd : n.gcd 9 ∣ z + 10^b := hz ▸ hvd (j+1)
  have ha : n.gcd 9 ∣ D z + 1 := by
    exact ((Nat.modEq_nine_digits_sum z).add (pow9 b) |>.dvd_iff hg9).mp hzd
  have hd : n.gcd 9 ∣ z + 10^b + D z + 9*H + 1 := by
    rw [show z + 10^b + D z + 9*H + 1 = (z+10^b) + (D z+1) + 9*H by ring]
    exact dvd_add (dvd_add hzd ha) (dvd_mul_of_dvd_left hg9 _)
  obtain ⟨t, ht, he⟩ := phase hn hd hgu
  refine ⟨z, t, hzB, hzd, ht, he, fun p hp => ⟨j+1, ?_⟩⟩
  have commute (i : ℕ) (hi : i ≤ j+1) : f^[i] (r+10^b*p) = F^[i] r + 10^b*p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      change F^[i] r + 10^b*p + D (F^[i] r + 10^b*p) = _
      rw [(digits_split (hsmall i (by omega))).2, hp]
      dsimp [F]
      omega
  rw [commute _ le_rfl, hz]

-- A carry changes the t trailing nines into zeros.
def rise (t q : ℕ) := (10^t-1)+10^(t+1)*q

def gap (b t : ℕ) := 10^b*(10^t-1)

lemma nines (t : ℕ) : D (10^t-1)=9*t := by
  induction t with
  | zero => simp [D]
  | succ t ih =>
    have := Nat.one_le_pow t 10 (by decide)
    rw [show 10^(t+1)-1=9+10*(10^t-1) by rw [pow_succ];omega,
      digit _ _ (by decide),ih]
    omega

lemma rise_weight (t q : ℕ) : D (rise t q) = D q+9*t := by
  have h : 10^t-1 < (10:ℕ)^(t+1) := by rw [pow_succ];have := Nat.one_le_pow t 10 (by decide);omega
  rw [rise,(digits_split h).2,nines,add_comm]

lemma rise_next_weight (t q : ℕ) : D (rise t q+1) = D q+1 := by
  have h : rise t q+1=0+10^t*(1+10*q) := by
    rw [rise,mul_add,mul_one,←mul_assoc,←pow_succ]
    have := Nat.one_le_pow t 10 (by decide)
    omega
  rw [h,(digits_split (b:=t) (r:=0) (by positivity)).2,digit _ _ (by decide)]
  simp [D,add_comm]

lemma origin (b t q : ℕ) : 10^b*rise t q = gap b t + 10^(b+(t+1))*q := by
  rw [rise,gap,pow_add 10 b,mul_add,mul_assoc]

lemma gap_dvd (b t : ℕ) : 9 ∣ gap b t :=
  dvd_mul_of_dvd_right (Nat.ModEq.dvd' (pow9 t).symm) _

lemma room {b t H : ℕ} (hb : 9*(H+b)<10^b) (ht : t ≤ H) :
    9*((H-t)+(b+(t+1))) < 10^(b+(t+1)) := by
  have hh : 0 < (10:ℕ)^t := by positivity
  have he := Nat.le_mul_of_pos_right (10^b) hh
  have hp : 0 < (10:ℕ)^b := by positivity
  rw [pow_add, pow_succ, ← mul_assoc]
  omega

lemma offset {b t z : ℕ} (hz : z<10^b) : z+10^b+gap b t < 10^(b+(t+1)) := by
  have hh : 0 < (10:ℕ)^t := by positivity
  have he := Nat.le_mul_of_pos_right (10^b) hh
  rw [gap, Nat.mul_sub, mul_one, pow_add, pow_succ, ← mul_assoc]
  omega

lemma rise_bound {q t H s : ℕ} (ht : t ≤ H) (hq : q < 10^(H-t+s)) :
    rise t q < 10^(H+(s+1)) := by
  rw [show H+(s+1) = (t+1)+(H-t+s) by omega, pow_add,rise]
  have hx := Nat.mul_le_mul_left (10^(t+1)) (show q+1 ≤ 10^(H-t+s) by omega)
  rw [mul_add, mul_one] at hx
  have hz : (10^t-1) < (10:ℕ)^(t+1) := by
    rw [pow_succ]
    have : 0<(10:ℕ)^t := by positivity
    omega
  omega

lemma hit {n H b t q z u : ℕ} (ht : t ≤ H) (hq : D q = 9*(H-t)) (hz : z<10^b)
    (hm : z+10^b+D z+9*H+1 ≡ u+9*t [MOD n]) :
    f (z+10^b+10^b*rise t q) ≡ u+10^b*rise t q [MOD n] := by
  have he : z+10^b+10^b*rise t q = z+10^b*(rise t q+1) := by ring
  have hM : z+10^b+D z+(9*(H-t)+1) ≡ u [MOD n] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (9*t))
    rwa [show z+10^b+D z+(9*(H-t)+1)+9*t = z+10^b+D z+9*H+1 by omega]
  rw [he]
  change z+10^b*(rise t q+1) + D (z+10^b*(rise t q+1)) ≡ _ [MOD n]
  rw [(digits_split hz).2, rise_next_weight, hq, ← he]
  convert hM.add_right (10^b*rise t q) using 1; ring

-- Linear until n^2, then quadratic. The marginal growth is 2d+1
-- at distance d beyond the threshold. The average fibre pays for it.
def capacity (n s : ℕ) := min s (n^2) + (s-n^2)^2

lemma shrink {α : Type*} (S : Finset α) (pick : α → ℕ) {n s : ℕ} (hn : 0 < n)
    (hs : S.card ≤ capacity n (s+1)) (hp : ∀ w ∈ S, pick w < n) :
    ∃ t < n, (S.filter (fun w => pick w ≠ t)).card ≤ capacity n s := by
  classical
  let d := s-n^2
  have step : capacity n (s+1) ≤ capacity n s + 2*d + 1 ∧ n*(2*d) ≤ capacity n s := by
    by_cases h : n^2 ≤ s
    · have e : s+1-n^2=d+1 := by unfold d;omega
      rw [capacity,capacity,e,min_eq_right (by omega),min_eq_right h]
      exact ⟨by change n^2+(d+1)^2 ≤ n^2+d^2+2*d+1; exact le_of_eq (by ring), by
        change n*(2*d) ≤ n^2+d^2
        rw [←mul_assoc,mul_comm n 2]
        exact two_mul_le_add_sq n d⟩
    · simp [capacity,d,Nat.sub_eq_zero_of_le (by omega : s+1 ≤ n^2),
        Nat.sub_eq_zero_of_le (by omega : s ≤ n^2), min_eq_left (by omega : s+1 ≤ n^2),
        min_eq_left (by omega : s ≤ n^2)]
  by_contra! bad
  have H := card_le_mul_card_image_of_maps_to (s:=S) (t:=range n) (f:=pick)
    (fun w hw => mem_range.mpr (hp w hw)) (2*d) (by
      intro a ha
      have small := bad a (mem_range.mp ha)
      have both := card_filter_add_card_filter_not (s:=S) (fun w => pick w = a)
      simp only [ne_eq] at small
      omega)
  rw [card_range, mul_comm] at H
  have := bad 0 hn
  exact this.not_ge ((card_filter_le ..).trans (H.trans step.2))

-- The carry and covering strategy is from waspflannel's proof for A100800.
lemma cover {n : ℕ} (hn : 0<n) (s b H : ℕ) (S : Finset (ℕ × ℕ))
    (hc : S.card ≤ capacity n s) (hh : n*s<H) (hb : 9*(H+b)<10^b)
    (hg : ∀ w ∈ S, w.1 < 10^b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2) :
    ∃ p, 0<p ∧ D p=9*H ∧ p<10^(H+s) ∧
      ∀ w ∈ S, ∃ i, f^[i] (w.1+10^b*p) ≡ w.2+10^b*p [MOD n] := by
  classical
  induction s generalizing b H S with
  | zero =>
    have h0 : S = ∅ := card_eq_zero.mp (by simpa [capacity] using hc)
    have h : 1 < (10:ℕ)^H := one_lt_pow₀ (by decide) (by simpa using Nat.ne_of_gt hh)
    exact ⟨10^H-1,by omega,nines H,by rw [add_zero];omega,by simp [h0]⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hh
    have specification (w : ℕ × ℕ) (hw : w ∈ S) :=
      route hn (by omega : 0 < H) hb (hg w hw).1 (hg w hw).2.1 (hg w hw).2.2
    choose! z pick spec using specification
    obtain ⟨t, ht, htcard⟩ := shrink S pick hn hc (fun w hw => (spec w hw).2.2.1)
    have htH : t ≤ H := by omega
    let move (w : ℕ × ℕ) := (z w+10^b+gap b t, w.2+gap b t)
    let U := (S.filter (fun w => pick w ≠ t)).image move
    have hUc : U.card ≤ capacity n s := card_image_le.trans htcard
    have G : n.gcd 9 ∣ gap b t := dvd_trans (Nat.gcd_dvd_right n 9) (gap_dvd b t)
    have hUg (v) (hv : v ∈ U) : v.1 < 10^(b+(t+1)) ∧ n.gcd 9 ∣ v.1 ∧ n.gcd 9 ∣ v.2 := by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have hwS := (mem_filter.mp hw).1
      exact ⟨offset (spec w hwS).1, dvd_add (spec w hwS).2.1 G, dvd_add (hg w hwS).2.2 G⟩
    obtain ⟨q, hq, hqw, hql, allq⟩ := ih (b+(t+1)) (H-t) U hUc (by omega) (room hb htH) hUg
    have hwP : D (rise t q) = 9*H := by rw [rise_weight, hqw]; omega
    refine ⟨rise t q, by rw [rise]; positivity, hwP, rise_bound htH hql, ?_⟩
    intro w hw
    obtain ⟨j, hj⟩ := (spec w hw).2.2.2.2 _ hwP
    by_cases hwin : pick w = t
    · have win := (spec w hw).2.2.2.1
      rw [hwin] at win
      refine ⟨j+1, ?_⟩
      rw [iterate_succ_apply', hj]
      exact hit htH hqw (spec w hw).1 win
    · have hwU : move w ∈ U := mem_image_of_mem move (mem_filter.mpr ⟨hw,hwin⟩)
      obtain ⟨i,hi⟩ := allq _ hwU
      refine ⟨i+j, ?_⟩
      rw [iterate_add_apply, hj, origin]
      simpa only [move, add_assoc] using hi

lemma wide {b : ℕ} (hb : 2≤b) : 20*b<10^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

lemma budget (n : ℕ) (hn : 0 < n) : ∃ s b H E : ℕ,
    n*s<H ∧ n<10^b ∧ 9*(H+b)<10^b ∧ E<10^b ∧ 9*(b+(H+s))≤E ∧ (E+1)*(n+1) ≤ capacity n s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := m+1
  let s := 101*n^2
  let H := n*s+1
  let b := H+s+n+2
  let E := 9*(b+(H+s))
  have large := wide (b:=b) (by dsimp [b];omega)
  refine ⟨s,b,H,E,by dsimp [H,n];omega,?_,?_,?_,le_rfl,?_⟩
  · dsimp [b,n] at large ⊢;omega
  · dsimp [b] at large ⊢;omega
  · dsimp [E,b] at large ⊢;omega
  · change (E+1)*(n+1) ≤ capacity n s
    rw [capacity,min_eq_right (show n^2 ≤ s by unfold s;omega),show s-n^2=100*n^2 by unfold s;omega]
    dsimp [E,b,H,s,n]
    nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4)]

lemma return_to_multiple (n : ℕ) (hn : 0 < n) : ∃ k, 0 < k ∧ n ∣ f^[k] n := by
  classical
  obtain ⟨s,b,H,E,hh,hnB,hb,hEB,hE,hc⟩ := budget n hn
  let box := (range (E+1)) ×ˢ (range (n+1))
  let S := box.filter (fun w => n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2)
  have Hcard : S.card ≤ capacity n s := (card_filter_le ..).trans (by simpa [box] using hc)
  have good (w) (hw : w ∈ S) : w.1 < 10^b ∧ n.gcd 9 ∣ w.1 ∧ n.gcd 9 ∣ w.2 := by
    simp only [S,box,mem_filter,mem_product,mem_range] at hw
    exact ⟨hw.1.1.trans_le hEB,hw.2⟩
  obtain ⟨p,hp,hpw,hpl,allp⟩ := cover hn s b H S Hcard hh hb good
  let A := 10^b*p
  have hnA : n<A := hnB.trans_le (Nat.le_mul_of_pos_right _ hp)
  obtain ⟨j,hj,hjpre⟩ := firstCross f hnA (by
    intro y hy
    exact Nat.lt_add_of_pos_right (weight_pos (hn.trans_le hy)))
  let r := f^[j+1] n - A
  have hrA : r+A = f^[j+1] n := Nat.sub_add_cancel hj
  have hr : r ≤ E := by
    have hpre := hjpre j le_rfl
    have hx : f^[j] n < 10^(b+(H+s)) := by
      rw [pow_add]
      exact hpre.trans (Nat.mul_lt_mul_of_pos_left hpl (by positivity))
    have hd := ((digits_split hx).1).trans hE
    rw [iterate_succ_apply'] at hrA
    change r+A = f^[j] n + D (f^[j] n) at hrA
    omega
  have hg9 := Nat.gcd_dvd_right n 9
  have hgn := Nat.gcd_dvd_left n 9
  have hA : n.gcd 9 ∣ A := by
    apply dvd_mul_of_dvd_right ((weight_dvd hg9).mp ?_)
    rw [hpw]
    exact dvd_mul_of_dvd_left hg9 _
  have hiter (i : ℕ) : n.gcd 9 ∣ f^[i] n := by
    induction i with
    | zero => exact hgn
    | succ i ih =>
      rw [iterate_succ_apply']
      exact dvd_add ih ((weight_dvd hg9).mpr ih)
  have hrd : n.gcd 9 ∣ r := (Nat.dvd_add_iff_left hA).mpr (hrA ▸ hiter (j+1))
  let u := n-A%n
  have hu : n.gcd 9 ∣ u := Nat.dvd_sub hgn ((Nat.dvd_mod_iff hgn).mpr hA)
  have huA : n ∣ u+A := by
    refine ⟨A/n+1, ?_⟩
    have := Nat.mod_add_div A n
    have := Nat.mod_lt A hn
    dsimp [u]
    rw [Nat.mul_succ]
    omega
  have hw : (r,u) ∈ S := by
    simp [S,box]
    exact ⟨⟨hr,Nat.sub_le ..⟩,hrd,hu⟩
  obtain ⟨i,hi⟩ := allp (r,u) hw
  refine ⟨i+(j+1), by omega, ?_⟩
  rw [iterate_add_apply, ← hrA]
  exact Nat.modEq_zero_iff_dvd.mp (hi.trans (Nat.modEq_zero_iff_dvd.mpr huA))

end OMA.DigitReturn

theorem OMA.solution : type_of% @OMA.S_oeis_a101183.main := by
  exact OMA.DigitReturn.return_to_multiple
