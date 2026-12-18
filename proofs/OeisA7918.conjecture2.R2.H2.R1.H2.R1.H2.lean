import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1
import Mathlib
open scoped BigOperators
namespace A7918Finite
private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

private def repeatMask (w q a : ℕ) : ℕ :=
  a * (((1 <<< (q*(w/q+1)))-1)/((1 <<< q)-1))

private def lowBits (w : ℕ) : ℕ := (1 <<< w)-1

private theorem lowBits_eq (w : ℕ) : lowBits w = 2^w-1 := by
  rw [lowBits, Nat.one_shiftLeft]

private theorem repeatMask_bit {w q a i : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) : (repeatMask w q a).testBit i = a.testBit (i%q) := by
  have hr := Nat.mod_add_div w q
  have hb := Nat.mod_lt w hq
  have hbound : i < q*(w/q+1) := by rw [Nat.mul_succ]; omega
  simp only [repeatMask, Nat.one_shiftLeft]
  rw [← rep_eq hq, rep_bit hq ha hbound]

private theorem lowBits_bit (w i : ℕ) : (lowBits w).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa [lowBits_eq] using h


private def first (lo p : ℕ) : ℕ := ((p-lo%p)*((p+1)/2))%p

private theorem first_eq {lo i p : ℕ} (hp : 0 < p) (hodd : p%2 = 1)
    (hd : p ∣ lo+2*i) : i%p = first lo p := by
  have hbase : lo + (p-lo%p) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (by
    have H := Nat.mod_add_div lo p
    have ht := Nat.mod_lt lo hp
    refine ⟨lo/p+1, ?_⟩
    rw [Nat.mul_succ]
    omega)
  have he : lo + 2*i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
  have hc : 2*i ≡ p-lo%p [MOD p] := Nat.ModEq.add_left_cancel' lo (he.trans hbase.symm)
  have hu : 2*((p+1)/2) ≡ 1 [MOD p] := by
    rw [show 2*((p+1)/2) = p+1 by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1
  have hh : i ≡ (p-lo%p)*((p+1)/2) [MOD p] := by
    have H := (hc.mul_right ((p+1)/2))
    rw [show 2*i*((p+1)/2)=2*((p+1)/2)*i by ring] at H
    simpa only [one_mul] using (hu.mul_right i).symm.trans H
  exact hh

private def crossing (lo w p : ℕ) : ℕ := (repeatMask w p 1) <<< first lo p

private theorem crossing_eq (lo w p : ℕ) : crossing lo w p = repeatMask w p (2^first lo p) := by
  simp only [crossing, repeatMask, one_mul, Nat.shiftLeft_eq]
  exact Nat.mul_comm _ _

private theorem crossing_bit {lo w p i : ℕ} (hpos : 0 < p) (hodd : p%2 = 1)
    (hi : i < w) (hd : p ∣ lo+2*i) : (crossing lo w p).testBit i = true := by
  rw [crossing_eq]
  have hb : 2^first lo p < 2^p :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt _ hpos)
  rw [repeatMask_bit hpos hb hi, Nat.testBit_two_pow, first_eq hpos hodd hd]
  simp

private def sieveBits (lo w : ℕ) (ps : List ℕ) : ℕ :=
  lowBits w &&& (lowBits w ^^^ ps.foldl (fun x p => x ||| crossing lo w p) 0)

private theorem struck {lo w i : ℕ} {p : ℕ} {ps : List ℕ} (hm : p ∈ ps)
    (h : (crossing lo w p).testBit i = true) (seed : ℕ) :
    (ps.foldl (fun x p => x ||| crossing lo w p) seed).testBit i = true := by
  have grow (s : ℕ) (xs : List ℕ) (hs : s.testBit i = true) :
      (xs.foldl (fun x p => x ||| crossing lo w p) s).testBit i = true := by
    induction xs generalizing s with
    | nil => exact hs
    | cons a xs ih => exact ih _ (by simp [Nat.testBit_or, hs])
  induction ps generalizing seed with
  | nil => simp at hm
  | cons a ps ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact grow (seed ||| crossing lo w p) ps (by simp [Nat.testBit_or, h])
    · exact ih hm _

private theorem sieve_sound {lo w i : ℕ} {ps : List ℕ}
    (hlo : lo%2 = 1) (hmin : 3 ≤ lo) (htop : lo+2*w ≤ 90000002)
    (hc : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 9487 → p^2 < lo+2*w → p ∈ ps)
    (hbit : (sieveBits lo w ps).testBit i = true) : i<w ∧ (lo+2*i).Prime := by
  have hi : i<w := by
    rw [sieveBits, Nat.testBit_and, lowBits_bit] at hbit
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hbit).1
  refine ⟨hi, ?_⟩
  by_contra hn
  let n := lo+2*i
  let p := n.minFac
  have hnd : p ∣ n := Nat.minFac_dvd n
  have hpos : 0<n := by dsimp [n]; omega
  have hp : p.Prime := Nat.minFac_prime (by dsimp [n]; omega)
  have hp2 := hp.two_le
  have hpn : p ≠ 2 := by
    intro H
    rw [H] at hnd
    exact (show ¬ 2 ∣ n by dsimp [n]; omega) hnd
  have hodd : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hpn)
  have hsq : p^2 ≤ n := Nat.minFac_sq_le_self hpos hn
  have hnt : n ≤ 90000000 := by dsimp [n]; omega
  have hB : p ≤ 9487 := by
    by_contra! h
    have H := Nat.pow_le_pow_left (show 9488 ≤ p by omega) 2
    norm_num at H
    omega
  have hsq' : p^2 < lo+2*w := hsq.trans_lt (by dsimp [n]; omega)
  have H := struck (hc p hp (by omega) hB hsq') (crossing_bit hp.pos hodd hi hnd) 0
  rw [sieveBits, Nat.testBit_and, Nat.testBit_xor, lowBits_bit, H] at hbit
  simp [hi] at hbit

private def digit (x h i : ℕ) : ℕ := (x / 2^(h*i)) % 2^h

private theorem digit_lt (x h i : ℕ) : digit x h i < 2^h := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem digit_bit (x h i j : ℕ) : (digit x h i).testBit j =
    (decide (j<h) && x.testBit (j+h*i)) := by
  simp [digit, Nat.testBit_div_two_pow]

private theorem digit_and (x y h i : ℕ) : digit (x &&& y) h i = digit x h i &&& digit y h i := by
  simp [digit, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem digit_repeat {h c i : ℕ} (hh : 0 < h) (hi : i<c) :
    digit (repeatMask ((2*h)*c) (2*h) (lowBits h)) (2*h) i = lowBits h := by
  have hw : lowBits h < 2^(2*h) := by
    have H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h≤2*h by omega)
    rw [lowBits_eq]
    have hp := Nat.two_pow_pos h
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, lowBits_bit]
  by_cases hj : j < 2*h
  · have hb : j+(2*h)*i < (2*h)*c := by
      have H := Nat.mul_le_mul_left (2*h) (show i+1≤c by omega)
      rw [Nat.mul_succ] at H
      omega
    rw [repeatMask_bit (by omega) hw hb]
    simp [hj, Nat.add_mod, Nat.mod_eq_of_lt hj, lowBits_bit]
  · simp [hj, show ¬ j<h by omega]

private theorem digit_add {x y h c : ℕ}
    (hn : ∀ i<c, digit x h i + digit y h i < 2^h) (i : ℕ) (hi : i<c) :
    digit (x+y) h i = digit x h i + digit y h i := by
  have hd : ∀ j ≤ c, (x+y)/2^(h*j) = x/2^(h*j) + y/2^(h*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j<c := by omega
      simp only [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      rw [ih (by omega), Nat.add_div (Nat.two_pow_pos h)]
      have H := hn j hj'
      simp only [digit] at H
      simp [Nat.not_le.mpr H]
  simp only [digit]
  rw [hd i hi.le, Nat.add_mod]
  exact Nat.mod_eq_of_lt (hn i hi)

private def stepMask (h c : ℕ) : ℕ := repeatMask ((2*h)*c) (2*h) (lowBits h)

private def step (h c x : ℕ) : ℕ :=
  let m := stepMask h c
  (x &&& m) + ((x >>> h) &&& m)

private theorem digit_step_low {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit (x &&& stepMask h c) (2*h) i = digit x h (2*i) := by
  rw [digit_and, stepMask, digit_repeat hh hi]
  simp only [digit, lowBits_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2*h)*i = h*(2*i) by ring]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : h≤2*h))

private theorem digit_step_high {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit ((x >>> h) &&& stepMask h c) (2*h) i = digit x h (2*i+1) := by
  rw [digit_step_low hh hi]
  simp only [digit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show h+h*(2*i) = h*(2*i+1) by ring]

private theorem digit_step {h c x i : ℕ} (hh : 0<h) (hi : i<c)
    (hc : ∀ j<c, digit x h (2*j) + digit x h (2*j+1) < 2^(2*h)) :
    digit (step h c x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
  unfold step
  rw [digit_add _ i hi, digit_step_low hh hi, digit_step_high hh hi]
  intro j hj
  rw [digit_step_high hh hj, digit_step_low hh hj]
  exact hc j hj

private def sumDigits (h c x : ℕ) : ℕ := ∑ j ∈ Finset.range c, digit x h j

private theorem pairSum (f : ℕ → ℕ) (c : ℕ) :
    ∑ j ∈ Finset.range (2*c), f j = ∑ j ∈ Finset.range c, (f (2*j) + f (2*j+1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2*(c+1) = 2*c+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private def foldUp (h : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => digit x h 0
  | k+1 => foldUp (2*h) (step h (2^k) x) k

private theorem foldUp_sound (k h x : ℕ) (hh : 0<h)
    (hb : ∀ i<2^k, digit x h i ≤ h) : foldUp h x k = sumDigits h (2^k) x := by
  induction k generalizing h x with
  | zero => simp [foldUp, sumDigits]
  | succ k ih =>
    have stepEq (i : ℕ) (hi : i<2^k) :
        digit (step h (2^k) x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
      apply digit_step hh hi
      intro j hj
      have a := hb (2*j) (by rw [pow_succ]; omega)
      have b := hb (2*j+1) (by rw [pow_succ]; omega)
      have H := Nat.lt_two_pow_self (n := 2*h)
      omega
    have hb' (i : ℕ) (hi : i<2^k) : digit (step h (2^k) x) (2*h) i ≤ 2*h := by
      rw [stepEq i hi]
      have a := hb (2*i) (by rw [pow_succ]; omega)
      have b := hb (2*i+1) (by rw [pow_succ]; omega)
      omega
    rw [foldUp, ih _ _ (by omega) hb']
    unfold sumDigits
    rw [pow_succ', pairSum]
    exact Finset.sum_congr rfl fun i hi => stepEq i (Finset.mem_range.mp hi)

private def pop (k x : ℕ) : ℕ := foldUp 1 x k

private theorem pop_sound (k x : ℕ) :
    pop k x = ((Finset.range (2^k)).filter (fun i => x.testBit i = true)).card := by
  rw [pop, foldUp_sound _ _ _ (by decide) (fun i _ => by have H := digit_lt x 1 i; simp at H; omega)]
  unfold sumDigits
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [digit, one_mul, pow_one]
  by_cases H : x.testBit i = true
  · simp [Nat.testBit_eq_decide_div_mod_eq] at H
    simp [H, show x.testBit i = true by simpa [Nat.testBit_eq_decide_div_mod_eq] using H]
  · have hh : x / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh' : x / 2^i % 2 ≠ 1 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using H
    simp [H, show x / 2^i % 2 = 0 by omega]

private theorem block_add {lo w k base : ℕ} {ps : List ℕ}
    (hlo : lo%2 = 1) (hmin : 3≤lo) (hw : 0<w) (htop : lo+2*w≤90000002)
    (hc : ∀ p : ℕ, p.Prime → 3≤p → p≤9487 → p^2 < lo+2*w → p∈ps)
    (hb : base ≤ Nat.primeCounting (lo-1)) :
    base + pop k (sieveBits lo w ps) ≤ Nat.primeCounting (lo+2*w-2) := by
  let S := (Finset.range (2^k)).filter (fun i => (sieveBits lo w ps).testBit i = true)
  let f : ℕ ↪ ℕ := ⟨fun i => lo+2*i, by intro a b h; change lo+2*a=lo+2*b at h; omega⟩
  let T := S.map f
  let P := Nat.primesLE (lo-1)
  have tgood (p : ℕ) (hp : p∈T) : lo ≤ p ∧ p ≤ lo+2*w-2 ∧ p.Prime := by
    obtain ⟨i, hi, hfp⟩ := Finset.mem_map.mp hp
    have g := sieve_sound hlo hmin htop hc (Finset.mem_filter.mp hi).2
    change lo+2*i=p at hfp
    exact ⟨by omega, by omega, hfp ▸ g.2⟩
  have hd : Disjoint P T := Finset.disjoint_left.mpr (fun x hx hm => by
    have a := (Nat.mem_primesLE.mp hx).1
    have b := (tgood x hm).1
    omega)
  have hsub : P ∪ T ⊆ Nat.primesLE (lo+2*w-2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have h := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega, h.2⟩
    · exact Nat.mem_primesLE.mpr (tgood p hp).2
  have H := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at H
  have HT : T.card = S.card := Finset.card_map f
  have HP : P.card = Nat.primeCounting (lo-1) := Nat.primesLE_card_eq_primeCounting _
  rw [HT, HP, Nat.primesLE_card_eq_primeCounting] at H
  rw [pop_sound]
  exact (Nat.add_le_add_right hb S.card).trans H


private def lowerQ (k n : ℕ) : ℚ :=
  let d : ℚ := (2 : ℚ)^k
  let z := ((n : ℚ) - d) / ((n : ℚ) + d)
  (k : ℚ) * (69314718 / 100000000) +
    2 * ∑ i ∈ Finset.range 8, z^(2*i+1) / (2*i+1 : ℕ)

private theorem log2_lower : (69314718 / 100000000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 11
  have hz : (1 + (1/3 : ℝ)) / (1 - 1/3) = 2 := by norm_num
  rw [hz] at h
  have hq : (69314718 / 100000000 : ℝ) ≤
      2 * ∑ i ∈ Finset.range 11, (1/3 : ℝ)^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem lowerQ_sound {k n : ℕ} (hn : 2^k ≤ n) :
    (lowerQ k n : ℝ) ≤ Real.log n := by
  have hd : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have hn' : (2 : ℝ)^k ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := hd.trans_le hn'
  let d := (2 : ℝ)^k
  let z := ((n : ℝ)-d)/((n : ℝ)+d)
  have hs : (0 : ℝ) < (n : ℝ) + d := add_pos hp hd
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hn') hs.le
  have hz1 : z < 1 := (div_lt_one hs).2 (by dsimp [d]; linarith)
  have hratio : (1+z)/(1-z) = (n : ℝ)/d := by
    dsimp [z]
    field_simp [hs.ne', hd.ne']
    ring
  have ht := Real.sum_range_le_log_div hz0 hz1 8
  rw [hratio, Real.log_div hp.ne' hd.ne', Real.log_pow] at ht
  have hk := mul_le_mul_of_nonneg_left log2_lower (show 0 ≤ (k : ℝ) by positivity)
  have he : (lowerQ k n : ℝ) = (k : ℝ) * (69314718 / 100000000) +
      2 * ∑ i ∈ Finset.range 8, z^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ) := by
    dsimp [lowerQ, z, d]
    push_cast
    rfl
  rw [he]
  push_cast
  linarith only [ht, hk]

private theorem interval_sound {lo hi k l q n : ℕ}
    (hlo : 17 ≤ lo) (hk : 2^k ≤ lo) (hl : (l : ℚ) / 100000000 ≤ lowerQ k lo)
    (hq : q ≤ Nat.primeCounting lo) (hcut : (hi-1)*100000000 ≤ q*l)
    (hnlo : lo ≤ n) (hnhi : n < hi) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) := by
  have hl' : (l : ℝ)/100000000 ≤ (lowerQ k lo : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).2 hl)
  have hlog : (l : ℝ)/100000000 ≤ Real.log n :=
    hl'.trans ((lowerQ_sound hk).trans (Real.log_le_log (by positivity) (by exact_mod_cast hnlo)))
  have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hncut : n * 100000000 ≤ q*l := (Nat.mul_le_mul_right _ (show n ≤ hi-1 by omega)).trans hcut
  have hscaled : (n : ℝ) ≤ (q : ℝ)*((l : ℝ)/100000000) := by
    have hh : (n : ℝ)*100000000 ≤ (q : ℝ)*l := by exact_mod_cast hncut
    linarith only [hh]
  have hmono : (q : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    exact_mod_cast hq.trans (Nat.monotone_primeCounting hnlo)
  apply (div_le_iff₀ hp).2
  exact hscaled.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (mul_le_mul_of_nonneg_right hmono hp.le))

private def Scan (lo : ℕ) (ds : List ℕ) : List ℕ :=
  match ds with
  | [] => []
  | d :: rest => if d=0 then lo :: Scan (lo+2) rest else Scan (lo+2) rest

private def Divisors (lo : ℕ) (ds : List ℕ) : Bool :=
  match ds with
  | [] => true
  | d :: rest => ((d==0) || decide (1<d ∧ d<lo ∧ lo%d=0)) && Divisors (lo+2) rest

private theorem scan_sound {lo : ℕ} {ds : List ℕ} (H : Divisors lo ds) (i : ℕ)
    (hi : i<ds.length) (hp : (lo+2*i).Prime) : lo+2*i∈Scan lo ds := by
  induction ds generalizing lo i with
  | nil => simp at hi
  | cons d ds ih =>
    have h := Bool.and_eq_true_iff.mp H
    cases i with
    | zero =>
      simp only [Nat.mul_zero, add_zero] at hp ⊢
      have hz : d=0 := by
        by_contra hn
        simp [hn] at h
        have hd : d ∣ lo := Nat.dvd_of_mod_eq_zero h.1.2.2
        rcases (Nat.dvd_prime hp).1 hd with he | he <;> omega
      simp [Scan, hz]
    | succ i =>
      have he : lo+2*(i+1) = lo+2+2*i := by omega
      have hm := ih h.2 i (by simp at hi; omega) (he ▸ hp)
      rw [he]
      by_cases hz : d=0 <;> simp [Scan, hz, hm]

private def SieveRows := List (ℕ × List ℕ)

private def covers (x y : ℕ) (xs : SieveRows) : Bool :=
  match xs with
  | [] => x==y
  | (lo,ds) :: rest => (x==lo) && Divisors x ds && covers (x+2*ds.length) y rest

private theorem covers_sound {x y : ℕ} {xs : SieveRows} (H : covers x y xs)
    {p : ℕ} (hp : p.Prime) (hx : x≤p) (hy : p<y) (he : p%2=x%2) :
    p∈xs.flatMap (fun x => Scan x.1 x.2) := by
  induction xs generalizing x with
  | nil => simp [covers] at H; omega
  | cons row rest ih =>
    obtain ⟨lo, ds⟩ := row
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at H
    obtain ⟨⟨rfl, hd⟩, hr⟩ := H
    by_cases h : p<x+2*ds.length
    · have hpos : x+2*((p-x)/2)=p := by omega
      apply List.mem_flatMap.mpr
      refine ⟨(x,ds), List.mem_cons_self, ?_⟩
      change p∈Scan x ds
      rw [← hpos]
      exact scan_sound hd ((p-x)/2) (by omega) (hpos.symm ▸ hp)
    · have hm := ih hr (by omega) (by omega)
      exact List.mem_flatMap.mpr (by
        obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hm
        exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩)

private def upto (xs : List ℕ) (b : ℕ) : List ℕ := xs.filter (fun p => decide (p≤b))

private theorem upto_cover {lo w b : ℕ} {ps : List ℕ}
    (hc : ∀ p : ℕ, p.Prime → 3≤p → p≤9487 → p∈ps)
    (hb : lo+2*w ≤ (b+1)^2) :
    ∀ p : ℕ, p.Prime → 3≤p → p≤9487 → p^2 < lo+2*w → p∈upto ps b := by
  intro p hp h3 hB hsq
  apply List.mem_filter.mpr
  refine ⟨hc p hp h3 hB, decide_eq_true ?_⟩
  by_contra! h
  exact (hsq.trans_le hb).not_ge (Nat.pow_le_pow_left (by omega : b+1≤p) 2)

private def ps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479]
private def divRows : SieveRows := [
  (3, [0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 7, 0, 3, 0, 13, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 13, 0, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 11, 3, 0]),
  (259, [7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 0, 0, 3, 0, 11, 3, 17, 5, 3, 7, 0, 3, 5, 0, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 0, 3, 7, 0, 3, 13, 0, 3, 0, 5, 3, 0, 17, 3, 5, 0, 3, 0, 13, 3, 11, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 19, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 11, 5, 3, 0, 13, 3, 5, 0, 3, 0, 17, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3]),
  (515, [5, 11, 3, 0, 0, 3, 17, 23, 3, 13, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 0, 13, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 11, 3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 0, 0, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 23, 3, 11, 0, 3, 0, 7, 3, 0, 5, 3, 13, 0, 3, 5, 17, 3, 0, 19, 3, 7, 0, 3, 23, 5, 3, 0, 7, 3, 5, 0, 3, 17, 0, 3, 11, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 13, 0]),
  (771, [3, 0, 5, 3, 19, 11, 3, 5, 0, 3, 7, 13, 3, 0, 17, 3, 11, 5, 3, 0, 0, 3, 5, 19, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 29, 3, 5, 7, 3, 23, 0, 3, 0, 0, 3, 0, 5, 3, 11, 13, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 0, 11, 3, 7, 0, 3, 13, 5, 3, 0, 7, 3, 5, 0, 3, 0, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31, 3, 5, 0, 3, 0, 7, 3, 0, 11, 3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 7, 17, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5]),
  (1027, [13, 3, 0, 0, 3, 17, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 19, 0, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31, 3, 0, 0, 3, 13, 19, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 0, 3, 5, 17, 3, 7, 0, 3, 0, 23, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0, 13, 3, 5, 7, 3, 31, 19, 3, 0, 0, 3]),
  (1283, [0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 0, 29, 3, 0, 37, 3, 0, 5, 3, 7, 0, 3, 5, 19, 3, 13, 7, 3, 11, 0, 3, 23, 5, 3, 0, 17, 3, 5, 13, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 31, 0, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 11, 3, 0, 17, 3, 37, 7, 3, 0, 5, 3, 11, 0, 3, 5, 29]),
  (1539, [3, 23, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0, 3, 0, 5, 3, 7, 37, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 23, 3, 0, 11, 3, 31, 5, 3, 17, 13, 3, 5, 0, 3, 11, 0, 3, 0, 0, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 0, 3, 0, 0, 3, 13, 5, 3, 0, 29, 3, 5, 17, 3, 0, 0, 3, 11, 7, 3, 0, 5, 3, 37, 0, 3, 5, 0, 3, 17, 0, 3, 7, 0, 3, 41, 5, 3, 29, 7, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 11]),
  (1795, [5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 17, 3, 0, 5, 3, 31, 0, 3, 5, 11, 3, 7, 19, 3, 0, 43, 3, 17, 5, 3, 11, 0, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 31, 3, 5, 7, 3, 0, 11, 3, 0, 23, 3, 0, 5, 3, 19, 17, 3, 5, 41, 3, 0, 0, 3, 13, 7, 3, 29, 5, 3, 0, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 11, 0, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 43, 7, 3, 0, 0, 3, 19, 5, 3, 0, 13, 3, 5, 23, 3]),
  (2051, [7, 0, 3, 11, 29, 3, 0, 5, 3, 0, 19, 3, 5, 31, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 29, 13, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 19, 7, 3, 0, 5, 3, 17, 0, 3, 5, 11, 3, 13, 41, 3, 7, 0, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 0, 3, 0, 47, 3, 0, 5, 3, 7, 0, 3, 5, 17, 3, 23, 7, 3, 0, 0, 3, 0, 5, 3, 13, 0, 3, 5, 37, 3, 7, 31, 3, 0, 0, 3, 0, 5, 3, 43, 0, 3, 5, 0, 3, 29, 0, 3, 0, 11, 3, 7, 5]),
  (2307, [3, 0, 0, 3, 5, 7, 3, 11, 23, 3, 13, 17, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 17, 5, 3, 23, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 29, 3, 0, 19, 3, 0, 41, 3, 0, 5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 0, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 3, 7, 0, 3, 0, 37, 3, 13, 5, 3, 19, 47, 3, 5, 11, 3, 41, 0, 3, 23, 13, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 0, 17, 3, 43, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 13]),
  (2563, [11, 3, 17, 7, 3, 31, 5, 3, 0, 29, 3, 5, 13, 3, 0, 0, 3, 7, 23, 3, 19, 5, 3, 0, 7, 3, 5, 0, 3, 0, 43, 3, 37, 11, 3, 0, 5, 3, 7, 19, 3, 5, 0, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 17, 0, 3, 5, 0, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 37, 3, 5, 0, 3, 0, 0, 3, 11, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 13, 3, 41, 0, 3, 0, 5, 3, 31, 11, 3, 5, 0, 3, 17, 47, 3, 0, 7, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 53, 3, 29, 5, 3]),
  (2819, [0, 7, 3, 5, 11, 3, 19, 0, 3, 0, 17, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 47, 19, 3, 13, 5, 3, 0, 43, 3, 5, 0, 3, 7, 11, 3, 0, 13, 3, 0, 5, 3, 0, 41, 3, 5, 0, 3, 23, 37, 3, 0, 29, 3, 7, 5, 3, 0, 17, 3, 5, 7, 3, 13, 0, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 11, 19, 3, 29, 7, 3, 41, 5, 3, 0, 0, 3, 5, 31, 3, 0, 23, 3, 7, 0, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 0, 17, 3, 11, 0, 3, 43, 5, 3, 7, 0, 3, 5, 0, 3, 37, 7]),
  (3075, [3, 17, 0, 3, 0, 5, 3, 0, 11, 3, 5, 19, 3, 7, 29, 3, 13, 0, 3, 11, 5, 3, 0, 0, 3, 5, 53, 3, 31, 13, 3, 0, 43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29, 0, 3, 0, 0, 3, 19, 5, 3, 11, 0, 3, 5, 0, 3, 0, 31, 3, 23, 7, 3, 0, 5, 3, 0, 13, 3, 5, 0, 3, 0, 11, 3, 7, 0, 3, 53, 5, 3, 41, 7, 3, 5, 17, 3, 0, 0, 3, 0, 0, 3, 13, 5, 3, 7, 0, 3, 5, 29, 3, 17, 7, 3, 19, 11, 3, 37, 5, 3, 0, 0, 3, 5, 0, 3, 7, 0, 3, 31, 0, 3, 0, 5, 3, 0]),
  (3331, [0, 3, 5, 47, 3, 13, 0, 3, 0, 17, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 31, 3, 17, 5, 3, 0, 0, 3, 5, 43, 3, 19, 41, 3, 0, 7, 3, 0, 5, 3, 13, 11, 3, 5, 23, 3, 47, 0, 3, 7, 19, 3, 11, 5, 3, 0, 7, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 23, 5, 3, 7, 59, 3, 5, 11, 3, 0, 7, 3, 13, 0, 3, 31, 5, 3, 11, 0, 3, 5, 0, 3, 7, 13, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 53, 11, 3, 0, 0, 3, 7, 5, 3, 43, 0, 3, 5, 7, 3, 0, 0, 3]),
  (3587, [17, 37, 3, 0, 5, 3, 59, 13, 3, 5, 0, 3, 23, 0, 3, 0, 7, 3, 0, 5, 3, 19, 0, 3, 5, 0, 3, 11, 0, 3, 7, 41, 3, 13, 5, 3, 0, 7, 3, 5, 19, 3, 0, 0, 3, 0, 13, 3, 29, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 11, 0, 3, 47, 5, 3, 0, 61, 3, 5, 0, 3, 7, 0, 3, 37, 0, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3, 0, 53, 3, 0, 0, 3, 7, 5, 3, 0, 19, 3, 5, 7, 3, 17, 0, 3, 0, 29, 3, 0, 5, 3, 13, 37, 3, 5, 11, 3, 0, 0, 3, 43, 7, 3, 0, 5, 3, 11, 23]),
  (3843, [3, 5, 0, 3, 0, 0, 3, 7, 17, 3, 0, 5, 3, 53, 7, 3, 5, 0, 3, 0, 11, 3, 13, 0, 3, 17, 5, 3, 7, 47, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 31, 3, 7, 0, 3, 0, 11, 3, 59, 5, 3, 37, 17, 3, 5, 0, 3, 11, 29, 3, 41, 23, 3, 7, 5, 3, 0, 13, 3, 5, 7, 3, 0, 0, 3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 29, 37, 3, 11, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3, 31, 17, 3, 7, 13, 3, 0, 5, 3, 0, 7, 3, 5, 61, 3, 0, 0, 3, 17]),
  (4099, [0, 3, 11, 5, 3, 7, 0, 3, 5, 23, 3, 13, 7, 3, 0, 0, 3, 0, 5, 3, 0, 41, 3, 5, 11, 3, 7, 0, 3, 0, 0, 3, 23, 5, 3, 11, 43, 3, 5, 0, 3, 37, 47, 3, 53, 59, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 11, 3, 0, 0, 3, 41, 5, 3, 0, 0, 3, 5, 19, 3, 0, 0, 3, 31, 7, 3, 0, 5, 3, 0, 0, 3, 5, 17, 3, 0, 0, 3, 7, 11, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 11, 13, 3, 59, 31, 3, 19, 5, 3, 7, 29, 3, 5, 0, 3, 61, 7, 3, 0, 0, 3, 43, 5, 3, 0, 19, 3]),
  (4355, [5, 0, 3, 7, 0, 3, 11, 17, 3, 0, 5, 3, 29, 13, 3, 5, 41, 3, 0, 23, 3, 0, 53, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 19, 43, 3, 11, 5, 3, 23, 0, 3, 5, 0, 3, 0, 61, 3, 0, 7, 3, 0, 5, 3, 41, 17, 3, 5, 11, 3, 0, 0, 3, 7, 67, 3, 0, 5, 3, 11, 7, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 0, 5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 0, 0, 3, 29, 5, 3, 47, 0, 3, 5, 0, 3, 7, 17, 3, 23, 19, 3, 0, 5, 3, 13, 0, 3, 5, 0, 3, 43, 0, 3, 17, 11]),
  (4611, [3, 7, 5, 3, 31, 0, 3, 5, 7, 3, 11, 41, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 59, 0, 3, 13, 7, 3, 0, 5, 3, 0, 31, 3, 5, 43, 3, 0, 13, 3, 7, 37, 3, 0, 5, 3, 17, 7, 3, 5, 53, 3, 0, 0, 3, 29, 0, 3, 0, 5, 3, 7, 11, 3, 5, 47, 3, 0, 7, 3, 67, 0, 3, 11, 5, 3, 19, 13, 3, 5, 17, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 17, 0, 3, 0, 61, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 47, 29, 3, 37, 13, 3, 23, 5, 3, 43, 0, 3, 5]),
  (4867, [31, 3, 0, 11, 3, 0, 7, 3, 19, 5, 3, 0, 67, 3, 5, 59, 3, 13, 0, 3, 7, 0, 3, 17, 5, 3, 0, 7, 3, 5, 13, 3, 0, 0, 3, 0, 11, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 13, 17, 3, 5, 0, 3, 7, 0, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5, 29, 3, 0, 0, 3, 11, 47, 3, 7, 5, 3, 0, 71, 3, 5, 7, 3, 0, 31, 3, 13, 0, 3, 61, 5, 3, 37, 11, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 19, 0, 3, 7, 0, 3]),
  (5123, [47, 5, 3, 23, 7, 3, 5, 11, 3, 53, 37, 3, 0, 19, 3, 0, 5, 3, 7, 13, 3, 5, 0, 3, 0, 7, 3, 31, 0, 3, 71, 5, 3, 0, 29, 3, 5, 0, 3, 7, 11, 3, 41, 0, 3, 13, 5, 3, 17, 23, 3, 5, 0, 3, 0, 0, 3, 0, 13, 3, 7, 5, 3, 29, 59, 3, 5, 7, 3, 0, 19, 3, 23, 11, 3, 0, 5, 3, 0, 0, 3, 5, 17, 3, 11, 67, 3, 0, 7, 3, 0, 5, 3, 0, 47, 3, 5, 13, 3, 17, 0, 3, 7, 73, 3, 0, 5, 3, 19, 7, 3, 5, 0, 3, 0, 53, 3, 11, 23, 3, 31, 5, 3, 7, 41, 3, 5, 19]),
  (5379, [3, 0, 7, 3, 0, 17, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 7, 0, 3, 0, 0, 3, 11, 5, 3, 61, 0, 3, 5, 0, 3, 0, 0, 3, 13, 0, 3, 7, 5, 3, 53, 43, 3, 5, 7, 3, 0, 13, 3, 0, 0, 3, 0, 5, 3, 11, 17, 3, 5, 23, 3, 0, 0, 3, 0, 7, 3, 37, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 7, 29, 3, 23, 5, 3, 31, 7, 3, 5, 0, 3, 67, 0, 3, 19, 0, 3, 0, 5, 3, 7, 0, 3, 5, 37, 3, 0, 7, 3, 29, 11, 3, 13, 5, 3, 71, 31, 3, 5, 41, 3, 7, 0, 3, 17, 13, 3, 43]),
  (5635, [5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 53, 3, 5, 7, 3, 13, 0, 3, 11, 0, 3, 0, 5, 3, 41, 0, 3, 5, 13, 3, 0, 29, 3, 0, 7, 3, 59, 5, 3, 17, 11, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 11, 5, 3, 13, 7, 3, 5, 73, 3, 29, 23, 3, 53, 0, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 37, 3, 0, 5, 3, 11, 0, 3, 5, 0, 3, 7, 19, 3, 13, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3]),
  (5891, [43, 71, 3, 0, 17, 3, 0, 5, 3, 19, 23, 3, 5, 61, 3, 31, 0, 3, 0, 7, 3, 17, 5, 3, 0, 13, 3, 5, 19, 3, 11, 0, 3, 7, 59, 3, 67, 5, 3, 47, 7, 3, 5, 43, 3, 0, 31, 3, 0, 53, 3, 13, 5, 3, 7, 17, 3, 5, 0, 3, 0, 7, 3, 11, 13, 3, 19, 5, 3, 0, 37, 3, 5, 0, 3, 7, 0, 3, 0, 23, 3, 0, 5, 3, 73, 11, 3, 5, 0, 3, 13, 0, 3, 59, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 17, 3, 31, 41, 3, 0, 5, 3, 29, 0, 3, 5, 11, 3, 0, 0, 3, 17, 7, 3, 0, 5]),
  (6147, [3, 11, 0, 3, 5, 47, 3, 61, 0, 3, 7, 31, 3, 0, 5, 3, 37, 7, 3, 5, 23, 3, 41, 11, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 13, 0, 3, 23, 5, 3, 17, 79, 3, 5, 0, 3, 7, 13, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 11, 61, 3, 0, 19, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 59, 3, 0, 71, 3, 0, 5, 3, 0, 13, 3, 5, 0, 3, 17, 0, 3, 11, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 23, 0, 3, 7, 0, 3, 13, 5, 3, 0, 7, 3, 5, 0, 3, 37]),
  (6403, [19, 3, 43, 13, 3, 11, 5, 3, 7, 0, 3, 5, 0, 3, 59, 7, 3, 41, 47, 3, 17, 5, 3, 0, 0, 3, 5, 11, 3, 7, 23, 3, 29, 0, 3, 0, 5, 3, 11, 0, 3, 5, 13, 3, 0, 43, 3, 73, 67, 3, 7, 5, 3, 23, 17, 3, 5, 7, 3, 0, 11, 3, 61, 0, 3, 47, 5, 3, 13, 31, 3, 5, 0, 3, 0, 0, 3, 79, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 29, 3, 7, 11, 3, 19, 5, 3, 0, 7, 3, 5, 0, 3, 11, 17, 3, 13, 0, 3, 37, 5, 3, 7, 19, 3, 5, 0, 3, 29, 7, 3, 17, 61, 3, 0, 5, 3]),
  (6659, [0, 0, 3, 5, 59, 3, 7, 0, 3, 11, 0, 3, 41, 5, 3, 0, 0, 3, 5, 37, 3, 0, 0, 3, 19, 0, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 53, 0, 3, 0, 23, 3, 11, 5, 3, 17, 43, 3, 5, 29, 3, 0, 0, 3, 67, 7, 3, 13, 5, 3, 0, 0, 3, 5, 11, 3, 0, 0, 3, 7, 13, 3, 0, 5, 3, 11, 7, 3, 5, 17, 3, 19, 0, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 41, 3, 13, 7, 3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 7, 0, 3, 71, 83, 3, 61, 5, 3, 0, 67, 3, 5, 0, 3, 0, 31]),
  (6915, [3, 0, 11, 3, 7, 5, 3, 13, 29, 3, 5, 7, 3, 11, 53, 3, 0, 0, 3, 17, 5, 3, 0, 0, 3, 5, 0, 3, 0, 19, 3, 0, 7, 3, 0, 5, 3, 29, 0, 3, 5, 0, 3, 0, 47, 3, 7, 43, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 79, 13, 3, 31, 0, 3, 0, 5, 3, 7, 11, 3, 5, 0, 3, 23, 7, 3, 37, 0, 3, 11, 5, 3, 0, 73, 3, 5, 19, 3, 7, 41, 3, 47, 31, 3, 0, 5, 3, 0, 13, 3, 5, 11, 3, 0, 17, 3, 0, 0, 3, 7, 5, 3, 11, 37, 3, 5, 7, 3, 0, 23, 3, 17, 0, 3, 13, 5, 3, 67]),
  (7171, [71, 3, 5, 0, 3, 43, 11, 3, 0, 7, 3, 0, 5, 3, 23, 19, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 31, 5, 3, 0, 7, 3, 5, 0, 3, 13, 0, 3, 0, 11, 3, 0, 5, 3, 7, 53, 3, 5, 13, 3, 11, 7, 3, 19, 29, 3, 0, 5, 3, 37, 23, 3, 5, 0, 3, 7, 67, 3, 0, 0, 3, 71, 5, 3, 13, 0, 3, 5, 17, 3, 0, 0, 3, 11, 41, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 17, 37, 3, 53, 0, 3, 73, 5, 3, 47, 11, 3, 5, 83, 3, 19, 0, 3, 13, 7, 3, 11, 5, 3, 31, 0, 3, 5, 0, 3, 41, 13, 3]),
  (7427, [7, 17, 3, 0, 5, 3, 43, 7, 3, 5, 11, 3, 0, 29, 3, 0, 0, 3, 17, 5, 3, 7, 31, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 59, 5, 3, 0, 13, 3, 5, 0, 3, 7, 11, 3, 0, 73, 3, 0, 5, 3, 0, 17, 3, 5, 0, 3, 0, 19, 3, 0, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 67, 0, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 71, 3, 11, 0, 3, 0, 7, 3, 23, 5, 3, 19, 0, 3, 5, 29, 3, 13, 17, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 13, 3, 47, 79, 3, 11, 0, 3, 0, 5, 3, 7, 0]),
  (7683, [3, 5, 0, 3, 0, 7, 3, 43, 0, 3, 0, 5, 3, 13, 11, 3, 5, 0, 3, 7, 0, 3, 0, 59, 3, 11, 5, 3, 71, 0, 3, 5, 61, 3, 23, 0, 3, 0, 0, 3, 7, 5, 3, 17, 19, 3, 5, 7, 3, 31, 43, 3, 13, 0, 3, 0, 5, 3, 11, 29, 3, 5, 37, 3, 73, 13, 3, 0, 7, 3, 0, 5, 3, 0, 41, 3, 5, 17, 3, 0, 11, 3, 7, 47, 3, 0, 5, 3, 29, 7, 3, 5, 0, 3, 17, 0, 3, 0, 0, 3, 0, 5, 3, 7, 13, 3, 5, 53, 3, 0, 7, 3, 0, 11, 3, 41, 5, 3, 0, 89, 3, 5, 0, 3, 7, 0, 3, 0]),
  (7939, [17, 3, 13, 5, 3, 0, 0, 3, 5, 73, 3, 19, 0, 3, 31, 13, 3, 7, 5, 3, 79, 23, 3, 5, 7, 3, 61, 0, 3, 11, 19, 3, 53, 5, 3, 0, 0, 3, 5, 0, 3, 13, 71, 3, 23, 7, 3, 29, 5, 3, 0, 11, 3, 5, 13, 3, 83, 0, 3, 7, 0, 3, 11, 5, 3, 0, 7, 3, 5, 41, 3, 0, 59, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 23, 3, 0, 5, 3, 11, 47, 3, 5, 79, 3, 7, 17, 3, 0, 29, 3, 31, 5, 3, 41, 0, 3, 5, 0, 3, 0, 11, 3, 13, 0, 3, 7, 5, 3, 19, 0, 3]),
  (8195, [5, 7, 3, 59, 13, 3, 29, 0, 3, 43, 5, 3, 0, 0, 3, 5, 19, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 73, 37, 3, 5, 23, 3, 11, 0, 3, 7, 0, 3, 0, 5, 3, 17, 7, 3, 5, 0, 3, 0, 0, 3, 0, 43, 3, 19, 5, 3, 7, 0, 3, 5, 0, 3, 53, 7, 3, 11, 0, 3, 13, 5, 3, 31, 19, 3, 5, 17, 3, 7, 0, 3, 61, 13, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 17, 83, 3, 0, 0, 3, 7, 5, 3, 37, 31, 3, 5, 7, 3, 13, 47, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 23, 0, 3, 0, 7]),
  (8451, [3, 79, 5, 3, 11, 0, 3, 5, 0, 3, 43, 37, 3, 7, 61, 3, 17, 5, 3, 13, 7, 3, 5, 29, 3, 0, 11, 3, 47, 67, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 0, 0, 3, 0, 5, 3, 83, 17, 3, 5, 43, 3, 7, 0, 3, 13, 11, 3, 0, 5, 3, 23, 0, 3, 5, 31, 3, 11, 13, 3, 0, 0, 3, 7, 5, 3, 0, 79, 3, 5, 7, 3, 37, 0, 3, 0, 0, 3, 89, 5, 3, 53, 0, 3, 5, 0, 3, 41, 17, 3, 11, 7, 3, 0, 5, 3, 0, 13, 3, 5, 0, 3, 0, 19, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5]),
  (8707, [0, 3, 31, 0, 3, 23, 0, 3, 11, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 0, 13, 3, 0, 5, 3, 19, 0, 3, 5, 11, 3, 7, 31, 3, 67, 0, 3, 0, 5, 3, 11, 59, 3, 5, 19, 3, 13, 0, 3, 0, 23, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 11, 3, 0, 0, 3, 37, 5, 3, 0, 53, 3, 5, 17, 3, 0, 0, 3, 0, 7, 3, 19, 5, 3, 13, 83, 3, 5, 0, 3, 17, 0, 3, 7, 11, 3, 29, 5, 3, 59, 7, 3, 5, 37, 3, 11, 0, 3, 79, 0, 3, 0, 5, 3, 7, 0, 3, 5, 23, 3, 0, 7, 3, 13, 17, 3]),
  (8963, [0, 5, 3, 0, 0, 3, 5, 47, 3, 7, 13, 3, 11, 89, 3, 17, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 71, 29, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 83, 0, 3, 11, 5, 3, 0, 13, 3, 5, 0, 3, 47, 43, 3, 29, 7, 3, 31, 5, 3, 61, 0, 3, 5, 11, 3, 19, 0, 3, 7, 0, 3, 13, 5, 3, 11, 7, 3, 5, 0, 3, 23, 0, 3, 0, 13, 3, 41, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 89, 53, 3, 0, 5, 3, 67, 0, 3, 5, 0, 3, 7, 29, 3, 17, 0, 3, 0, 5, 3, 0, 61, 3, 5, 13]),
  (9219, [3, 0, 23, 3, 0, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 19, 3, 0, 47, 3, 59, 5, 3, 13, 73, 3, 5, 0, 3, 0, 0, 3, 37, 7, 3, 0, 5, 3, 17, 71, 3, 5, 41, 3, 0, 67, 3, 7, 0, 3, 0, 5, 3, 19, 7, 3, 5, 0, 3, 0, 0, 3, 13, 0, 3, 47, 5, 3, 7, 11, 3, 5, 17, 3, 0, 7, 3, 0, 83, 3, 11, 5, 3, 41, 0, 3, 5, 0, 3, 7, 0, 3, 23, 97, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3, 0, 0, 3, 0, 17, 3, 0]),
  (9475, [5, 3, 0, 19, 3, 5, 53])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem divRowsOk : covers 3 9489 divRows := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem divRowsEq : divRows.flatMap (fun x => Scan x.1 x.2) = ps := by decide +kernel
private theorem ps_cover (p : ℕ) (hp : p.Prime) (h3 : 3≤p) (hB : p≤9487) : p∈ps := by
  rw [← divRowsEq]
  exact covers_sound divRowsOk hp h3 (by omega) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))

private theorem extend {p0 p1 lo w k b q z : ℕ}
    (hl : lo%2=1) (hm : 3≤lo) (hw : 0<w) (ht : lo+2*w≤90000002)
    (h0 : p0≤lo-1) (h1 : lo+2*w-2≤p1) (hb : lo+2*w≤(b+1)^2)
    (hp : q≤Nat.primeCounting p0) (hd : pop k (sieveBits lo w (upto ps b)) = z) :
    q+z≤Nat.primeCounting p1 := by
  have h := block_add hl hm hw ht (upto_cover ps_cover hb)
    (hp.trans (Nat.monotone_primeCounting h0)) (k := k)
  rw [hd] at h
  exact h.trans (Nat.monotone_primeCounting h1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank0 : 7 ≤ Nat.primeCounting 17 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound0 (n : ℕ) (h0 : 17≤n) (h1 : n<20) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 4) (l := 283321334) (by decide) (by decide)
    (by decide +kernel) rank0 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank1 : 8 ≤ Nat.primeCounting 20 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound1 (n : ℕ) (h0 : 20≤n) (h1 : n<24) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 4) (l := 299573227) (by decide) (by decide)
    (by decide +kernel) rank1 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank2 : 9 ≤ Nat.primeCounting 24 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound2 (n : ℕ) (h0 : 24≤n) (h1 : n<29) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 4) (l := 317805382) (by decide) (by decide)
    (by decide +kernel) rank2 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank3 : 10 ≤ Nat.primeCounting 29 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound3 (n : ℕ) (h0 : 29≤n) (h1 : n<34) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 4) (l := 336729582) (by decide) (by decide)
    (by decide +kernel) rank3 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank4 : 11 ≤ Nat.primeCounting 34 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound4 (n : ℕ) (h0 : 34≤n) (h1 : n<39) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 5) (l := 352636052) (by decide) (by decide)
    (by decide +kernel) rank4 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank5 : 12 ≤ Nat.primeCounting 39 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound5 (n : ℕ) (h0 : 39≤n) (h1 : n<44) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 5) (l := 366356164) (by decide) (by decide)
    (by decide +kernel) rank5 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank6 : 14 ≤ Nat.primeCounting 44 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound6 (n : ℕ) (h0 : 44≤n) (h1 : n<53) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 5) (l := 378418963) (by decide) (by decide)
    (by decide +kernel) rank6 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank7 : 16 ≤ Nat.primeCounting 53 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound7 (n : ℕ) (h0 : 53≤n) (h1 : n<64) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 5) (l := 397029191) (by decide) (by decide)
    (by decide +kernel) rank7 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank8 : 18 ≤ Nat.primeCounting 64 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound8 (n : ℕ) (h0 : 64≤n) (h1 : n<75) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 6) (l := 415888308) (by decide) (by decide)
    (by decide +kernel) rank8 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank9 : 21 ≤ Nat.primeCounting 75 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound9 (n : ℕ) (h0 : 75≤n) (h1 : n<91) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 6) (l := 431748811) (by decide) (by decide)
    (by decide +kernel) rank9 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rank10 : 24 ≤ Nat.primeCounting 91 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound10 (n : ℕ) (h0 : 91≤n) (h1 : n<109) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 6) (l := 451085950) (by decide) (by decide)
    (by decide +kernel) rank10 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta11 : pop 4 (sieveBits 93 9 (upto ps 10)) = 5 := by decide +kernel
private theorem rank11 : 29 ≤ Nat.primeCounting 109 :=
  extend (p0 := 91) (p1 := 109) (lo := 93) (w := 9) (k := 4) (b := 10) (q := 24) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank10 delta11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound11 (n : ℕ) (h0 : 109≤n) (h1 : n<137) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 6) (l := 469134787) (by decide) (by decide)
    (by decide +kernel) rank11 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta12 : pop 4 (sieveBits 111 14 (upto ps 11)) = 4 := by decide +kernel
private theorem rank12 : 33 ≤ Nat.primeCounting 137 :=
  extend (p0 := 109) (p1 := 137) (lo := 111) (w := 14) (k := 4) (b := 11) (q := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank11 delta12
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound12 (n : ℕ) (h0 : 137≤n) (h1 : n<163) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 7) (l := 491998092) (by decide) (by decide)
    (by decide +kernel) rank12 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta13 : pop 4 (sieveBits 139 13 (upto ps 12)) = 5 := by decide +kernel
private theorem rank13 : 38 ≤ Nat.primeCounting 163 :=
  extend (p0 := 137) (p1 := 163) (lo := 139) (w := 13) (k := 4) (b := 12) (q := 33) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank12 delta13
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound13 (n : ℕ) (h0 : 163≤n) (h1 : n<194) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 7) (l := 509375019) (by decide) (by decide)
    (by decide +kernel) rank13 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta14 : pop 4 (sieveBits 165 15 (upto ps 13)) = 6 := by decide +kernel
private theorem rank14 : 44 ≤ Nat.primeCounting 194 :=
  extend (p0 := 163) (p1 := 194) (lo := 165) (w := 15) (k := 4) (b := 13) (q := 38) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank13 delta14
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound14 (n : ℕ) (h0 : 194≤n) (h1 : n<232) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 7) (l := 526785815) (by decide) (by decide)
    (by decide +kernel) rank14 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta15 : pop 5 (sieveBits 195 19 (upto ps 15)) = 6 := by decide +kernel
private theorem rank15 : 50 ≤ Nat.primeCounting 232 :=
  extend (p0 := 194) (p1 := 232) (lo := 195) (w := 19) (k := 5) (b := 15) (q := 44) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank14 delta15
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound15 (n : ℕ) (h0 : 232≤n) (h1 : n<273) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 7) (l := 544673736) (by decide) (by decide)
    (by decide +kernel) rank15 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta16 : pop 5 (sieveBits 233 21 (upto ps 16)) = 8 := by decide +kernel
private theorem rank16 : 58 ≤ Nat.primeCounting 273 :=
  extend (p0 := 232) (p1 := 273) (lo := 233) (w := 21) (k := 5) (b := 16) (q := 50) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank15 delta16
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound16 (n : ℕ) (h0 : 273≤n) (h1 : n<326) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 8) (l := 560947179) (by decide) (by decide)
    (by decide +kernel) rank16 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta17 : pop 5 (sieveBits 275 26 (upto ps 18)) = 8 := by decide +kernel
private theorem rank17 : 66 ≤ Nat.primeCounting 326 :=
  extend (p0 := 273) (p1 := 326) (lo := 275) (w := 26) (k := 5) (b := 18) (q := 58) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank16 delta17
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound17 (n : ℕ) (h0 : 326≤n) (h1 : n<382) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 8) (l := 578689737) (by decide) (by decide)
    (by decide +kernel) rank17 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta18 : pop 5 (sieveBits 327 28 (upto ps 19)) = 9 := by decide +kernel
private theorem rank18 : 75 ≤ Nat.primeCounting 382 :=
  extend (p0 := 326) (p1 := 382) (lo := 327) (w := 28) (k := 5) (b := 19) (q := 66) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank17 delta18
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound18 (n : ℕ) (h0 : 382≤n) (h1 : n<446) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 8) (l := 594542060) (by decide) (by decide)
    (by decide +kernel) rank18 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta19 : pop 5 (sieveBits 383 32 (upto ps 21)) = 11 := by decide +kernel
private theorem rank19 : 86 ≤ Nat.primeCounting 446 :=
  extend (p0 := 382) (p1 := 446) (lo := 383) (w := 32) (k := 5) (b := 21) (q := 75) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank18 delta19
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound19 (n : ℕ) (h0 : 446≤n) (h1 : n<525) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 8) (l := 610031894) (by decide) (by decide)
    (by decide +kernel) rank19 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta20 : pop 6 (sieveBits 447 40 (upto ps 22)) = 13 := by decide +kernel
private theorem rank20 : 99 ≤ Nat.primeCounting 525 :=
  extend (p0 := 446) (p1 := 525) (lo := 447) (w := 40) (k := 6) (b := 22) (q := 86) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank19 delta20
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound20 (n : ℕ) (h0 : 525≤n) (h1 : n<621) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 9) (l := 626339825) (by decide) (by decide)
    (by decide +kernel) rank20 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta21 : pop 6 (sieveBits 527 48 (upto ps 24)) = 15 := by decide +kernel
private theorem rank21 : 114 ≤ Nat.primeCounting 621 :=
  extend (p0 := 525) (p1 := 621) (lo := 527) (w := 48) (k := 6) (b := 24) (q := 99) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank20 delta21
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound21 (n : ℕ) (h0 : 621≤n) (h1 : n<734) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 9) (l := 643133107) (by decide) (by decide)
    (by decide +kernel) rank21 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta22 : pop 6 (sieveBits 623 56 (upto ps 27)) = 16 := by decide +kernel
private theorem rank22 : 130 ≤ Nat.primeCounting 734 :=
  extend (p0 := 621) (p1 := 734) (lo := 623) (w := 56) (k := 6) (b := 27) (q := 114) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank21 delta22
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound22 (n : ℕ) (h0 : 734≤n) (h1 : n<858) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 9) (l := 659850902) (by decide) (by decide)
    (by decide +kernel) rank22 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta23 : pop 6 (sieveBits 735 62 (upto ps 29)) = 18 := by decide +kernel
private theorem rank23 : 148 ≤ Nat.primeCounting 858 :=
  extend (p0 := 734) (p1 := 858) (lo := 735) (w := 62) (k := 6) (b := 29) (q := 130) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank22 delta23
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound23 (n : ℕ) (h0 : 858≤n) (h1 : n<1000) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 9) (l := 675460409) (by decide) (by decide)
    (by decide +kernel) rank23 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta24 : pop 7 (sieveBits 859 71 (upto ps 31)) = 20 := by decide +kernel
private theorem rank24 : 168 ≤ Nat.primeCounting 1000 :=
  extend (p0 := 858) (p1 := 1000) (lo := 859) (w := 71) (k := 7) (b := 31) (q := 148) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank23 delta24
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound24 (n : ℕ) (h0 : 1000≤n) (h1 : n<1161) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 9) (l := 690775527) (by decide) (by decide)
    (by decide +kernel) rank24 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta25 : pop 7 (sieveBits 1001 81 (upto ps 34)) = 23 := by decide +kernel
private theorem rank25 : 191 ≤ Nat.primeCounting 1161 :=
  extend (p0 := 1000) (p1 := 1161) (lo := 1001) (w := 81) (k := 7) (b := 34) (q := 168) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank24 delta25
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound25 (n : ℕ) (h0 : 1161≤n) (h1 : n<1348) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 10) (l := 705703697) (by decide) (by decide)
    (by decide +kernel) rank25 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta26 : pop 7 (sieveBits 1163 93 (upto ps 36)) = 26 := by decide +kernel
private theorem rank26 : 217 ≤ Nat.primeCounting 1348 :=
  extend (p0 := 1161) (p1 := 1348) (lo := 1163) (w := 93) (k := 7) (b := 36) (q := 191) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank25 delta26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound26 (n : ℕ) (h0 : 1348≤n) (h1 : n<1564) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 10) (l := 720637728) (by decide) (by decide)
    (by decide +kernel) rank26 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta27 : pop 7 (sieveBits 1349 108 (upto ps 39)) = 29 := by decide +kernel
private theorem rank27 : 246 ≤ Nat.primeCounting 1564 :=
  extend (p0 := 1348) (p1 := 1564) (lo := 1349) (w := 108) (k := 7) (b := 39) (q := 217) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank26 delta27
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound27 (n : ℕ) (h0 : 1564≤n) (h1 : n<1810) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 10) (l := 735500191) (by decide) (by decide)
    (by decide +kernel) rank27 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta28 : pop 7 (sieveBits 1565 123 (upto ps 42)) = 33 := by decide +kernel
private theorem rank28 : 279 ≤ Nat.primeCounting 1810 :=
  extend (p0 := 1564) (p1 := 1810) (lo := 1565) (w := 123) (k := 7) (b := 42) (q := 246) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank27 delta28
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound28 (n : ℕ) (h0 : 1810≤n) (h1 : n<2093) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 10) (l := 750108211) (by decide) (by decide)
    (by decide +kernel) rank28 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta29 : pop 8 (sieveBits 1811 142 (upto ps 45)) = 37 := by decide +kernel
private theorem rank29 : 316 ≤ Nat.primeCounting 2093 :=
  extend (p0 := 1810) (p1 := 2093) (lo := 1811) (w := 142) (k := 8) (b := 45) (q := 279) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank28 delta29
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound29 (n : ℕ) (h0 : 2093≤n) (h1 : n<2417) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 11) (l := 764635371) (by decide) (by decide)
    (by decide +kernel) rank29 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta30 : pop 8 (sieveBits 2095 162 (upto ps 49)) = 43 := by decide +kernel
private theorem rank30 : 359 ≤ Nat.primeCounting 2417 :=
  extend (p0 := 2093) (p1 := 2417) (lo := 2095) (w := 162) (k := 8) (b := 49) (q := 316) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank29 delta30
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound30 (n : ℕ) (h0 : 2417≤n) (h1 : n<2797) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 11) (l := 779028237) (by decide) (by decide)
    (by decide +kernel) rank30 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta31 : pop 8 (sieveBits 2419 190 (upto ps 52)) = 48 := by decide +kernel
private theorem rank31 : 407 ≤ Nat.primeCounting 2797 :=
  extend (p0 := 2417) (p1 := 2797) (lo := 2419) (w := 190) (k := 8) (b := 52) (q := 359) (z := 48) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank30 delta31
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound31 (n : ℕ) (h0 : 2797≤n) (h1 : n<3231) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 11) (l := 793630268) (by decide) (by decide)
    (by decide +kernel) rank31 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta32 : pop 8 (sieveBits 2799 217 (upto ps 56)) = 50 := by decide +kernel
private theorem rank32 : 457 ≤ Nat.primeCounting 3231 :=
  extend (p0 := 2797) (p1 := 3231) (lo := 2799) (w := 217) (k := 8) (b := 56) (q := 407) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank31 delta32
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound32 (n : ℕ) (h0 : 3231≤n) (h1 : n<3693) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 11) (l := 808054695) (by decide) (by decide)
    (by decide +kernel) rank32 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta33 : pop 8 (sieveBits 3233 231 (upto ps 60)) = 58 := by decide +kernel
private theorem rank33 : 515 ≤ Nat.primeCounting 3693 :=
  extend (p0 := 3231) (p1 := 3693) (lo := 3233) (w := 231) (k := 8) (b := 60) (q := 457) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank32 delta33
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound33 (n : ℕ) (h0 : 3693≤n) (h1 : n<4231) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 11) (l := 821419440) (by decide) (by decide)
    (by decide +kernel) rank33 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta34 : pop 9 (sieveBits 3695 269 (upto ps 65)) = 65 := by decide +kernel
private theorem rank34 : 580 ≤ Nat.primeCounting 4231 :=
  extend (p0 := 3693) (p1 := 4231) (lo := 3695) (w := 269) (k := 9) (b := 65) (q := 515) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank33 delta34
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound34 (n : ℕ) (h0 : 4231≤n) (h1 : n<4844) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 835019364) (by decide) (by decide)
    (by decide +kernel) rank34 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta35 : pop 9 (sieveBits 4233 306 (upto ps 69)) = 70 := by decide +kernel
private theorem rank35 : 650 ≤ Nat.primeCounting 4844 :=
  extend (p0 := 4231) (p1 := 4844) (lo := 4233) (w := 306) (k := 9) (b := 69) (q := 580) (z := 70) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank34 delta35
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound35 (n : ℕ) (h0 : 4844≤n) (h1 : n<5516) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 848549609) (by decide) (by decide)
    (by decide +kernel) rank35 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta36 : pop 9 (sieveBits 4845 336 (upto ps 74)) = 78 := by decide +kernel
private theorem rank36 : 728 ≤ Nat.primeCounting 5516 :=
  extend (p0 := 4844) (p1 := 5516) (lo := 4845) (w := 336) (k := 9) (b := 74) (q := 650) (z := 78) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank35 delta36
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound36 (n : ℕ) (h0 : 5516≤n) (h1 : n<6273) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 861540823) (by decide) (by decide)
    (by decide +kernel) rank36 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta37 : pop 9 (sieveBits 5517 379 (upto ps 79)) = 88 := by decide +kernel
private theorem rank37 : 816 ≤ Nat.primeCounting 6273 :=
  extend (p0 := 5516) (p1 := 6273) (lo := 5517) (w := 379) (k := 9) (b := 79) (q := 728) (z := 88) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank36 delta37
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound37 (n : ℕ) (h0 : 6273≤n) (h1 : n<7136) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 874400998) (by decide) (by decide)
    (by decide +kernel) rank37 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta38 : pop 9 (sieveBits 6275 431 (upto ps 84)) = 98 := by decide +kernel
private theorem rank38 : 914 ≤ Nat.primeCounting 7136 :=
  extend (p0 := 6273) (p1 := 7136) (lo := 6275) (w := 431) (k := 9) (b := 84) (q := 816) (z := 98) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank37 delta38
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound38 (n : ℕ) (h0 : 7136≤n) (h1 : n<8110) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 887290766) (by decide) (by decide)
    (by decide +kernel) rank38 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta39 : pop 9 (sieveBits 7137 487 (upto ps 90)) = 105 := by decide +kernel
private theorem rank39 : 1019 ≤ Nat.primeCounting 8110 :=
  extend (p0 := 7136) (p1 := 8110) (lo := 7137) (w := 487) (k := 9) (b := 90) (q := 914) (z := 105) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank38 delta39
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound39 (n : ℕ) (h0 : 8110≤n) (h1 : n<9172) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 12) (l := 900085313) (by decide) (by decide)
    (by decide +kernel) rank39 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta40 : pop 10 (sieveBits 8111 531 (upto ps 95)) = 117 := by decide +kernel
private theorem rank40 : 1136 ≤ Nat.primeCounting 9172 :=
  extend (p0 := 8110) (p1 := 9172) (lo := 8111) (w := 531) (k := 10) (b := 95) (q := 1019) (z := 117) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank39 delta40
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound40 (n : ℕ) (h0 : 9172≤n) (h1 : n<10365) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 13) (l := 912391063) (by decide) (by decide)
    (by decide +kernel) rank40 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta41 : pop 10 (sieveBits 9173 597 (upto ps 101)) = 135 := by decide +kernel
private theorem rank41 : 1271 ≤ Nat.primeCounting 10365 :=
  extend (p0 := 9172) (p1 := 10365) (lo := 9173) (w := 597) (k := 10) (b := 101) (q := 1136) (z := 135) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank40 delta41
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound41 (n : ℕ) (h0 : 10365≤n) (h1 : n<11752) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 13) (l := 924619001) (by decide) (by decide)
    (by decide +kernel) rank41 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta42 : pop 10 (sieveBits 10367 693 (upto ps 108)) = 138 := by decide +kernel
private theorem rank42 : 1409 ≤ Nat.primeCounting 11752 :=
  extend (p0 := 10365) (p1 := 11752) (lo := 10367) (w := 693) (k := 10) (b := 108) (q := 1271) (z := 138) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank41 delta42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound42 (n : ℕ) (h0 : 11752≤n) (h1 : n<13205) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 13) (l := 937177871) (by decide) (by decide)
    (by decide +kernel) rank42 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta43 : pop 10 (sieveBits 11753 727 (upto ps 114)) = 161 := by decide +kernel
private theorem rank43 : 1570 ≤ Nat.primeCounting 13205 :=
  extend (p0 := 11752) (p1 := 13205) (lo := 11753) (w := 727) (k := 10) (b := 114) (q := 1409) (z := 161) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank42 delta43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound43 (n : ℕ) (h0 : 13205≤n) (h1 : n<14897) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 13) (l := 948835081) (by decide) (by decide)
    (by decide +kernel) rank43 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta44 : pop 10 (sieveBits 13207 846 (upto ps 122)) = 176 := by decide +kernel
private theorem rank44 : 1746 ≤ Nat.primeCounting 14897 :=
  extend (p0 := 13205) (p1 := 14897) (lo := 13207) (w := 846) (k := 10) (b := 122) (q := 1570) (z := 176) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank43 delta44
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound44 (n : ℕ) (h0 : 14897≤n) (h1 : n<16778) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 13) (l := 960891512) (by decide) (by decide)
    (by decide +kernel) rank44 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta45 : pop 10 (sieveBits 14899 940 (upto ps 129)) = 192 := by decide +kernel
private theorem rank45 : 1938 ≤ Nat.primeCounting 16778 :=
  extend (p0 := 14897) (p1 := 16778) (lo := 14899) (w := 940) (k := 10) (b := 129) (q := 1746) (z := 192) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank44 delta45
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound45 (n : ℕ) (h0 : 16778≤n) (h1 : n<18853) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 972782377) (by decide) (by decide)
    (by decide +kernel) rank45 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta46 : pop 11 (sieveBits 16779 1038 (upto ps 137)) = 209 := by decide +kernel
private theorem rank46 : 2147 ≤ Nat.primeCounting 18853 :=
  extend (p0 := 16778) (p1 := 18853) (lo := 16779) (w := 1038) (k := 11) (b := 137) (q := 1938) (z := 209) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank45 delta46
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound46 (n : ℕ) (h0 : 18853≤n) (h1 : n<21136) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 984442732) (by decide) (by decide)
    (by decide +kernel) rank46 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta47 : pop 11 (sieveBits 18855 1141 (upto ps 145)) = 227 := by decide +kernel
private theorem rank47 : 2374 ≤ Nat.primeCounting 21136 :=
  extend (p0 := 18853) (p1 := 21136) (lo := 18855) (w := 1141) (k := 11) (b := 145) (q := 2147) (z := 227) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank46 delta47
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound47 (n : ℕ) (h0 : 21136≤n) (h1 : n<23643) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 995873301) (by decide) (by decide)
    (by decide +kernel) rank47 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta48 : pop 11 (sieveBits 21137 1254 (upto ps 153)) = 257 := by decide +kernel
private theorem rank48 : 2631 ≤ Nat.primeCounting 23643 :=
  extend (p0 := 21136) (p1 := 23643) (lo := 21137) (w := 1254) (k := 11) (b := 153) (q := 2374) (z := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank47 delta48
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound48 (n : ℕ) (h0 : 23643≤n) (h1 : n<26497) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 1007082235) (by decide) (by decide)
    (by decide +kernel) rank48 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta49 : pop 11 (sieveBits 23645 1427 (upto ps 162)) = 279 := by decide +kernel
private theorem rank49 : 2910 ≤ Nat.primeCounting 26497 :=
  extend (p0 := 23643) (p1 := 26497) (lo := 23645) (w := 1427) (k := 11) (b := 162) (q := 2631) (z := 279) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank48 delta49
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound49 (n : ℕ) (h0 : 26497≤n) (h1 : n<29638) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 1018478679) (by decide) (by decide)
    (by decide +kernel) rank49 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta50 : pop 11 (sieveBits 26499 1570 (upto ps 172)) = 306 := by decide +kernel
private theorem rank50 : 3216 ≤ Nat.primeCounting 29638 :=
  extend (p0 := 26497) (p1 := 29638) (lo := 26499) (w := 1570) (k := 11) (b := 172) (q := 2910) (z := 306) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank49 delta50
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound50 (n : ℕ) (h0 : 29638≤n) (h1 : n<33115) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 14) (l := 1029681259) (by decide) (by decide)
    (by decide +kernel) rank50 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta51 : pop 11 (sieveBits 29639 1739 (upto ps 181)) = 334 := by decide +kernel
private theorem rank51 : 3550 ≤ Nat.primeCounting 33115 :=
  extend (p0 := 29638) (p1 := 33115) (lo := 29639) (w := 1739) (k := 11) (b := 181) (q := 3216) (z := 334) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank50 delta51
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound51 (n : ℕ) (h0 : 33115≤n) (h1 : n<36948) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1040774162) (by decide) (by decide)
    (by decide +kernel) rank51 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta52 : pop 11 (sieveBits 33117 1916 (upto ps 192)) = 370 := by decide +kernel
private theorem rank52 : 3920 ≤ Nat.primeCounting 36948 :=
  extend (p0 := 33115) (p1 := 36948) (lo := 33117) (w := 1916) (k := 11) (b := 192) (q := 3550) (z := 370) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank51 delta52
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound52 (n : ℕ) (h0 : 36948≤n) (h1 : n<41228) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1051726678) (by decide) (by decide)
    (by decide +kernel) rank52 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta53 : pop 12 (sieveBits 36949 2140 (upto ps 203)) = 396 := by decide +kernel
private theorem rank53 : 4316 ≤ Nat.primeCounting 41228 :=
  extend (p0 := 36948) (p1 := 41228) (lo := 36949) (w := 2140) (k := 12) (b := 203) (q := 3920) (z := 396) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank52 delta53
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound53 (n : ℕ) (h0 : 41228≤n) (h1 : n<45866) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1062687290) (by decide) (by decide)
    (by decide +kernel) rank53 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta54 : pop 12 (sieveBits 41229 2319 (upto ps 214)) = 435 := by decide +kernel
private theorem rank54 : 4751 ≤ Nat.primeCounting 45866 :=
  extend (p0 := 41228) (p1 := 45866) (lo := 41229) (w := 2319) (k := 12) (b := 214) (q := 4316) (z := 435) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank53 delta54
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound54 (n : ℕ) (h0 : 45866≤n) (h1 : n<50995) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1073347937) (by decide) (by decide)
    (by decide +kernel) rank54 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta55 : pop 12 (sieveBits 45867 2565 (upto ps 225)) = 471 := by decide +kernel
private theorem rank55 : 5222 ≤ Nat.primeCounting 50995 :=
  extend (p0 := 45866) (p1 := 50995) (lo := 45867) (w := 2565) (k := 12) (b := 225) (q := 4751) (z := 471) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank54 delta55
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound55 (n : ℕ) (h0 : 50995≤n) (h1 : n<56604) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1083948285) (by decide) (by decide)
    (by decide +kernel) rank55 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta56 : pop 12 (sieveBits 50997 2804 (upto ps 237)) = 518 := by decide +kernel
private theorem rank56 : 5740 ≤ Nat.primeCounting 56604 :=
  extend (p0 := 50995) (p1 := 56604) (lo := 50997) (w := 2804) (k := 12) (b := 237) (q := 5222) (z := 518) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank55 delta56
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound56 (n : ℕ) (h0 : 56604≤n) (h1 : n<62818) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1094383492) (by decide) (by decide)
    (by decide +kernel) rank56 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta57 : pop 12 (sieveBits 56605 3107 (upto ps 250)) = 562 := by decide +kernel
private theorem rank57 : 6302 ≤ Nat.primeCounting 62818 :=
  extend (p0 := 56604) (p1 := 62818) (lo := 56605) (w := 3107) (k := 12) (b := 250) (q := 5740) (z := 562) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank56 delta57
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound57 (n : ℕ) (h0 : 62818≤n) (h1 : n<69625) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 15) (l := 1104799692) (by decide) (by decide)
    (by decide +kernel) rank57 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta58 : pop 12 (sieveBits 62819 3404 (upto ps 263)) = 604 := by decide +kernel
private theorem rank58 : 6906 ≤ Nat.primeCounting 69625 :=
  extend (p0 := 62818) (p1 := 69625) (lo := 62819) (w := 3404) (k := 12) (b := 263) (q := 6302) (z := 604) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank57 delta58
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound58 (n : ℕ) (h0 : 69625≤n) (h1 : n<77008) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1115087896) (by decide) (by decide)
    (by decide +kernel) rank58 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta59 : pop 12 (sieveBits 69627 3691 (upto ps 277)) = 662 := by decide +kernel
private theorem rank59 : 7568 ≤ Nat.primeCounting 77008 :=
  extend (p0 := 69625) (p1 := 77008) (lo := 69627) (w := 3691) (k := 12) (b := 277) (q := 6906) (z := 662) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank58 delta59
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound59 (n : ℕ) (h0 : 77008≤n) (h1 : n<85153) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1125166458) (by decide) (by decide)
    (by decide +kernel) rank59 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta60 : pop 12 (sieveBits 77009 4073 (upto ps 291)) = 724 := by decide +kernel
private theorem rank60 : 8292 ≤ Nat.primeCounting 85153 :=
  extend (p0 := 77008) (p1 := 85153) (lo := 77009) (w := 4073) (k := 12) (b := 291) (q := 7568) (z := 724) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank59 delta60
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound60 (n : ℕ) (h0 : 85153≤n) (h1 : n<94133) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1135220490) (by decide) (by decide)
    (by decide +kernel) rank60 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta61 : pop 13 (sieveBits 85155 4490 (upto ps 306)) = 790 := by decide +kernel
private theorem rank61 : 9082 ≤ Nat.primeCounting 94133 :=
  extend (p0 := 85153) (p1 := 94133) (lo := 85155) (w := 4490) (k := 13) (b := 306) (q := 8292) (z := 790) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank60 delta61
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound61 (n : ℕ) (h0 : 94133≤n) (h1 : n<104012) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1145246394) (by decide) (by decide)
    (by decide +kernel) rank61 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta62 : pop 13 (sieveBits 94135 4939 (upto ps 322)) = 853 := by decide +kernel
private theorem rank62 : 9935 ≤ Nat.primeCounting 104012 :=
  extend (p0 := 94133) (p1 := 104012) (lo := 94135) (w := 4939) (k := 13) (b := 322) (q := 9082) (z := 853) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank61 delta62
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound62 (n : ℕ) (h0 : 104012≤n) (h1 : n<114772) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1155226154) (by decide) (by decide)
    (by decide +kernel) rank62 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta63 : pop 13 (sieveBits 104013 5380 (upto ps 338)) = 919 := by decide +kernel
private theorem rank63 : 10854 ≤ Nat.primeCounting 114772 :=
  extend (p0 := 104012) (p1 := 114772) (lo := 104013) (w := 5380) (k := 13) (b := 338) (q := 9935) (z := 919) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank62 delta63
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound63 (n : ℕ) (h0 : 114772≤n) (h1 : n<126457) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1165070282) (by decide) (by decide)
    (by decide +kernel) rank63 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta64 : pop 13 (sieveBits 114773 5843 (upto ps 355)) = 1004 := by decide +kernel
private theorem rank64 : 11858 ≤ Nat.primeCounting 126457 :=
  extend (p0 := 114772) (p1 := 126457) (lo := 114773) (w := 5843) (k := 13) (b := 355) (q := 10854) (z := 1004) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank63 delta64
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound64 (n : ℕ) (h0 : 126457≤n) (h1 : n<139304) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 16) (l := 1174765759) (by decide) (by decide)
    (by decide +kernel) rank64 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta65 : pop 13 (sieveBits 126459 6423 (upto ps 373)) = 1089 := by decide +kernel
private theorem rank65 : 12947 ≤ Nat.primeCounting 139304 :=
  extend (p0 := 126457) (p1 := 139304) (lo := 126459) (w := 6423) (k := 13) (b := 373) (q := 11858) (z := 1089) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank64 delta65
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound65 (n : ℕ) (h0 : 139304≤n) (h1 : n<153350) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1184441386) (by decide) (by decide)
    (by decide +kernel) rank65 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta66 : pop 13 (sieveBits 139305 7023 (upto ps 391)) = 1188 := by decide +kernel
private theorem rank66 : 14135 ≤ Nat.primeCounting 153350 :=
  extend (p0 := 139304) (p1 := 153350) (lo := 139305) (w := 7023) (k := 13) (b := 391) (q := 12947) (z := 1188) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank65 delta66
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound66 (n : ℕ) (h0 : 153350≤n) (h1 : n<168779) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1194047816) (by decide) (by decide)
    (by decide +kernel) rank66 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta67 : pop 13 (sieveBits 153351 7715 (upto ps 410)) = 1261 := by decide +kernel
private theorem rank67 : 15396 ≤ Nat.primeCounting 168779 :=
  extend (p0 := 153350) (p1 := 168779) (lo := 153351) (w := 7715) (k := 13) (b := 410) (q := 14135) (z := 1261) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank66 delta67
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound67 (n : ℕ) (h0 : 168779≤n) (h1 : n<185312) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1203634543) (by decide) (by decide)
    (by decide +kernel) rank67 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta68 : pop 14 (sieveBits 168781 8266 (upto ps 430)) = 1377 := by decide +kernel
private theorem rank68 : 16773 ≤ Nat.primeCounting 185312 :=
  extend (p0 := 168779) (p1 := 185312) (lo := 168781) (w := 8266) (k := 14) (b := 430) (q := 15396) (z := 1377) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank67 delta68
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound68 (n : ℕ) (h0 : 185312≤n) (h1 : n<203454) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1212979616) (by decide) (by decide)
    (by decide +kernel) rank68 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta69 : pop 14 (sieveBits 185313 9071 (upto ps 451)) = 1491 := by decide +kernel
private theorem rank69 : 18264 ≤ Nat.primeCounting 203454 :=
  extend (p0 := 185312) (p1 := 203454) (lo := 185313) (w := 9071) (k := 14) (b := 451) (q := 16773) (z := 1491) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank68 delta69
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound69 (n : ℕ) (h0 : 203454≤n) (h1 : n<223245) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1222319520) (by decide) (by decide)
    (by decide +kernel) rank69 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta70 : pop 14 (sieveBits 203455 9896 (upto ps 472)) = 1614 := by decide +kernel
private theorem rank70 : 19878 ≤ Nat.primeCounting 223245 :=
  extend (p0 := 203454) (p1 := 223245) (lo := 203455) (w := 9896) (k := 14) (b := 472) (q := 18264) (z := 1614) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank69 delta70
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound70 (n : ℕ) (h0 : 223245≤n) (h1 : n<244818) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1231602509) (by decide) (by decide)
    (by decide +kernel) rank70 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta71 : pop 14 (sieveBits 223247 10786 (upto ps 494)) = 1741 := by decide +kernel
private theorem rank71 : 21619 ≤ Nat.primeCounting 244818 :=
  extend (p0 := 223245) (p1 := 244818) (lo := 223247) (w := 10786) (k := 14) (b := 494) (q := 19878) (z := 1741) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank70 delta71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound71 (n : ℕ) (h0 : 244818≤n) (h1 : n<268255) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 17) (l := 1240827034) (by decide) (by decide)
    (by decide +kernel) rank71 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta72 : pop 14 (sieveBits 244819 11719 (upto ps 517)) = 1887 := by decide +kernel
private theorem rank72 : 23506 ≤ Nat.primeCounting 268255 :=
  extend (p0 := 244818) (p1 := 268255) (lo := 244819) (w := 11719) (k := 14) (b := 517) (q := 21619) (z := 1887) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank71 delta72
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound72 (n : ℕ) (h0 : 268255≤n) (h1 : n<293818) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1249969328) (by decide) (by decide)
    (by decide +kernel) rank72 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta73 : pop 14 (sieveBits 268257 12781 (upto ps 542)) = 2014 := by decide +kernel
private theorem rank73 : 25520 ≤ Nat.primeCounting 293818 :=
  extend (p0 := 268255) (p1 := 293818) (lo := 268257) (w := 12781) (k := 14) (b := 542) (q := 23506) (z := 2014) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank72 delta73
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound73 (n : ℕ) (h0 : 293818≤n) (h1 : n<321316) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1259071579) (by decide) (by decide)
    (by decide +kernel) rank73 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta74 : pop 14 (sieveBits 293819 13749 (upto ps 566)) = 2192 := by decide +kernel
private theorem rank74 : 27712 ≤ Nat.primeCounting 321316 :=
  extend (p0 := 293818) (p1 := 321316) (lo := 293819) (w := 13749) (k := 14) (b := 566) (q := 25520) (z := 2192) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank73 delta74
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound74 (n : ℕ) (h0 : 321316≤n) (h1 : n<351394) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1268018033) (by decide) (by decide)
    (by decide +kernel) rank74 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta75 : pop 14 (sieveBits 321317 15039 (upto ps 592)) = 2374 := by decide +kernel
private theorem rank75 : 30086 ≤ Nat.primeCounting 351394 :=
  extend (p0 := 321316) (p1 := 351394) (lo := 321317) (w := 15039) (k := 14) (b := 592) (q := 27712) (z := 2374) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank74 delta75
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound75 (n : ℕ) (h0 : 351394≤n) (h1 : n<384189) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1276966336) (by decide) (by decide)
    (by decide +kernel) rank75 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta76 : pop 15 (sieveBits 351395 16398 (upto ps 619)) = 2533 := by decide +kernel
private theorem rank76 : 32619 ≤ Nat.primeCounting 384189 :=
  extend (p0 := 351394) (p1 := 384189) (lo := 351395) (w := 16398) (k := 15) (b := 619) (q := 30086) (z := 2533) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank75 delta76
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound76 (n : ℕ) (h0 : 384189≤n) (h1 : n<419445) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1285888988) (by decide) (by decide)
    (by decide +kernel) rank76 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta77 : pop 15 (sieveBits 384191 17628 (upto ps 647)) = 2726 := by decide +kernel
private theorem rank77 : 35345 ≤ Nat.primeCounting 419445 :=
  extend (p0 := 384189) (p1 := 419445) (lo := 384191) (w := 17628) (k := 15) (b := 647) (q := 32619) (z := 2726) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank76 delta77
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound77 (n : ℕ) (h0 : 419445≤n) (h1 : n<457601) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1294668767) (by decide) (by decide)
    (by decide +kernel) rank77 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta78 : pop 15 (sieveBits 419447 19078 (upto ps 676)) = 2942 := by decide +kernel
private theorem rank78 : 38287 ≤ Nat.primeCounting 457601 :=
  extend (p0 := 419445) (p1 := 457601) (lo := 419447) (w := 19078) (k := 15) (b := 676) (q := 35345) (z := 2942) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank77 delta78
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound78 (n : ℕ) (h0 : 457601≤n) (h1 : n<499024) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1303375289) (by decide) (by decide)
    (by decide +kernel) rank78 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta79 : pop 15 (sieveBits 457603 20711 (upto ps 706)) = 3171 := by decide +kernel
private theorem rank79 : 41458 ≤ Nat.primeCounting 499024 :=
  extend (p0 := 457601) (p1 := 499024) (lo := 457603) (w := 20711) (k := 15) (b := 706) (q := 38287) (z := 3171) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank78 delta79
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound79 (n : ℕ) (h0 : 499024≤n) (h1 : n<543946) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 18) (l := 1312040945) (by decide) (by decide)
    (by decide +kernel) rank79 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta80 : pop 15 (sieveBits 499025 22461 (upto ps 737)) = 3420 := by decide +kernel
private theorem rank80 : 44878 ≤ Nat.primeCounting 543946 :=
  extend (p0 := 499024) (p1 := 543946) (lo := 499025) (w := 22461) (k := 15) (b := 737) (q := 41458) (z := 3420) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank79 delta80
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound80 (n : ℕ) (h0 : 543946≤n) (h1 : n<592687) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1320660524) (by decide) (by decide)
    (by decide +kernel) rank80 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta81 : pop 15 (sieveBits 543947 24371 (upto ps 769)) = 3668 := by decide +kernel
private theorem rank81 : 48546 ≤ Nat.primeCounting 592687 :=
  extend (p0 := 543946) (p1 := 592687) (lo := 543947) (w := 24371) (k := 15) (b := 769) (q := 44878) (z := 3668) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank80 delta81
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound81 (n : ℕ) (h0 : 592687≤n) (h1 : n<645294) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1329242170) (by decide) (by decide)
    (by decide +kernel) rank81 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta82 : pop 15 (sieveBits 592689 26303 (upto ps 803)) = 3919 := by decide +kernel
private theorem rank82 : 52465 ≤ Nat.primeCounting 645294 :=
  extend (p0 := 592687) (p1 := 645294) (lo := 592689) (w := 26303) (k := 15) (b := 803) (q := 48546) (z := 3919) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank81 delta82
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound82 (n : ℕ) (h0 : 645294≤n) (h1 : n<701849) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1337746129) (by decide) (by decide)
    (by decide +kernel) rank82 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta83 : pop 15 (sieveBits 645295 28278 (upto ps 837)) = 4217 := by decide +kernel
private theorem rank83 : 56682 ≤ Nat.primeCounting 701849 :=
  extend (p0 := 645294) (p1 := 701849) (lo := 645295) (w := 28278) (k := 15) (b := 837) (q := 52465) (z := 4217) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank82 delta83
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound83 (n : ℕ) (h0 : 701849≤n) (h1 : n<763024) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1346147354) (by decide) (by decide)
    (by decide +kernel) rank83 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta84 : pop 15 (sieveBits 701851 30587 (upto ps 873)) = 4523 := by decide +kernel
private theorem rank84 : 61205 ≤ Nat.primeCounting 763024 :=
  extend (p0 := 701849) (p1 := 763024) (lo := 701851) (w := 30587) (k := 15) (b := 873) (q := 56682) (z := 4523) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank83 delta84
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound84 (n : ℕ) (h0 : 763024≤n) (h1 : n<829025) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1354504475) (by decide) (by decide)
    (by decide +kernel) rank84 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta85 : pop 16 (sieveBits 763025 33001 (upto ps 910)) = 4890 := by decide +kernel
private theorem rank85 : 66095 ≤ Nat.primeCounting 829025 :=
  extend (p0 := 763024) (p1 := 829025) (lo := 763025) (w := 33001) (k := 16) (b := 910) (q := 61205) (z := 4890) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank84 delta85
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound85 (n : ℕ) (h0 : 829025≤n) (h1 : n<900744) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1362800557) (by decide) (by decide)
    (by decide +kernel) rank85 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta86 : pop 16 (sieveBits 829027 35859 (upto ps 949)) = 5235 := by decide +kernel
private theorem rank86 : 71330 ≤ Nat.primeCounting 900744 :=
  extend (p0 := 829025) (p1 := 900744) (lo := 829027) (w := 35859) (k := 16) (b := 949) (q := 66095) (z := 5235) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank85 delta86
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound86 (n : ℕ) (h0 : 900744≤n) (h1 : n<978004) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1371097635) (by decide) (by decide)
    (by decide +kernel) rank86 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta87 : pop 16 (sieveBits 900745 38630 (upto ps 988)) = 5593 := by decide +kernel
private theorem rank87 : 76923 ≤ Nat.primeCounting 978004 :=
  extend (p0 := 900744) (p1 := 978004) (lo := 900745) (w := 38630) (k := 16) (b := 988) (q := 71330) (z := 5593) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank86 delta87
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound87 (n : ℕ) (h0 : 978004≤n) (h1 : n<1061020) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 19) (l := 1379326902) (by decide) (by decide)
    (by decide +kernel) rank87 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta88 : pop 16 (sieveBits 978005 41508 (upto ps 1030)) = 5979 := by decide +kernel
private theorem rank88 : 82902 ≤ Nat.primeCounting 1061020 :=
  extend (p0 := 978004) (p1 := 1061020) (lo := 978005) (w := 41508) (k := 16) (b := 1030) (q := 76923) (z := 5979) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank87 delta88
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound88 (n : ℕ) (h0 : 1061020≤n) (h1 : n<1150244) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1387474125) (by decide) (by decide)
    (by decide +kernel) rank88 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta89 : pop 16 (sieveBits 1061021 44612 (upto ps 1072)) = 6420 := by decide +kernel
private theorem rank89 : 89322 ≤ Nat.primeCounting 1150244 :=
  extend (p0 := 1061020) (p1 := 1150244) (lo := 1061021) (w := 44612) (k := 16) (b := 1072) (q := 82902) (z := 6420) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank88 delta89
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound89 (n : ℕ) (h0 : 1150244≤n) (h1 : n<1246532) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1395548464) (by decide) (by decide)
    (by decide +kernel) rank89 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta90 : pop 16 (sieveBits 1150245 48144 (upto ps 1116)) = 6891 := by decide +kernel
private theorem rank90 : 96213 ≤ Nat.primeCounting 1246532 :=
  extend (p0 := 1150244) (p1 := 1246532) (lo := 1150245) (w := 48144) (k := 16) (b := 1116) (q := 89322) (z := 6891) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank89 delta90
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound90 (n : ℕ) (h0 : 1246532≤n) (h1 : n<1350434) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1403587584) (by decide) (by decide)
    (by decide +kernel) rank90 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta91 : pop 16 (sieveBits 1246533 51951 (upto ps 1162)) = 7363 := by decide +kernel
private theorem rank91 : 103576 ≤ Nat.primeCounting 1350434 :=
  extend (p0 := 1246532) (p1 := 1350434) (lo := 1246533) (w := 51951) (k := 16) (b := 1162) (q := 96213) (z := 7363) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank90 delta91
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound91 (n : ℕ) (h0 : 1350434≤n) (h1 : n<1462073) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1411593656) (by decide) (by decide)
    (by decide +kernel) rank91 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta92 : pop 16 (sieveBits 1350435 55820 (upto ps 1209)) = 7916 := by decide +kernel
private theorem rank92 : 111492 ≤ Nat.primeCounting 1462073 :=
  extend (p0 := 1350434) (p1 := 1462073) (lo := 1350435) (w := 55820) (k := 16) (b := 1209) (q := 103576) (z := 7916) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank91 delta92
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound92 (n : ℕ) (h0 : 1462073≤n) (h1 : n<1582670) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1419536583) (by decide) (by decide)
    (by decide +kernel) rank92 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta93 : pop 16 (sieveBits 1462075 60298 (upto ps 1258)) = 8447 := by decide +kernel
private theorem rank93 : 119939 ≤ Nat.primeCounting 1582670 :=
  extend (p0 := 1462073) (p1 := 1582670) (lo := 1462075) (w := 60298) (k := 16) (b := 1258) (q := 111492) (z := 8447) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank92 delta93
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound93 (n : ℕ) (h0 : 1582670≤n) (h1 : n<1712085) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1427462384) (by decide) (by decide)
    (by decide +kernel) rank93 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta94 : pop 16 (sieveBits 1582671 64708 (upto ps 1308)) = 9042 := by decide +kernel
private theorem rank94 : 128981 ≤ Nat.primeCounting 1712085 :=
  extend (p0 := 1582670) (p1 := 1712085) (lo := 1582671) (w := 64708) (k := 16) (b := 1308) (q := 119939) (z := 9042) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank93 delta94
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound94 (n : ℕ) (h0 : 1712085≤n) (h1 : n<1851293) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1435322247) (by decide) (by decide)
    (by decide +kernel) rank94 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta95 : pop 17 (sieveBits 1712087 69604 (upto ps 1360)) = 9638 := by decide +kernel
private theorem rank95 : 138619 ≤ Nat.primeCounting 1851293 :=
  extend (p0 := 1712085) (p1 := 1851293) (lo := 1712087) (w := 69604) (k := 17) (b := 1360) (q := 128981) (z := 9638) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank94 delta95
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound95 (n : ℕ) (h0 : 1851293≤n) (h1 : n<2000466) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1443139486) (by decide) (by decide)
    (by decide +kernel) rank95 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta96 : pop 17 (sieveBits 1851295 74586 (upto ps 1414)) = 10351 := by decide +kernel
private theorem rank96 : 148970 ≤ Nat.primeCounting 2000466 :=
  extend (p0 := 1851293) (p1 := 2000466) (lo := 1851295) (w := 74586) (k := 17) (b := 1414) (q := 138619) (z := 10351) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank95 delta96
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound96 (n : ℕ) (h0 : 2000466≤n) (h1 : n<2161390) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 20) (l := 1450889069) (by decide) (by decide)
    (by decide +kernel) rank96 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta97 : pop 17 (sieveBits 2000467 80462 (upto ps 1470)) = 11082 := by decide +kernel
private theorem rank97 : 160052 ≤ Nat.primeCounting 2161390 :=
  extend (p0 := 2000466) (p1 := 2161390) (lo := 2000467) (w := 80462) (k := 17) (b := 1470) (q := 148970) (z := 11082) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank96 delta97
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound97 (n : ℕ) (h0 : 2161390≤n) (h1 : n<2334561) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1458626207) (by decide) (by decide)
    (by decide +kernel) rank97 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta98 : pop 17 (sieveBits 2161391 86586 (upto ps 1527)) = 11795 := by decide +kernel
private theorem rank98 : 171847 ≤ Nat.primeCounting 2334561 :=
  extend (p0 := 2161390) (p1 := 2334561) (lo := 2161391) (w := 86586) (k := 17) (b := 1527) (q := 160052) (z := 11795) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank97 delta98
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound98 (n : ℕ) (h0 : 2334561≤n) (h1 : n<2519851) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1466333441) (by decide) (by decide)
    (by decide +kernel) rank98 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta99 : pop 17 (sieveBits 2334563 92645 (upto ps 1587)) = 12564 := by decide +kernel
private theorem rank99 : 184411 ≤ Nat.primeCounting 2519851 :=
  extend (p0 := 2334561) (p1 := 2519851) (lo := 2334563) (w := 92645) (k := 17) (b := 1587) (q := 171847) (z := 12564) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank98 delta99
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound99 (n : ℕ) (h0 : 2519851≤n) (h1 : n<2718165) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1473971031) (by decide) (by decide)
    (by decide +kernel) rank99 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta100 : pop 17 (sieveBits 2519853 99157 (upto ps 1648)) = 13470 := by decide +kernel
private theorem rank100 : 197881 ≤ Nat.primeCounting 2718165 :=
  extend (p0 := 2519851) (p1 := 2718165) (lo := 2519853) (w := 99157) (k := 17) (b := 1648) (q := 184411) (z := 13470) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank99 delta100
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound100 (n : ℕ) (h0 : 2718165≤n) (h1 : n<2931700) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1481546756) (by decide) (by decide)
    (by decide +kernel) rank100 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta101 : pop 17 (sieveBits 2718167 106767 (upto ps 1712)) = 14357 := by decide +kernel
private theorem rank101 : 212238 ≤ Nat.primeCounting 2931700 :=
  extend (p0 := 2718165) (p1 := 2931700) (lo := 2718167) (w := 106767) (k := 17) (b := 1712) (q := 197881) (z := 14357) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank100 delta101
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound101 (n : ℕ) (h0 : 2931700≤n) (h1 : n<3160456) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1489109300) (by decide) (by decide)
    (by decide +kernel) rank101 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta102 : pop 17 (sieveBits 2931701 114378 (upto ps 1777)) = 15306 := by decide +kernel
private theorem rank102 : 227544 ≤ Nat.primeCounting 3160456 :=
  extend (p0 := 2931700) (p1 := 3160456) (lo := 2931701) (w := 114378) (k := 17) (b := 1777) (q := 212238) (z := 15306) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank101 delta102
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound102 (n : ℕ) (h0 : 3160456≤n) (h1 : n<3405476) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1496622686) (by decide) (by decide)
    (by decide +kernel) rank102 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta103 : pop 17 (sieveBits 3160457 122510 (upto ps 1845)) = 16373 := by decide +kernel
private theorem rank103 : 243917 ≤ Nat.primeCounting 3405476 :=
  extend (p0 := 3160456) (p1 := 3405476) (lo := 3160457) (w := 122510) (k := 17) (b := 1845) (q := 227544) (z := 16373) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank102 delta103
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound103 (n : ℕ) (h0 : 3405476≤n) (h1 : n<3668731) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1504089527) (by decide) (by decide)
    (by decide +kernel) rank103 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta104 : pop 18 (sieveBits 3405477 131628 (upto ps 1915)) = 17365 := by decide +kernel
private theorem rank104 : 261282 ≤ Nat.primeCounting 3668731 :=
  extend (p0 := 3405476) (p1 := 3668731) (lo := 3405477) (w := 131628) (k := 18) (b := 1915) (q := 243917) (z := 17365) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank103 delta104
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound104 (n : ℕ) (h0 : 3668731≤n) (h1 : n<3949371) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1511535637) (by decide) (by decide)
    (by decide +kernel) rank104 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta105 : pop 18 (sieveBits 3668733 140320 (upto ps 1987)) = 18604 := by decide +kernel
private theorem rank105 : 279886 ≤ Nat.primeCounting 3949371 :=
  extend (p0 := 3668731) (p1 := 3949371) (lo := 3668733) (w := 140320) (k := 18) (b := 1987) (q := 261282) (z := 18604) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank104 delta105
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound105 (n : ℕ) (h0 : 3949371≤n) (h1 : n<4251208) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 21) (l := 1518906687) (by decide) (by decide)
    (by decide +kernel) rank105 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta106 : pop 18 (sieveBits 3949373 150918 (upto ps 2061)) = 19778 := by decide +kernel
private theorem rank106 : 299664 ≤ Nat.primeCounting 4251208 :=
  extend (p0 := 3949371) (p1 := 4251208) (lo := 3949373) (w := 150918) (k := 18) (b := 2061) (q := 279886) (z := 19778) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank105 delta106
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound106 (n : ℕ) (h0 : 4251208≤n) (h1 : n<4573686) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1526271372) (by decide) (by decide)
    (by decide +kernel) rank106 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta107 : pop 18 (sieveBits 4251209 161239 (upto ps 2138)) = 21049 := by decide +kernel
private theorem rank107 : 320713 ≤ Nat.primeCounting 4573686 :=
  extend (p0 := 4251208) (p1 := 4573686) (lo := 4251209) (w := 161239) (k := 18) (b := 2138) (q := 299664) (z := 21049) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank106 delta107
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound107 (n : ℕ) (h0 : 4573686≤n) (h1 : n<4918401) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1533582999) (by decide) (by decide)
    (by decide +kernel) rank107 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta108 : pop 18 (sieveBits 4573687 172358 (upto ps 2217)) = 22451 := by decide +kernel
private theorem rank108 : 343164 ≤ Nat.primeCounting 4918401 :=
  extend (p0 := 4573686) (p1 := 4918401) (lo := 4573687) (w := 172358) (k := 18) (b := 2217) (q := 320713) (z := 22451) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank107 delta108
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound108 (n : ℕ) (h0 : 4918401≤n) (h1 : n<5287641) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1540849402) (by decide) (by decide)
    (by decide +kernel) rank108 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta109 : pop 18 (sieveBits 4918403 184620 (upto ps 2299)) = 23919 := by decide +kernel
private theorem rank109 : 367083 ≤ Nat.primeCounting 5287641 :=
  extend (p0 := 4918401) (p1 := 5287641) (lo := 4918403) (w := 184620) (k := 18) (b := 2299) (q := 343164) (z := 23919) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank108 delta109
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound109 (n : ℕ) (h0 : 5287641≤n) (h1 : n<5682769) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1548088275) (by decide) (by decide)
    (by decide +kernel) rank109 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta110 : pop 18 (sieveBits 5287643 197564 (upto ps 2383)) = 25379 := by decide +kernel
private theorem rank110 : 392462 ≤ Nat.primeCounting 5682769 :=
  extend (p0 := 5287641) (p1 := 5682769) (lo := 5287643) (w := 197564) (k := 18) (b := 2383) (q := 367083) (z := 25379) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank109 delta110
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound110 (n : ℕ) (h0 : 5682769≤n) (h1 : n<6103942) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1555294915) (by decide) (by decide)
    (by decide +kernel) rank110 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta111 : pop 18 (sieveBits 5682771 210586 (upto ps 2470)) = 27047 := by decide +kernel
private theorem rank111 : 419509 ≤ Nat.primeCounting 6103942 :=
  extend (p0 := 5682769) (p1 := 6103942) (lo := 5682771) (w := 210586) (k := 18) (b := 2470) (q := 392462) (z := 27047) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank110 delta111
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound111 (n : ℕ) (h0 : 6103942≤n) (h1 : n<6554596) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1562444533) (by decide) (by decide)
    (by decide +kernel) rank111 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta112 : pop 18 (sieveBits 6103943 225327 (upto ps 2560)) = 28728 := by decide +kernel
private theorem rank112 : 448237 ≤ Nat.primeCounting 6554596 :=
  extend (p0 := 6103942) (p1 := 6554596) (lo := 6103943) (w := 225327) (k := 18) (b := 2560) (q := 419509) (z := 28728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank111 delta112
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound112 (n : ℕ) (h0 : 6554596≤n) (h1 : n<7035384) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1569567702) (by decide) (by decide)
    (by decide +kernel) rank112 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta113 : pop 18 (sieveBits 6554597 240394 (upto ps 2652)) = 30670 := by decide +kernel
private theorem rank113 : 478907 ≤ Nat.primeCounting 7035384 :=
  extend (p0 := 6554596) (p1 := 7035384) (lo := 6554597) (w := 240394) (k := 18) (b := 2652) (q := 448237) (z := 30670) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank112 delta113
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound113 (n : ℕ) (h0 : 7035384≤n) (h1 : n<7550670) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1576646281) (by decide) (by decide)
    (by decide +kernel) rank113 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta114 : pop 18 (sieveBits 7035385 257643 (upto ps 2747)) = 32547 := by decide +kernel
private theorem rank114 : 511454 ≤ Nat.primeCounting 7550670 :=
  extend (p0 := 7035384) (p1 := 7550670) (lo := 7035385) (w := 257643) (k := 18) (b := 2747) (q := 478907) (z := 32547) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank113 delta114
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound114 (n : ℕ) (h0 : 7550670≤n) (h1 : n<8099973) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1583714684) (by decide) (by decide)
    (by decide +kernel) rank114 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta115 : pop 19 (sieveBits 7550671 274652 (upto ps 2846)) = 34567 := by decide +kernel
private theorem rank115 : 546021 ≤ Nat.primeCounting 8099973 :=
  extend (p0 := 7550670) (p1 := 8099973) (lo := 7550671) (w := 274652) (k := 19) (b := 2846) (q := 511454) (z := 34567) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank114 delta115
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound115 (n : ℕ) (h0 : 8099973≤n) (h1 : n<8685759) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 22) (l := 1590737127) (by decide) (by decide)
    (by decide +kernel) rank115 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta116 : pop 19 (sieveBits 8099975 292893 (upto ps 2947)) = 36798 := by decide +kernel
private theorem rank116 : 582819 ≤ Nat.primeCounting 8685759 :=
  extend (p0 := 8099973) (p1 := 8685759) (lo := 8099975) (w := 292893) (k := 19) (b := 2947) (q := 546021) (z := 36798) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank115 delta116
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound116 (n : ℕ) (h0 : 8685759≤n) (h1 : n<9311814) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1597719533) (by decide) (by decide)
    (by decide +kernel) rank116 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta117 : pop 19 (sieveBits 8685761 313027 (upto ps 3051)) = 39096 := by decide +kernel
private theorem rank117 : 621915 ≤ Nat.primeCounting 9311814 :=
  extend (p0 := 8685759) (p1 := 9311814) (lo := 8685761) (w := 313027) (k := 19) (b := 3051) (q := 582819) (z := 39096) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank116 delta117
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound117 (n : ℕ) (h0 : 9311814≤n) (h1 : n<9979743) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1604679446) (by decide) (by decide)
    (by decide +kernel) rank117 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta118 : pop 19 (sieveBits 9311815 333965 (upto ps 3159)) = 41435 := by decide +kernel
private theorem rank118 : 663350 ≤ Nat.primeCounting 9979743 :=
  extend (p0 := 9311814) (p1 := 9979743) (lo := 9311815) (w := 333965) (k := 19) (b := 3159) (q := 621915) (z := 41435) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank117 delta118
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound118 (n : ℕ) (h0 : 9979743≤n) (h1 : n<10690594) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1611606788) (by decide) (by decide)
    (by decide +kernel) rank118 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta119 : pop 19 (sieveBits 9979745 355425 (upto ps 3269)) = 44081 := by decide +kernel
private theorem rank119 : 707431 ≤ Nat.primeCounting 10690594 :=
  extend (p0 := 9979743) (p1 := 10690594) (lo := 9979745) (w := 355425) (k := 19) (b := 3269) (q := 663350) (z := 44081) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank118 delta119
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound119 (n : ℕ) (h0 : 10690594≤n) (h1 : n<11449683) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1618487483) (by decide) (by decide)
    (by decide +kernel) rank119 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta120 : pop 19 (sieveBits 10690595 379545 (upto ps 3383)) = 46741 := by decide +kernel
private theorem rank120 : 754172 ≤ Nat.primeCounting 11449683 :=
  extend (p0 := 10690594) (p1 := 11449683) (lo := 10690595) (w := 379545) (k := 19) (b := 3383) (q := 707431) (z := 46741) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank119 delta120
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound120 (n : ℕ) (h0 : 11449683≤n) (h1 : n<12257914) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1625347258) (by decide) (by decide)
    (by decide +kernel) rank120 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta121 : pop 19 (sieveBits 11449685 404115 (upto ps 3501)) = 49665 := by decide +kernel
private theorem rank121 : 803837 ≤ Nat.primeCounting 12257914 :=
  extend (p0 := 11449683) (p1 := 12257914) (lo := 11449685) (w := 404115) (k := 19) (b := 3501) (q := 754172) (z := 49665) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank120 delta121
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound121 (n : ℕ) (h0 : 12257914≤n) (h1 : n<13119973) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1632168231) (by decide) (by decide)
    (by decide +kernel) rank121 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta122 : pop 19 (sieveBits 12257915 431030 (upto ps 3622)) = 52648 := by decide +kernel
private theorem rank122 : 856485 ≤ Nat.primeCounting 13119973 :=
  extend (p0 := 12257914) (p1 := 13119973) (lo := 12257915) (w := 431030) (k := 19) (b := 3622) (q := 803837) (z := 52648) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank121 delta122
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound122 (n : ℕ) (h0 : 13119973≤n) (h1 : n<14037487) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1638964627) (by decide) (by decide)
    (by decide +kernel) rank122 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta123 : pop 19 (sieveBits 13119975 458757 (upto ps 3746)) = 55876 := by decide +kernel
private theorem rank123 : 912361 ≤ Nat.primeCounting 14037487 :=
  extend (p0 := 13119973) (p1 := 14037487) (lo := 13119975) (w := 458757) (k := 19) (b := 3746) (q := 856485) (z := 55876) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank122 delta123
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound123 (n : ℕ) (h0 : 14037487≤n) (h1 : n<15014946) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1645724193) (by decide) (by decide)
    (by decide +kernel) rank123 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta124 : pop 19 (sieveBits 14037489 488729 (upto ps 3874)) = 59236 := by decide +kernel
private theorem rank124 : 971597 ≤ Nat.primeCounting 15014946 :=
  extend (p0 := 14037487) (p1 := 15014946) (lo := 14037489) (w := 488729) (k := 19) (b := 3874) (q := 912361) (z := 59236) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank123 delta124
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound124 (n : ℕ) (h0 : 15014946≤n) (h1 : n<16055210) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1652455665) (by decide) (by decide)
    (by decide +kernel) rank124 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta125 : pop 19 (sieveBits 15014947 520132 (upto ps 4006)) = 62820 := by decide +kernel
private theorem rank125 : 1034417 ≤ Nat.primeCounting 16055210 :=
  extend (p0 := 15014946) (p1 := 16055210) (lo := 15014947) (w := 520132) (k := 19) (b := 4006) (q := 971597) (z := 62820) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank124 delta125
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound125 (n : ℕ) (h0 : 16055210≤n) (h1 : n<17162576) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 23) (l := 1659154395) (by decide) (by decide)
    (by decide +kernel) rank125 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta126 : pop 20 (sieveBits 16055211 553683 (upto ps 4142)) = 66657 := by decide +kernel
private theorem rank126 : 1101074 ≤ Nat.primeCounting 17162576 :=
  extend (p0 := 16055210) (p1 := 17162576) (lo := 16055211) (w := 553683) (k := 20) (b := 4142) (q := 1034417) (z := 66657) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank125 delta126
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound126 (n : ℕ) (h0 : 17162576≤n) (h1 : n<18341957) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1665824174) (by decide) (by decide)
    (by decide +kernel) rank126 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta127 : pop 20 (sieveBits 17162577 589691 (upto ps 4282)) = 70722 := by decide +kernel
private theorem rank127 : 1171796 ≤ Nat.primeCounting 18341957 :=
  extend (p0 := 17162576) (p1 := 18341957) (lo := 17162577) (w := 589691) (k := 20) (b := 4282) (q := 1101074) (z := 70722) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank126 delta127
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound127 (n : ℕ) (h0 : 18341957≤n) (h1 : n<19597939) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1672470171) (by decide) (by decide)
    (by decide +kernel) rank127 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta128 : pop 20 (sieveBits 18341959 627991 (upto ps 4426)) = 74807 := by decide +kernel
private theorem rank128 : 1246603 ≤ Nat.primeCounting 19597939 :=
  extend (p0 := 18341957) (p1 := 19597939) (lo := 18341959) (w := 627991) (k := 20) (b := 4426) (q := 1171796) (z := 74807) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank127 delta128
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound128 (n : ℕ) (h0 : 19597939≤n) (h1 : n<20931630) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1679093495) (by decide) (by decide)
    (by decide +kernel) rank128 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta129 : pop 20 (sieveBits 19597941 666845 (upto ps 4575)) = 79313 := by decide +kernel
private theorem rank129 : 1325916 ≤ Nat.primeCounting 20931630 :=
  extend (p0 := 19597939) (p1 := 20931630) (lo := 19597941) (w := 666845) (k := 20) (b := 4575) (q := 1246603) (z := 79313) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank128 delta129
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound129 (n : ℕ) (h0 : 20931630≤n) (h1 : n<22350664) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1685677195) (by decide) (by decide)
    (by decide +kernel) rank129 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta130 : pop 20 (sieveBits 20931631 709517 (upto ps 4727)) = 83944 := by decide +kernel
private theorem rank130 : 1409860 ≤ Nat.primeCounting 22350664 :=
  extend (p0 := 20931630) (p1 := 22350664) (lo := 20931631) (w := 709517) (k := 20) (b := 4727) (q := 1325916) (z := 83944) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank129 delta130
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound130 (n : ℕ) (h0 : 22350664≤n) (h1 : n<23858168) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1692236657) (by decide) (by decide)
    (by decide +kernel) rank130 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta131 : pop 20 (sieveBits 22350665 753752 (upto ps 4884)) = 88875 := by decide +kernel
private theorem rank131 : 1498735 ≤ Nat.primeCounting 23858168 :=
  extend (p0 := 22350664) (p1 := 23858168) (lo := 22350665) (w := 753752) (k := 20) (b := 4884) (q := 1409860) (z := 88875) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank130 delta131
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound131 (n : ℕ) (h0 : 23858168≤n) (h1 : n<25459967) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1698763717) (by decide) (by decide)
    (by decide +kernel) rank131 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta132 : pop 20 (sieveBits 23858169 800900 (upto ps 5045)) = 94087 := by decide +kernel
private theorem rank132 : 1592822 ≤ Nat.primeCounting 25459967 :=
  extend (p0 := 23858168) (p1 := 25459967) (lo := 23858169) (w := 800900) (k := 20) (b := 5045) (q := 1498735) (z := 94087) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank131 delta132
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound132 (n : ℕ) (h0 : 25459967≤n) (h1 : n<27161785) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1705261784) (by decide) (by decide)
    (by decide +kernel) rank132 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta133 : pop 20 (sieveBits 25459969 850909 (upto ps 5211)) = 99751 := by decide +kernel
private theorem rank133 : 1692573 ≤ Nat.primeCounting 27161785 :=
  extend (p0 := 25459967) (p1 := 27161785) (lo := 25459969) (w := 850909) (k := 20) (b := 5211) (q := 1592822) (z := 99751) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank132 delta133
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound133 (n : ℕ) (h0 : 27161785≤n) (h1 : n<28972317) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1711732156) (by decide) (by decide)
    (by decide +kernel) rank133 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta134 : pop 20 (sieveBits 27161787 905266 (upto ps 5382)) = 105473 := by decide +kernel
private theorem rank134 : 1798046 ≤ Nat.primeCounting 28972317 :=
  extend (p0 := 27161785) (p1 := 28972317) (lo := 27161787) (w := 905266) (k := 20) (b := 5382) (q := 1692573) (z := 105473) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank133 delta134
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound134 (n : ℕ) (h0 : 28972317≤n) (h1 : n<30893760) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1718185133) (by decide) (by decide)
    (by decide +kernel) rank134 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta135 : pop 20 (sieveBits 28972319 960721 (upto ps 5558)) = 111835 := by decide +kernel
private theorem rank135 : 1909881 ≤ Nat.primeCounting 30893760 :=
  extend (p0 := 28972317) (p1 := 30893760) (lo := 28972319) (w := 960721) (k := 20) (b := 5558) (q := 1798046) (z := 111835) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank134 delta135
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound135 (n : ℕ) (h0 : 30893760≤n) (h1 : n<32937932) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1724606476) (by decide) (by decide)
    (by decide +kernel) rank135 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta136 : pop 20 (sieveBits 30893761 1022086 (upto ps 5739)) = 118169 := by decide +kernel
private theorem rank136 : 2028050 ≤ Nat.primeCounting 32937932 :=
  extend (p0 := 30893760) (p1 := 32937932) (lo := 30893761) (w := 1022086) (k := 20) (b := 5739) (q := 1909881) (z := 118169) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank135 delta136
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound136 (n : ℕ) (h0 : 32937932≤n) (h1 : n<35105821) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 24) (l := 1731013548) (by decide) (by decide)
    (by decide +kernel) rank136 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta137 : pop 21 (sieveBits 32937933 1083945 (upto ps 5925)) = 124778 := by decide +kernel
private theorem rank137 : 2152828 ≤ Nat.primeCounting 35105821 :=
  extend (p0 := 32937932) (p1 := 35105821) (lo := 32937933) (w := 1083945) (k := 21) (b := 5925) (q := 2028050) (z := 124778) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank136 delta137
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound137 (n : ℕ) (h0 : 35105821≤n) (h1 : n<37402970) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1737387750) (by decide) (by decide)
    (by decide +kernel) rank137 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta138 : pop 21 (sieveBits 35105823 1148574 (upto ps 6115)) = 131991 := by decide +kernel
private theorem rank138 : 2284819 ≤ Nat.primeCounting 37402970 :=
  extend (p0 := 35105821) (p1 := 37402970) (lo := 35105823) (w := 1148574) (k := 21) (b := 6115) (q := 2152828) (z := 131991) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank137 delta138
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound138 (n : ℕ) (h0 : 37402970≤n) (h1 : n<39840985) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1743726065) (by decide) (by decide)
    (by decide +kernel) rank138 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta139 : pop 21 (sieveBits 37402971 1219008 (upto ps 6311)) = 139804 := by decide +kernel
private theorem rank139 : 2424623 ≤ Nat.primeCounting 39840985 :=
  extend (p0 := 37402970) (p1 := 39840985) (lo := 37402971) (w := 1219008) (k := 21) (b := 6311) (q := 2284819) (z := 139804) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank138 delta139
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound139 (n : ℕ) (h0 : 39840985≤n) (h1 : n<42431889) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1750040670) (by decide) (by decide)
    (by decide +kernel) rank139 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta140 : pop 21 (sieveBits 39840987 1295452 (upto ps 6513)) = 147649 := by decide +kernel
private theorem rank140 : 2572272 ≤ Nat.primeCounting 42431889 :=
  extend (p0 := 39840985) (p1 := 42431889) (lo := 39840987) (w := 1295452) (k := 21) (b := 6513) (q := 2424623) (z := 147649) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank139 delta140
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound140 (n : ℕ) (h0 : 42431889≤n) (h1 : n<45177870) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1756341072) (by decide) (by decide)
    (by decide +kernel) rank140 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta141 : pop 21 (sieveBits 42431891 1372990 (upto ps 6721)) = 155994 := by decide +kernel
private theorem rank141 : 2728266 ≤ Nat.primeCounting 45177870 :=
  extend (p0 := 42431889) (p1 := 45177870) (lo := 42431891) (w := 1372990) (k := 21) (b := 6721) (q := 2572272) (z := 155994) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank140 delta141
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound141 (n : ℕ) (h0 : 45177870≤n) (h1 : n<48088739) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1762611790) (by decide) (by decide)
    (by decide +kernel) rank141 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta142 : pop 21 (sieveBits 45177871 1455435 (upto ps 6934)) = 164844 := by decide +kernel
private theorem rank142 : 2893110 ≤ Nat.primeCounting 48088739 :=
  extend (p0 := 45177870) (p1 := 48088739) (lo := 45177871) (w := 1455435) (k := 21) (b := 6934) (q := 2728266) (z := 164844) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank141 delta142
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound142 (n : ℕ) (h0 : 48088739≤n) (h1 : n<51174946) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1768855857) (by decide) (by decide)
    (by decide +kernel) rank142 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta143 : pop 21 (sieveBits 48088741 1543103 (upto ps 7153)) = 174172 := by decide +kernel
private theorem rank143 : 3067282 ≤ Nat.primeCounting 51174946 :=
  extend (p0 := 48088739) (p1 := 51174946) (lo := 48088741) (w := 1543103) (k := 21) (b := 7153) (q := 2893110) (z := 174172) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank142 delta143
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound143 (n : ℕ) (h0 : 51174946≤n) (h1 : n<54446589) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1775076062) (by decide) (by decide)
    (by decide +kernel) rank143 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta144 : pop 21 (sieveBits 51174947 1635822 (upto ps 7378)) = 183875 := by decide +kernel
private theorem rank144 : 3251157 ≤ Nat.primeCounting 54446589 :=
  extend (p0 := 51174946) (p1 := 54446589) (lo := 51174947) (w := 1635822) (k := 21) (b := 7378) (q := 3067282) (z := 183875) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank143 delta144
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound144 (n : ℕ) (h0 : 54446589≤n) (h1 : n<57911985) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1781273074) (by decide) (by decide)
    (by decide +kernel) rank144 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta145 : pop 21 (sieveBits 54446591 1732698 (upto ps 7609)) = 194292 := by decide +kernel
private theorem rank145 : 3445449 ≤ Nat.primeCounting 57911985 :=
  extend (p0 := 54446589) (p1 := 57911985) (lo := 54446591) (w := 1732698) (k := 21) (b := 7609) (q := 3251157) (z := 194292) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank144 delta145
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound145 (n : ℕ) (h0 : 57911985≤n) (h1 : n<61585454) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1787443490) (by decide) (by decide)
    (by decide +kernel) rank145 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta146 : pop 21 (sieveBits 57911987 1836734 (upto ps 7847)) = 205074 := by decide +kernel
private theorem rank146 : 3650523 ≤ Nat.primeCounting 61585454 :=
  extend (p0 := 57911985) (p1 := 61585454) (lo := 57911987) (w := 1836734) (k := 21) (b := 7847) (q := 3445449) (z := 205074) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank145 delta146
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound146 (n : ℕ) (h0 : 61585454≤n) (h1 : n<65475548) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1793593625) (by decide) (by decide)
    (by decide +kernel) rank146 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta147 : pop 21 (sieveBits 61585455 1945047 (upto ps 8091)) = 216502 := by decide +kernel
private theorem rank147 : 3867025 ≤ Nat.primeCounting 65475548 :=
  extend (p0 := 61585454) (p1 := 65475548) (lo := 61585455) (w := 1945047) (k := 21) (b := 8091) (q := 3650523) (z := 216502) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank146 delta147
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound147 (n : ℕ) (h0 : 65475548≤n) (h1 : n<69595574) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 25) (l := 1799718730) (by decide) (by decide)
    (by decide +kernel) rank147 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta148 : pop 21 (sieveBits 65475549 2060013 (upto ps 8342)) = 228685 := by decide +kernel
private theorem rank148 : 4095710 ≤ Nat.primeCounting 69595574 :=
  extend (p0 := 65475548) (p1 := 69595574) (lo := 65475549) (w := 2060013) (k := 21) (b := 8342) (q := 3867025) (z := 228685) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank147 delta148
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound148 (n : ℕ) (h0 : 69595574≤n) (h1 : n<73961198) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 26) (l := 1805821151) (by decide) (by decide)
    (by decide +kernel) rank148 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta149 : pop 22 (sieveBits 69595575 2182812 (upto ps 8600)) = 241435 := by decide +kernel
private theorem rank149 : 4337145 ≤ Nat.primeCounting 73961198 :=
  extend (p0 := 69595574) (p1 := 73961198) (lo := 69595575) (w := 2182812) (k := 22) (b := 8600) (q := 4095710) (z := 241435) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank148 delta149
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound149 (n : ℕ) (h0 : 73961198≤n) (h1 : n<78584953) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 26) (l := 1811905114) (by decide) (by decide)
    (by decide +kernel) rank149 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta150 : pop 22 (sieveBits 73961199 2311878 (upto ps 8864)) = 254531 := by decide +kernel
private theorem rank150 : 4591676 ≤ Nat.primeCounting 78584953 :=
  extend (p0 := 73961198) (p1 := 78584953) (lo := 73961199) (w := 2311878) (k := 22) (b := 8864) (q := 4337145) (z := 254531) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank149 delta150
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound150 (n : ℕ) (h0 : 78584953≤n) (h1 : n<83475250) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 26) (l := 1817969078) (by decide) (by decide)
    (by decide +kernel) rank150 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta151 : pop 22 (sieveBits 78584955 2445148 (upto ps 9136)) = 268556 := by decide +kernel
private theorem rank151 : 4860232 ≤ Nat.primeCounting 83475250 :=
  extend (p0 := 78584953) (p1 := 83475250) (lo := 78584955) (w := 2445148) (k := 22) (b := 9136) (q := 4591676) (z := 268556) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank150 delta151
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound151 (n : ℕ) (h0 : 83475250≤n) (h1 : n<88650927) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 26) (l := 1824006072) (by decide) (by decide)
    (by decide +kernel) rank151 (by decide) h0 h1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def delta152 : pop 22 (sieveBits 83475251 2587839 (upto ps 9415)) = 283215 := by decide +kernel
private theorem rank152 : 5143447 ≤ Nat.primeCounting 88650927 :=
  extend (p0 := 83475250) (p1 := 88650927) (lo := 83475251) (w := 2587839) (k := 22) (b := 9415) (q := 4860232) (z := 283215) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rank151 delta152
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bound152 (n : ℕ) (h0 : 88650927≤n) (h1 : n<90000000) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  interval_sound (k := 26) (l := 1830021703) (by decide) (by decide)
    (by decide +kernel) rank152 (by decide) h0 h1
private theorem interval_union {a b c : ℕ}
    (p : ∀ n : ℕ, a≤n → n<b → (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ))
    (q : ∀ n : ℕ, b≤n → n<c → (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    ∀ n : ℕ, a≤n → n<c → (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) := by
  intro n ha hc
  rcases Nat.lt_or_ge n b with h | h
  · exact p n ha h
  · exact q n h hc
private theorem allBounds (n : ℕ) (h0 : 17≤n) (h1 : n<90000000) :
    (n : ℝ)/Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union bound0 bound1) (interval_union bound2 bound3)) (interval_union (interval_union bound4 bound5) (interval_union bound6 (interval_union bound7 bound8)))) (interval_union (interval_union (interval_union bound9 bound10) (interval_union bound11 (interval_union bound12 bound13))) (interval_union (interval_union bound14 bound15) (interval_union bound16 (interval_union bound17 bound18))))) (interval_union (interval_union (interval_union (interval_union bound19 bound20) (interval_union bound21 bound22)) (interval_union (interval_union bound23 bound24) (interval_union bound25 (interval_union bound26 bound27)))) (interval_union (interval_union (interval_union bound28 bound29) (interval_union bound30 (interval_union bound31 bound32))) (interval_union (interval_union bound33 bound34) (interval_union bound35 (interval_union bound36 bound37)))))) (interval_union (interval_union (interval_union (interval_union (interval_union bound38 bound39) (interval_union bound40 bound41)) (interval_union (interval_union bound42 bound43) (interval_union bound44 (interval_union bound45 bound46)))) (interval_union (interval_union (interval_union bound47 bound48) (interval_union bound49 (interval_union bound50 bound51))) (interval_union (interval_union bound52 bound53) (interval_union bound54 (interval_union bound55 bound56))))) (interval_union (interval_union (interval_union (interval_union bound57 bound58) (interval_union bound59 bound60)) (interval_union (interval_union bound61 bound62) (interval_union bound63 (interval_union bound64 bound65)))) (interval_union (interval_union (interval_union bound66 bound67) (interval_union bound68 (interval_union bound69 bound70))) (interval_union (interval_union bound71 bound72) (interval_union bound73 (interval_union bound74 bound75))))))) (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union bound76 bound77) (interval_union bound78 bound79)) (interval_union (interval_union bound80 bound81) (interval_union bound82 (interval_union bound83 bound84)))) (interval_union (interval_union (interval_union bound85 bound86) (interval_union bound87 (interval_union bound88 bound89))) (interval_union (interval_union bound90 bound91) (interval_union bound92 (interval_union bound93 bound94))))) (interval_union (interval_union (interval_union (interval_union bound95 bound96) (interval_union bound97 bound98)) (interval_union (interval_union bound99 bound100) (interval_union bound101 (interval_union bound102 bound103)))) (interval_union (interval_union (interval_union bound104 bound105) (interval_union bound106 (interval_union bound107 bound108))) (interval_union (interval_union bound109 bound110) (interval_union bound111 (interval_union bound112 bound113)))))) (interval_union (interval_union (interval_union (interval_union (interval_union bound114 bound115) (interval_union bound116 bound117)) (interval_union (interval_union bound118 bound119) (interval_union bound120 (interval_union bound121 bound122)))) (interval_union (interval_union (interval_union bound123 bound124) (interval_union bound125 (interval_union bound126 bound127))) (interval_union (interval_union bound128 bound129) (interval_union bound130 (interval_union bound131 bound132))))) (interval_union (interval_union (interval_union (interval_union bound133 bound134) (interval_union bound135 (interval_union bound136 bound137))) (interval_union (interval_union bound138 bound139) (interval_union bound140 (interval_union bound141 bound142)))) (interval_union (interval_union (interval_union bound143 bound144) (interval_union bound145 (interval_union bound146 bound147))) (interval_union (interval_union bound148 bound149) (interval_union bound150 (interval_union bound151 bound152)))))))) n h0 h1
end A7918Finite

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1.H2 := by
  intro n _ h0 h1
  exact A7918Finite.allBounds n h0 h1
