import OMAStatements.S_oeis_a284815
import Mathlib

/-!
OEIS A284815. Finite checks rule out all lengths from 15 through 25. For the last
eight lengths, arithmetic modulo 1001 and 17 reconstructs every unknown digit.
From length 97 onward, only primes in the top three quarters of the modulus range
carry independent digits. A prime supplies the same coefficient at each of its
at most three multiples. This gives a sparse sum and simultaneous congruences.

The small-divisor lemmas below are taken from the merged first reduction,
https://github.com/lefttosolve2/open-math-agents/pull/117430.
-/

-- uses note #488230
-- uses note #488614

namespace OMA.R_oeis_a284815_R2
open OMA.S_oeis_a284815
open Finset

lemma small_remainder {n k m : ℕ} (h : Matches n k) (lo : 2 ≤ m) (hi : m ≤ n+1) :
    k%m < 10 := by
  have j : m-2 < (Nat.digits 10 k).length := by rw [h.1]; omega
  have hh := h.2 (m-2) j
  rw [Nat.sub_add_cancel lo] at hh
  rw [hh]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem j)

/-- All candidates of at least 39 digits must end in zero. -/
lemma zero_last {n k : ℕ} (hn : 39 ≤ n) (h : Matches n k) : k%10=0 := by
  have hk : k ≠ 0 := by intro he; have := h.1; simp [he] at this; omega
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1<10) hk
  have hk' : k/10 ≠ 0 := by
    intro he
    have eq := h.1
    rw [hd,he] at eq
    simp at eq
    omega
  have hd' := Nat.digits_eq_cons_digits_div (by decide : 1<10) hk'
  have h0 := h.2 0 (by rw [h.1]; omega)
  have h1 := h.2 1 (by rw [h.1]; omega)
  simp only [hd,List.getElem_cons_zero] at h0
  simp only [hd,List.getElem_cons_succ,hd',List.getElem_cons_zero] at h1
  have a := small_remainder (m:=30) h (by decide) (by omega)
  have b := small_remainder (m:=40) h (by decide) (by omega)
  have eq30 : k%30=k%10 := by omega
  have eq40 : k%40=k%10 := by omega
  omega

/-- A modulus at least ten and its multiples have identical remainders whenever they occur. -/
lemma equal_remainders {n k d m : ℕ} (h : Matches n k) (hd : 10 ≤ d)
    (dvd : d ∣ m) (hm : 2 ≤ m) (hu : m ≤ n+1) : k%d=k%m := by
  have rr := small_remainder h hm hu
  simpa only [Nat.mod_eq_of_lt (show k%m<d by omega)] using (Nat.mod_mod_of_dvd k dvd).symm

lemma short_divides {n k d : ℕ} (h : Matches n k) (hn : 39 ≤ n)
    (hd : 10 ≤ d) (hu : 4*d ≤ n+1) : d ∣ k := by
  have z := zero_last hn h
  have d30 : 30 ∣ k := Nat.dvd_of_mod_eq_zero ((equal_remainders (d:=10) (m:=30) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have d40 : 40 ∣ k := Nat.dvd_of_mod_eq_zero ((equal_remainders (d:=10) (m:=40) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have common (t : ℕ) (ht : 1 ≤ t) (hv : t ≤ 4) (div : t ∣ k) : t ∣ k%d := by
    have hm := equal_remainders (m:=t*d) h hd (dvd_mul_left d t)
      (by nlinarith) (by nlinarith)
    rw [hm]
    exact (Nat.dvd_mod_iff (dvd_mul_right t d)).mpr div
  have r3 := common 3 (by decide) (by decide) (dvd_trans (by decide : 3 ∣ 30) d30)
  have r4 := common 4 (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 40) d40)
  have r := small_remainder (m:=d) h (by omega) (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

lemma leading_nonzero {n k : ℕ} (h : Matches n k) (hn : 0<n) : k%(n+1) ≠ 0 := by
  have hk : k ≠ 0 := by intro e; have := h.1; simp [e] at this; omega
  have j : n-1 < (Nat.digits 10 k).length := by rw [h.1]; omega
  have hh := h.2 (n-1) j
  rw [show n-1+2=n+1 by omega] at hh
  have last := Nat.getLast_digit_ne_zero 10 hk
  rw [List.getLast_eq_getElem] at last
  simpa only [hh,h.1] using last

private theorem digits_sum (ds : List ℕ) :
    Nat.ofDigits 10 ds = ∑ j ∈ range ds.length, ds[j]?.getD 0 * 10^j := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ']
    simp [pow_succ, mul_sum, Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]

theorem residue_reconstruction {n k : ℕ} (h : Matches n k) :
    k = ∑ j ∈ range n, k%(j+2) * 10^j := by
  calc
    k = Nat.ofDigits 10 (Nat.digits 10 k) := (Nat.ofDigits_digits ..).symm
    _ = _ := by
      rw [digits_sum, h.1]
      apply sum_congr rfl
      intro j hj
      have hj' : j < (Nat.digits 10 k).length := h.1 ▸ mem_range.mp hj
      rw [List.getElem?_eq_getElem hj', h.2 j hj']
      rfl

/-- If the digit for d also occurs at 2d, it is divisible by any common divisor e
of d and k, and is even. Their least common multiple can force it to be zero. -/
private theorem double_divisor {n k d e : ℕ} (h : Matches n k) (hd : 10 ≤ d)
    (hu : 2*d ≤ n+1) (ev : 2 ∣ k) (ed : e ∣ d) (ek : e ∣ k)
    (big : 10 ≤ Nat.lcm e 2) : d ∣ k := by
  have eq := equal_remainders (m:=2*d) h hd (dvd_mul_left d 2) (by omega) hu
  have de : e ∣ k%d := (Nat.dvd_mod_iff ed).mpr ek
  have dt : 2 ∣ k%d := eq ▸ (Nat.dvd_mod_iff (dvd_mul_right 2 d)).mpr ev
  have both := Nat.lcm_dvd de dt
  have bound := small_remainder (m:=d) h (by omega) (by omega)
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) both
  omega

/-- All candidates of length at least 97 are divisible by 16, 25, 27 and 49. -/
theorem mandatory_divisor {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) : 529200 ∣ k := by
  have d16 := short_divides (d:=16) h (by omega) (by decide) (by omega)
  have d18 := short_divides (d:=18) h (by omega) (by decide) (by omega)
  have d20 := short_divides (d:=20) h (by omega) (by decide) (by omega)
  have d21 := short_divides (d:=21) h (by omega) (by decide) (by omega)
  have ev := dvd_trans (by decide : 2 ∣ 16) d16
  have d25 := double_divisor (d:=25) (e:=5) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 5 ∣ 20) d20) (by decide)
  have d27 := double_divisor (d:=27) (e:=9) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 9 ∣ 18) d18) (by decide)
  have d49 := double_divisor (d:=49) (e:=7) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 7 ∣ 21) d21) (by decide)
  exact (show Nat.lcm (Nat.lcm (Nat.lcm 16 25) 27) 49 = 529200 by decide) ▸
    Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d16 d25) d27) d49

private theorem all_short_divide {n k m : ℕ} (h : Matches n k) (hn : 97 ≤ n)
    (hm : 1 ≤ m) (hm' : m ≤ (n+1)/4) : m ∣ k := by
  by_cases hd : 10 ≤ m
  · exact short_divides h (by omega) hd (by omega)
  have finite : ∀ i : Fin 10, 1 ≤ i.val → i.val ∣ 529200 := by decide
  exact dvd_trans (finite ⟨m,by omega⟩ hm) (mandatory_divisor h hn)

/-- Only multiples of primes above (n+1)/4 can carry a nonzero digit. -/
theorem large_prime_support {n k m : ℕ} (h : Matches n k) (hn : 97 ≤ n)
    (hm : 2 ≤ m) (hm' : m ≤ n+1) (nz : k%m ≠ 0) :
    ∃ p, p.Prime ∧ (n+1)/4 < p ∧ p ∣ m := by
  have large : (n+1)/4 < m := by
    by_contra! small
    exact nz (Nat.mod_eq_zero_of_dvd (all_short_divide h hn (by omega) small))
  have ex : ∃ d : ℕ, 10 ≤ d ∧ d ∣ m := ⟨m,by omega,dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd, dvd⟩ : 10 ≤ d ∧ d ∣ m := Nat.find_spec ex
  have eq := equal_remainders h hd dvd hm hm'
  have threshold : (n+1)/4 < d := by
    by_contra! small
    exact nz (eq.symm.trans (Nat.mod_eq_zero_of_dvd (all_short_divide h hn (by omega) small)))
  refine ⟨d, ?_, threshold, dvd⟩
  by_contra bad
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ d)).mp bad
  have bound (z : ℕ) (hz : z < d) (hzd : z ∣ d) : z ≤ 9 := by
    by_contra! hz'
    exact Nat.find_min ex hz ⟨by omega,dvd_trans hzd dvd⟩
  have ha' := bound a ha ⟨b,hab.symm⟩
  have hb' := bound b hb ⟨a,by rw [← hab,Nat.mul_comm]⟩
  have cert : ∀ a b : Fin 10, 10 ≤ a.val*b.val → 10 ≤ Nat.gcd (a.val*b.val) 529200 := by decide
  have low : 10 ≤ Nat.gcd d 529200 := hab ▸ cert ⟨a,by omega⟩ ⟨b,by omega⟩ (hab ▸ hd)
  have gd : Nat.gcd d 529200 ∣ k%d := (Nat.dvd_mod_iff (Nat.gcd_dvd_left ..)).mpr
    (dvd_trans (Nat.gcd_dvd_right ..) (mandatory_divisor h hn))
  rw [eq] at gd
  have lt := small_remainder h hm hm'
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) gd
  omega

/-- The nonzero leading digit forces n+1 to be p, 2p or 3p. -/
theorem leading_shape {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) :
    ∃ p, p.Prime ∧ (n+1=p ∨ n+1=2*p ∨ n+1=3*p) := by
  obtain ⟨p,hp,big,t,e⟩ := large_prime_support h hn (by omega) le_rfl (leading_nonzero h (by omega))
  have ht : t < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  refine ⟨p,hp,?_⟩
  interval_cases t <;> simp_all [Nat.mul_comm]

private theorem unique_large {n m p q : ℕ} (hn : 97 ≤ n) (hm : 2 ≤ m) (hN : m ≤ n+1)
    (hp : p.Prime) (hq : q.Prime) (hpl : (n+1)/4 < p) (hql : (n+1)/4 < q)
    (dp : p ∣ m) (dq : q ∣ m) : q = p := by
  obtain ⟨t, rfl⟩ := dp
  have ht : t < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have ht' : 0 < t := by by_contra! h; simp [show t = 0 by omega] at hm
  rcases hq.dvd_mul.mp dq with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  · have := Nat.le_of_dvd ht' h
    omega

private theorem fixed_residue {n k : ℕ} (h : Matches n k) (L : ℕ)
    (divs : ∀ j < n, j+2 ∣ L) :
    (∑ j ∈ range n, (k%L)%(j+2) * 10^j) % L = k%L := by
  apply congrArg (fun x => x % L)
  calc
    _ = ∑ j ∈ range n, k%(j+2) * 10^j := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.mod_mod_of_dvd k (divs _ (mem_range.mp hj))]
    _ = k := (residue_reconstruction h).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Only three classes modulo 240 satisfy the low-digit congruence and have a
nonzero leading digit below ten. Each class has 3003 lifts modulo 720720. -/
theorem no_fifteen (k : ℕ) (h : Matches 15 k) : False := by
  have form := residue_reconstruction h
  norm_num [sum_range_succ] at form
  have low : k%80 = (k%2 + k%3*10 + k%4*100 + k%5*1000)%80 := by omega
  have allowed : ∀ b : Fin 240,
      b.val%80 = (b.val%2 + b.val%3*10 + b.val%4*100 + b.val%5*1000)%80 →
      b.val%16 ≠ 0 → b.val%16 < 10 → b.val ∈ ([20,130,161] : List ℕ) := by decide +kernel
  have nz := leading_nonzero h (by decide)
  have dig := small_remainder (m := 16) h (by decide) (by decide)
  have classes := allowed ⟨k%240, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at classes
  have hb := classes low nz dig
  let r := k%720720
  have rb : r%240 ∈ ([20,130,161] : List ℕ) := by
    simpa only [r, Nat.mod_mod_of_dvd k (by decide : 240 ∣ 720720)] using hb
  have hr : r < 720720 := Nat.mod_lt _ (by decide)
  let s : Fin 3003 := ⟨r/240, by omega⟩
  have finite : ∀ i : Fin 3003, ([20,130,161] : List ℕ).all (fun b =>
      let v := i.val*240+b
      decide ((∑ j ∈ range 15, v%(j+2)*10^j) % 720720 ≠ v)) = true := by decide +kernel
  have bad := of_decide_eq_true ((List.all_eq_true.mp (finite s)) (r%240) rb)
  change (∑ j ∈ range 15, (s.val*240+r%240)%(j+2)*10^j) %720720 ≠ s.val*240+r%240 at bad
  rw [show s.val*240+r%240=r by dsimp [s]; omega] at bad
  apply bad (fixed_residue h 720720 ?_)
  intro j hj
  interval_cases j <;> decide

set_option maxHeartbeats 4000000 in
/-- The extra digit at modulus 17 is recovered modulo 11; at modulus 18 it is already known. -/
theorem no16_17 (long : Bool) (k : ℕ) (h : Matches (if long then 17 else 16) k) : False := by
  let base (r : ℕ) :=
    r%2 + r%3*10 + r%4*100 + r%5*1000 + r%6*10000 +
      r%7*100000 + r%8*1000000 + r%9*10000000 + r%10*100000000 +
      r%11*1000000000 + r%12*10000000000 + r%13*100000000000 +
      r%14*1000000000000 + r%15*10000000000000 + r%16*100000000000000

  have base_sum (r : ℕ) : base r = ∑ j ∈ range 15, r%(j+2)*10^j := by
    norm_num [base, sum_range_succ]

  let value (long : Bool) (r d : ℕ) :=
    base r + d*10^15 + if long then r%18*10^16 else 0

  let rejected (long : Bool) (r d : ℕ) : Bool :=
    let v := value long r d
    decide ((if long then r%18 else d) = 0 ∨ v%720720 ≠ r ∨ v%17 ≠ d)

  -- Modulo 11, the coefficients of the new digits are minus one and one.
  let guess (long : Bool) (r : ℕ) :=
    (base r % 11 + (if long then r%18 else 0) + 11 - r%11)%11

  let test (i : ℕ) : Bool :=
    ([0,20,130,161] : List ℕ).all (fun b =>
      let r := i*240+b
      rejected false r (guess false r) && rejected true r (guess true r))

  let block (c : ℕ) : Bool := (List.range 32).all (fun t => test (c*32+t))

  have blocks (c : Fin 94) : block c.val = true := by
    dsimp only [block, test, rejected, guess, value, base]
    fin_cases c <;> decide +kernel

  have table (i : Fin 3003) : test i.val = true := by
    let c : Fin 94 := ⟨i.val/32, by have := i.isLt; omega⟩
    have b := (List.all_eq_true.mp (blocks c)) (i.val%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : c.val*32 + i.val%32 = i.val := by dsimp [c]; omega
    simpa only [eq] using b
  let r := k%720720
  have divs : ∀ j : Fin 15, j.val+2 ∣ 720720 := by decide
  have base_eq : base r = base k := by
    rw [base_sum, base_sum]
    apply sum_congr rfl
    intro j hj
    rw [show r%(j+2) = k%(j+2) from Nat.mod_mod_of_dvd k (divs ⟨j,mem_range.mp hj⟩)]
  have rem18 : r%18=k%18 := Nat.mod_mod_of_dvd k (by decide)
  have shape := residue_reconstruction h
  have rep : k = value long r (k%17) := by
    cases long
    · change k = ∑ j ∈ range (15+1), k%(j+2)*10^j at shape
      rw [sum_range_succ] at shape
      change k = base r + k%17*10^15 + 0
      rw [base_eq, base_sum k, add_zero]
      exact shape
    · change k = ∑ j ∈ range ((15+1)+1), k%(j+2)*10^j at shape
      rw [sum_range_succ, sum_range_succ] at shape
      change k = base r + k%17*10^15 + r%18*10^16
      rw [base_eq, base_sum k, rem18]
      exact shape
  have low : k%80 = (k%2 + k%3*10 + k%4*100 + k%5*1000)%80 := by
    cases long <;> norm_num [sum_range_succ] at shape <;> omega
  have classes : ∀ b : Fin 240,
      b.val%80 = (b.val%2 + b.val%3*10 + b.val%4*100 + b.val%5*1000)%80 →
      b.val%16 < 10 → b.val ∈ ([0,20,130,161] : List ℕ) := by decide +kernel
  have digs := small_remainder h (m:=16) (by decide) (by cases long <;> decide)
  have hc := classes ⟨k%240,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at hc
  have hb : r%240 ∈ ([0,20,130,161] : List ℕ) := by
    simpa only [r, Nat.mod_mod_of_dvd k (by decide : 240 ∣ 720720)] using hc low digs
  have hr : r < 720720 := Nat.mod_lt _ (by decide)
  let i : Fin 3003 := ⟨r/240, by omega⟩
  have hi : i.val*240+r%240 = r := by dsimp [i]; omega
  have dig17 := small_remainder h (m:=17) (by decide) (by cases long <;> decide)
  have rem11 : r%11=k%11 := Nat.mod_mod_of_dvd k (by decide)
  have plus : (k+k%17)%11 = (base r + (if long then r%18 else 0))%11 := by
    calc
      _ = (value long r (k%17) + k%17)%11 := congrArg (fun x => (x+k%17)%11) rep
      _ = _ := by cases long <;> simp [value] <;> omega
  have guessed : guess long r = k%17 := by
    unfold guess
    rw [rem11]
    omega
  have both := (List.all_eq_true.mp (table i)) (r%240) hb
  rw [hi] at both
  simp only [Bool.and_eq_true] at both
  have dt : rejected long r (guess long r) = true := by
    cases long
    · exact both.1
    · exact both.2
  rw [guessed] at dt
  have bad := of_decide_eq_true dt
  change (if long then r%18 else k%17)=0 ∨ value long r (k%17)%720720 ≠ r ∨
    value long r (k%17)%17 ≠ k%17 at bad
  rw [← rep] at bad
  have nz := leading_nonzero h (by cases long <;> decide)
  rcases bad with zero | mod1 | mod2
  · cases long
    · exact nz zero
    · exact nz (rem18 ▸ zero)
  · exact mod1 rfl
  · exact mod2 rfl

namespace Lengths18To25

private theorem low_four {n k : ℕ} (h : Matches n k) (hn : 4 ≤ n) :
    k ≡ k%2+k%3*10+k%4*100+k%5*1000 [MOD 10000] := by
  let f (j : ℕ) := k%(j+2)*10^j
  have eq : k = (∑ j ∈ range 4, f j) + ∑ j ∈ range (n-4), f (4+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le hn]
    exact residue_reconstruction h
  have hd : 10000 ∣ ∑ j ∈ range (n-4), f (4+j) := by
    apply Finset.dvd_sum
    intro j _
    dsimp [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change k%10000 = _
  calc
    _ = _ := congrArg (fun x => x%10000) eq
    _ = _ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      norm_num [f, sum_range_succ]

set_option maxHeartbeats 6000000 in
private theorem no_match {t k : ℕ} (ht : t < 8) (h : Matches (18+t) k) : False := by
  /- Every digit except the ones at moduli 17, 19 and 23. The digit for modulus
  25, when present, is determined by the two least significant decimal places. -/
  let known (t r : ℕ) : ℕ :=
    r%2 + r%3*10 + r%4*10^2 + r%5*10^3 + r%6*10^4 + r%7*10^5 +
    r%8*10^6 + r%9*10^7 + r%10*10^8 + r%11*10^9 + r%12*10^10 +
    r%13*10^11 + r%14*10^12 + r%15*10^13 + r%16*10^14 + r%18*10^16 +
    (if 1 ≤ t then r%20*10^18 else 0) +
    (if 2 ≤ t then r%21*10^19 else 0) +
    (if 3 ≤ t then r%22*10^20 else 0) +
    (if 5 ≤ t then r%24*10^22 else 0) +
    (if 6 ≤ t then (r%2 + r%3*10)%25*10^23 else 0) +
    (if 7 ≤ t then r%26*10^24 else 0)

  /- If a, b and c are the missing digits, this is a + 100b + c. -/
  let code (w r : ℕ) := (w%1001 + 1001 - r%1001)%1001

  /- Recover c by inverting 12 modulo 17. -/
  let third (w z : ℕ) := (10*(z%100%17 + 17 - (w+10^15*z)%17))%17

  let checked (t r : ℕ) : Bool :=
    let w := known t r
    let z := code w r
    let c := third w z
    let v := w + 10^15*(z+999999*c)
    decide (18 < z%100 ∨ 9 < z/100 ∨ 9 < c ∨ z%100 < c ∨ 9 < z%100-c ∨
      (t < 4 ∧ c ≠ 0) ∨ v = 0 ∨ v%720720 ≠ r ∨ v%17 ≠ z%100-c ∨
      v%19 ≠ z/100 ∨ (4 ≤ t ∧ v%23 ≠ c))

  let short (r : ℕ) :=
    ([11,12,13,14,15,16,18] : List ℕ).all (fun m => decide (r%m < 10))

  let test (i : ℕ) : Bool :=
    ([0,20,130,161] : List ℕ).all (fun b =>
      let r := i*240+b
      !short r || (List.range 8).all (fun t => checked t r))

  let block (c : ℕ) : Bool := (List.range 32).all (fun j => test (c*32+j))

  have blocks (b : Fin 94) : block b.val = true := by
    dsimp only [block,test,short,checked,known,code,third]
    fin_cases b <;> decide +kernel

  have table {r t : ℕ} (hr : r < 720720)
      (hb : r%240 ∈ ([0,20,130,161] : List ℕ)) (hs : short r = true)
      (ht : t < 8) : checked t r = true := by
    let i := r/240
    let b : Fin 94 := ⟨i/32, by dsimp [i]; omega⟩
    have sub := (List.all_eq_true.mp (blocks b)) (i%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : b.val*32 + i%32 = i := by dsimp [b]; omega
    rw [eq] at sub
    have got := (List.all_eq_true.mp sub) (r%240) hb
    rw [show i*240+r%240 = r by dsimp [i]; omega] at got
    dsimp only at got
    rw [hs] at got
    simp only [Bool.not_true, Bool.false_or] at got
    exact (List.all_eq_true.mp got) t (List.mem_range.mpr ht)

  have expansion {t k : ℕ} (ht : t < 8) (lo : k%25=(k%2 + k%3*10)%25) :
      (∑ j ∈ range (18+t), k%(j+2)*10^j) = known t k +
        10^15*(k%17+100*(k%19)+(if 4 ≤ t then k%23 else 0)+999999*(if 4 ≤ t then k%23 else 0)) := by
    interval_cases t <;> norm_num [sum_range_succ,known] <;> try rw [lo]
    all_goals ring

  have low_mod25 (k : ℕ)
      (low : k%25=(k%2+k%3*10+k%4*100+k%5*1000)%25) : k%25=(k%2 + k%3*10)%25 := by
    calc
      _ = _ := low
      _ = ((k%2+k%3*10) + 25*(4*(k%4)+40*(k%5)))%25 := by congr 1; ring
      _ = _ := by simp

  have recover_code {k w z : ℕ} (bound : z < 1001) (hm : (k+z)%1001=w%1001) :
      code w k = z := by
    unfold code
    omega

  have split_code {a b c : ℕ} (ha : a < 10) (hc : c < 10) :
      (a+100*b+c)%100 = a+c ∧ (a+100*b+c)/100=b := by omega

  let r := k%720720
  let c := if 4 ≤ t then k%23 else 0
  let z := k%17 + 100*(k%19) + c
  let w := known t r
  have rem (m : ℕ) (hm : m ∣ 720720) : r%m = k%m := Nat.mod_mod_of_dvd k hm
  have known_eq : w = known t k := by
    unfold w known
    simp only [rem _ (by decide : 2 ∣ 720720), rem _ (by decide : 3 ∣ 720720),
      rem _ (by decide : 4 ∣ 720720), rem _ (by decide : 5 ∣ 720720),
      rem _ (by decide : 6 ∣ 720720), rem _ (by decide : 7 ∣ 720720),
      rem _ (by decide : 8 ∣ 720720), rem _ (by decide : 9 ∣ 720720),
      rem _ (by decide : 10 ∣ 720720), rem _ (by decide : 11 ∣ 720720),
      rem _ (by decide : 12 ∣ 720720), rem _ (by decide : 13 ∣ 720720),
      rem _ (by decide : 14 ∣ 720720), rem _ (by decide : 15 ∣ 720720),
      rem _ (by decide : 16 ∣ 720720), rem _ (by decide : 18 ∣ 720720),
      rem _ (by decide : 20 ∣ 720720), rem _ (by decide : 21 ∣ 720720),
      rem _ (by decide : 22 ∣ 720720), rem _ (by decide : 24 ∣ 720720),
      rem _ (by decide : 26 ∣ 720720)]
  have low := low_four h (by omega)
  have low25 : k%25=(k%2 + k%3*10)%25 := by
    exact low_mod25 k (low.of_dvd (by decide : 25 ∣ 10000))
  have rep : k = w + 10^15*(z+999999*c) := by
    rw [known_eq]
    exact (residue_reconstruction h).trans (expansion ht low25)
  have dig17 := small_remainder (m:=17) h (by decide) (by omega)
  have dig19 := small_remainder (m:=19) h (by decide) (by omega)
  have dig23 : c < 10 := by
    dsimp [c]
    split_ifs with hc
    · exact small_remainder (m:=23) h (by decide) (by omega)
    · decide
  have hzsmall : z < 1001 := by dsimp [z]; omega
  obtain ⟨zlo,zhi⟩ : z%100 = k%17 + c ∧ z/100 = k%19 := split_code dig17 dig23
  have mod1 : (k+z)%1001 = w%1001 := by
    calc
      _ = (w+10^15*(z+999999*c)+z)%1001 := congrArg (fun x => (x+z)%1001) rep
      _ = (w + 1001*(999000999001*z+999000000000000000*c))%1001 := by congr 1; ring
      _ = _ := by simp
  have hz : code w r = z := by
    unfold code
    rw [rem 1001 (by decide)]
    exact recover_code hzsmall mod1
  have mod2 : ((w+10^15*z)%17+12*c)%17 = z%100%17 := by
    calc
      _ = (w+10^15*z+12*c)%17 := Nat.mod_add_mod ..
      _ = (w+10^15*(z+999999*c)+c)%17 := by
        have eq : w+10^15*(z+999999*c)+c = (w+10^15*z+12*c) + 17*(58823470588235294117*c) := by ring
        rw [eq]; simp
      _ = (k+c)%17 := congrArg (fun x => (x+c)%17) rep.symm
      _ = _ := by rw [zlo, Nat.mod_add_mod]
  have hc : third w z = c := by
    unfold third
    rw [← mod2]
    have inv : ∀ a d : Fin 17, (10*((a.val+12*d.val)%17+17-a.val))%17 = d.val := by decide +kernel
    exact inv ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨c,by omega⟩
  have rsmall : r < 720720 := Nat.mod_lt _ (by decide)
  have classes : ∀ b : Fin 240, b.val%80 = (b.val%2+b.val%3*10+b.val%4*100+b.val%5*1000)%80 →
      b.val%16 < 10 → b.val ∈ ([0,20,130,161] : List ℕ) := by decide +kernel
  have classk := classes ⟨k%240,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at classk
  have hb : r%240 ∈ ([0,20,130,161] : List ℕ) := by
    rw [rem 240 (by decide)]
    exact classk (low.of_dvd (by decide : 80 ∣ 10000)) (small_remainder h (by decide) (by omega))
  have hs : short r = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have dm : ∀ a ∈ ([11,12,13,14,15,16,18] : List ℕ), a ∣ 720720 := by decide
    rw [rem m (dm m hm)]
    apply decide_eq_true
    have bounds : ∀ a ∈ ([11,12,13,14,15,16,18] : List ℕ), 2 ≤ a ∧ a ≤ 18 := by decide
    obtain ⟨hl,hu⟩ := bounds m hm
    exact small_remainder h hl (by omega)
  have b := table rsmall hb hs ht
  change decide (18 < (code w r)%100 ∨ 9 < (code w r)/100 ∨ 9 < third w (code w r) ∨
    (code w r)%100 < third w (code w r) ∨ 9 < (code w r)%100 - third w (code w r) ∨
    (t < 4 ∧ third w (code w r) ≠ 0) ∨ w+10^15*(code w r+999999*third w (code w r))=0 ∨
    (w+10^15*(code w r+999999*third w (code w r)))%720720≠r ∨
    (w+10^15*(code w r+999999*third w (code w r)))%17≠(code w r)%100-third w (code w r) ∨
    (w+10^15*(code w r+999999*third w (code w r)))%19≠(code w r)/100 ∨
    (4 ≤ t ∧ (w+10^15*(code w r+999999*third w (code w r)))%23≠third w (code w r))) = true at b
  rw [hz, hc, ← rep, zlo, zhi] at b
  have bad := of_decide_eq_true b
  have nz : k ≠ 0 := by
    intro e
    have len := h.1
    simp [e] at len
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 18) (Nat.le_add_right 18 t))) len
  have cr : t < 4 → c = 0 := fun hh => if_neg (by omega)
  have cl : 4 ≤ t → c = k%23 := fun hh => if_pos hh
  simp only [Nat.add_sub_cancel] at bad
  rcases bad with bad | bad | bad | bad | bad | ⟨ht',hc'⟩ | bad | bad | bad | bad | ⟨ht',hc'⟩
  · exact (Nat.not_lt_of_ge (Nat.add_le_add (Nat.le_of_lt_succ dig17) (Nat.le_of_lt_succ dig23))) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig19)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig23)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_add_left _ _)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig17)) bad
  · exact hc' (cr ht')
  · exact nz bad
  · exact bad rfl
  · exact bad rfl
  · exact bad rfl
  · exact hc' (cl ht').symm

theorem lengths_18_through_25 {n k : ℕ} (lo : 18 ≤ n) (hi : n ≤ 25) : ¬ Matches n k := by
  intro h
  obtain ⟨t, rfl⟩ : ∃ t, n = 18+t := ⟨n-18,by omega⟩
  exact no_match (by omega) h

end Lengths18To25

/-- Bounded fixed-point test modulo the least common multiple of the digit moduli. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → n < 97 →
    let L := (Icc 2 (n+1)).lcm id
    ∀ r < L, (∀ j < n, r%(j+2) < 10) → 0 < r%(n+1) →
      (∑ j ∈ range n, r%(j+2) * 10^j) % L ≠ r

/-- One unknown digit per large prime, occurring only at its multiples. All other
digit moduli divide the sparse sum. The two small cofactors constrain the digit. -/
def H2 : Prop :=
  ∀ n : ℕ, 97 ≤ n →
    let N := n+1
    let P := (Ioc (N/4) N).filter Nat.Prime
    let Z := (Icc 2 N).filter (fun m => ∀ p ∈ P, ¬p ∣ m)
    ∀ a : ℕ → ℕ, (∀ p ∈ P, a p < 10) →
      let K := ∑ p ∈ P, a p * ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j
      (∃ p ∈ P, p ∣ N ∧ 0 < a p) →
      Z.lcm id ∣ K →
      (∀ p ∈ P, K % p = a p) →
      (∀ p ∈ P, ∀ t : ℕ, 2 ≤ t → t ≤ 3 → t*p ≤ N → t ∣ a p) →
      False

theorem small_case {n k : ℕ} (hs : H1) (hn : 26 ≤ n) (hu : n < 97)
    (h : Matches n k) : False := by
  let L := (Icc 2 (n+1)).lcm id
  have hpos : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by
    intro m hm
    exact Nat.ne_of_gt (by have := (mem_Icc.mp hm).1; change 0 < m; omega)))
  have rem (m : ℕ) (hl : 2 ≤ m) (hi : m ≤ n+1) : (k%L)%m = k%m :=
    Nat.mod_mod_of_dvd k (dvd_lcm (f := id) (mem_Icc.mpr ⟨hl,hi⟩))
  apply hs n hn hu (k%L) (Nat.mod_lt _ hpos)
  · intro j hj
    rw [rem _ (by omega) (by omega)]
    exact small_remainder h (by omega) (by omega)
  · rw [rem _ (by omega) le_rfl]
    exact Nat.pos_of_ne_zero (leading_nonzero h (by omega))
  · congr 1
    calc
      _ = ∑ j ∈ range n, k%(j+2)*10^j := by
        apply sum_congr rfl
        intro j hj
        rw [rem _ (by omega) (by have := mem_range.mp hj; omega)]
      _ = k := (residue_reconstruction h).symm

private theorem large_case {n k : ℕ} (hs : H2) (hn : 97 ≤ n) (h : Matches n k) : False := by
  let P := (Ioc ((n+1)/4) (n+1)).filter Nat.Prime
  have spec {p : ℕ} (hp : p ∈ P) : (n+1)/4 < p ∧ p ≤ n+1 ∧ p.Prime := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hp⟩
  have support {m : ℕ} (hm : 2 ≤ m) (hN : m ≤ n+1) (nz : k%m ≠ 0) :
      ∃ p ∈ P, p ∣ m := by
    obtain ⟨p, hp, hl, dvd⟩ := large_prime_support h hn hm hN nz
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, le_trans (Nat.le_of_dvd (by omega) dvd) hN⟩,hp⟩,dvd⟩
  have site {j : ℕ} (hj : j < n) :
      (∑ p ∈ P, if p ∣ j+2 then k%p else 0) = k%(j+2) := by
    by_cases ex : ∃ p ∈ P, p ∣ j+2
    · obtain ⟨p,hp,dp⟩ := ex
      obtain ⟨hl,_,hprime⟩ := spec hp
      rw [sum_eq_single p]
      · rw [if_pos dp]
        exact equal_remainders h (by omega) dp (by omega) (by omega)
      · intro q hq ne
        apply if_neg
        intro dq
        exact ne (unique_large hn (by omega) (by omega) hprime (spec hq).2.2 hl (spec hq).1 dp dq)
      · simp [hp]
    · have zero : k%(j+2) = 0 := by
        by_contra bad
        exact ex (support (by omega) (by omega) bad)
      rw [zero]
      exact sum_eq_zero (fun p hp => if_neg (fun hd => ex ⟨p,hp,hd⟩))
  have value : (∑ p ∈ P, (k%p) * ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j) = k := by
    simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans (residue_reconstruction h).symm
    intro j hj
    rw [← site (mem_range.mp hj), sum_mul]
    simp [ite_mul]
  have hadmissible : ∀ p ∈ P, k%p < 10 := by
    intro p hp
    obtain ⟨hl, hu, _⟩ := spec hp
    exact small_remainder h (by omega) hu
  have attack := hs n hn (fun p => k%p) hadmissible
  change (∃ p ∈ P, p ∣ n+1 ∧ 0 < k%p) → _ at attack
  rw [value] at attack
  apply attack
  · have nz := leading_nonzero h (by omega)
    obtain ⟨p, hp, dp⟩ := support (by omega) le_rfl nz
    refine ⟨p, hp, dp, ?_⟩
    have := (spec hp).1
    rw [equal_remainders h (by omega : 10 ≤ p) dp (by omega) le_rfl]
    exact Nat.pos_of_ne_zero nz
  · apply Finset.lcm_dvd
    intro m hm
    obtain ⟨hb, no⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    change m ∣ k
    apply Nat.dvd_of_mod_eq_zero
    by_contra bad
    obtain ⟨p,hp,dp⟩ := support hl hu bad
    exact no p hp dp
  · exact fun _ _ => rfl
  · intro p hp t hl hu ht
    have := (spec hp).1
    have htp : 2 ≤ t*p := by simpa using Nat.mul_le_mul hl (show 1 ≤ p by omega)
    rw [equal_remainders h (by omega : 10 ≤ p) (dvd_mul_left p t) htp ht]
    exact (Nat.dvd_mod_iff (dvd_mul_right t p)).mpr (all_short_divide h hn (by omega) (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284815.main := by
  intro small large n hn k h
  by_cases first : n = 15
  · subst n
    exact no_fifteen k h
  by_cases next : n = 16
  · subst n
    exact no16_17 false k h
  by_cases last : n = 17
  · subst n
    exact no16_17 true k h
  by_cases firstEight : n ≤ 25
  · exact Lengths18To25.lengths_18_through_25 (by omega) firstEight h
  by_cases hu : n < 97
  · exact small_case small (by omega) hu h
  · exact large_case large (by omega) h

end OMA.R_oeis_a284815_R2
