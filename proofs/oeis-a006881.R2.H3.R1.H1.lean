import OMAReductions.R_oeis_a006881_R2_H3_R1
import Mathlib

/-!
# Step oeis-a006881.R2.H3.R1.H1

For `n` with `100000 < n ≤ 10^8`, `n % 4 = 2` and `3 ∣ n` write `m = n / 3`. Then
`33334 ≤ m ≤ 33333333`, and any Goldbach split `m = q + r` with primes `q, r ≠ 3`
gives `n = 3q + 3r`, a sum of two squarefree semiprimes. We find the split with a kernel
bit sieve over the progressions `6i+5` and `6i+1` in blocks of 1,700,000. A small
summand `q < 1000` always suffices:

* `m ≡ 4 (mod 6)`: `q ≡ 5`, `r ≡ 5 (mod 6)`;
* `m ≡ 0 (mod 6)`: `q ≡ 1`, `r ≡ 5 (mod 6)`;
* `m ≡ 2 (mod 6)`: `q ≡ 1`, `r ≡ 1 (mod 6)`.

The sieve infrastructure (`comb`, `teeth`, `mark`, `strike`, `band`, `prime_at`) is adapted
from the FiveModSix proof of oeis-a006881.R2.H1.R1.H3:
https://github.com/lefttosolve2/open-math-agents/pull/326268 (credit @jmillertasirio).
-/

namespace A6881H1

private def comb (d k : ℕ) : ℕ := ((1 <<< (k*d)) - 1) / ((1 <<< d) - 1)

private theorem comb_mul {d : ℕ} (_hd : 0 < d) (k : ℕ) :
    comb d k * (2^d - 1) = 2^(k*d) - 1 := by
  have h : 2^d - 1 ∣ 2^(k*d) - 1 := by
    rw [Nat.mul_comm k, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
  simp only [comb, Nat.one_shiftLeft, Nat.div_mul_cancel h]

private theorem comb_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    comb d (k+1) = (comb d k <<< d) ||| 1 := by
  have hp : 1 < 2^d := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne'
  rw [← Nat.shiftLeft_add_eq_or_of_lt hp, Nat.shiftLeft_eq]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d - 1 by omega)
  rw [comb_mul hd, Nat.succ_mul, pow_add, add_mul, one_mul, Nat.mul_right_comm, comb_mul hd]
  have : 0 < 2^(k*d) := by positivity
  rw [Nat.sub_mul, one_mul]
  have h := Nat.mul_le_mul_right (2^d) this
  change 1 * 2^d ≤ _ at h
  rw [one_mul] at h
  omega

private theorem teeth {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (comb d k).testBit i = true ↔ d ∣ i ∧ i < k*d := by
  induction k generalizing i with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.succ_mul]
    constructor
    · rintro (⟨h,hdi,hlt⟩|rfl)
      · exact ⟨(Nat.dvd_sub_iff_left h (dvd_refl d)).mp hdi,by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨hdi,hi⟩
      by_cases hz : i = 0
      · exact Or.inr hz
      have h := Nat.le_of_dvd (by omega : 0 < i) hdi
      exact Or.inl ⟨h,Nat.dvd_sub hdi (dvd_refl _),by omega⟩

private def line (N d : ℕ) := comb d (N/d+1) <<< (2*d)

private theorem line_bit {N i d : ℕ} (hi : i < N) (hd : 0 < d) :
    (line N d).testBit i = true ↔ 2*d ≤ i ∧ d ∣ i := by
  rw [line, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, teeth hd]
  have ht : N < (N/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have h2 : d ∣ 2*d := dvd_mul_left _ _
  constructor
  · rintro ⟨h,hdi,-⟩
    exact ⟨h,(Nat.dvd_sub_iff_left h h2).mp hdi⟩
  · rintro ⟨h,hdi⟩
    exact ⟨h,Nat.dvd_sub hdi h2,by omega⟩

private def sieve (N : ℕ) : ℕ → ℕ :=
  Nat.rec 3 (fun i a => if Nat.beq (a &&& (1 <<< (i+2))) 0 then a ||| line N (i+2) else a)

private theorem sieve_succ (N k : ℕ) :
    sieve N (k+1) = if Nat.beq (sieve N k &&& (1 <<< (k+2))) 0 then
      sieve N k ||| line N (k+2) else sieve N k := rfl

private theorem survives {N i : ℕ} (hi : i < N) (hp : i.Prime) (k : ℕ) :
    (sieve N k).testBit i = false := by
  induction k with
  | zero =>
    have h : 2^2 ≤ 2^i := Nat.pow_le_pow_right (by decide) hp.two_le
    exact Nat.testBit_lt_two_pow (show 3 < 2^i by omega)
  | succ k ih =>
    rw [sieve_succ]
    split
    · rw [Nat.testBit_or, ih, Bool.false_or, Bool.eq_false_iff, ne_eq, line_bit hi (by omega)]
      rintro ⟨hle,hd⟩
      have := (Nat.prime_def_lt.mp hp).2 (k+2) (by omega) hd
      omega
    · exact ih

private theorem crossed {N i : ℕ} (hi : i < N) (h2 : 2 ≤ i) (hc : ¬ i.Prime)
    (k : ℕ) (h : i.minFac ≤ k+1) : (sieve N k).testBit i = true := by
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := hp.two_le
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sieve_succ]
    by_cases prev : i.minFac ≤ k+1
    · split <;> simp [ih prev]
    have he : k+2 = i.minFac := by omega
    have hmul := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.minFac_le_div (by omega) hc)
    have hle := (Nat.mul_le_mul_right i.minFac hd).trans hmul
    have hb := survives (show i.minFac < N by omega) hp k
    have ht : (sieve N k &&& (1 <<< (k+2))) = 0 := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow, he, hb]
      simp
    rw [if_pos (Nat.beq_eq.mpr ht), Nat.testBit_or, Bool.or_eq_true]
    right
    rw [he, line_bit hi hp.pos]
    exact ⟨hle,Nat.minFac_dvd i⟩

private def bits (N k : ℕ) := ((1 <<< N) - 1) ^^^ (sieve N k % (1 <<< N))

private def Correct (a N : ℕ) := ∀ i, 2 ≤ i → i < N → (a.testBit i = true ↔ i.Prime)

private theorem bits_ok (N k : ℕ) (hlen : N ≤ (k+2)^2) : Correct (bits N k) N := by
  intro i h2 hi
  have hbit : ((1 <<< N : ℕ) - 1).testBit i = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  rw [bits, Nat.testBit_xor, hbit, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hi,
    Bool.true_and]
  by_cases hp : i.Prime
  · simp [hp, survives hi hp k]
  · have hk : i.minFac ≤ k+1 := by
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      by_contra! hn
      have hm := Nat.pow_le_pow_left (show k+2 ≤ i.minFac by omega) 2
      omega
    simp [hp,crossed hi h2 hp k hk]

private def small := eval% bits 10001 100
private def mark (p : ℕ) := Nat.beq (small &&& (1 <<< p)) 0 == false

private theorem mark_ok {p : ℕ} (h : p < 10001) : mark p = true ↔ p.Prime := by
  by_cases h2 : 2 ≤ p
  · have eq : small = bits 10001 100 := by decide +kernel
    have ht := bits_ok 10001 100 (by decide) p h2 h
    rw [mark, eq, Nat.one_shiftLeft, Nat.and_two_pow, ← ht]
    cases (bits 10001 100).testBit p <;> simp
    rw [← Bool.not_eq_true,Nat.beq_eq]
    positivity
  · rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl <;> decide +kernel

private theorem not_dvd_six {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) : ¬p ∣ 6 := by
  rw [show 6 = 2*3 by decide,hp.dvd_mul]
  rintro (h|h)
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

private theorem mod_six {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) : p%6 = 1 ∨ p%6 = 5 := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : ¬3 ∣ p := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp dv
    omega
  omega

/-- Block width: 1,700,000 positions plus 170 positions of overlap (shifts are < 170). -/
private def W : ℕ := 1700170

/-! ### The progression `6i+5` -/

private def offset5 (p : ℕ) := if Nat.beq (p%6) 1 then (p+5)/6 else (5*p+5)/6

private def strike5 (b p : ℕ) :=
  let s := comb p (W/p+2) >>> ((b+offset5 p)%p)
  let z := (p+1)/6-b
  (s >>> z) <<< z

private def sweep5 (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => if mark (i+5) then a ||| strike5 b (i+5) else a)

private def band5 (b : ℕ) := ((1 <<< W) - 1) ^^^ sweep5 b 5796

private theorem strike5_ok {b j p : ℕ} (hj : j < W) (hp : p.Prime) (hl : 5 ≤ p)
    (hlt : p < 6*(b+j)+5) (hd : p ∣ 6*(b+j)+5) :
    (strike5 b p).testBit j = true := by
  have pos := hp.pos
  have h6 := not_dvd_six hp hl
  have mod := mod_six hp hl
  have ha : p ∣ 6*(b+offset5 p+j) := by
    unfold offset5
    split
    next he =>
      have := Nat.beq_eq.mp he
      rw [show 6*(b+(p+5)/6+j) = 6*(b+j)+5+p by omega]
      exact dvd_add hd (dvd_refl _)
    next he =>
      have : p%6 ≠ 1 := fun e => he (Nat.beq_eq.mpr e)
      rw [show 6*(b+(5*p+5)/6+j) = 6*(b+j)+5+5*p by omega]
      exact dvd_add hd (dvd_mul_left _ _)
  have hv := (hp.dvd_mul.mp ha).resolve_left h6
  have hk : W < (W/p+1)*p := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have h0 : (p+1)/6-b ≤ j := by omega
  rw [strike5, Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,Nat.add_sub_of_le h0,Nat.testBit_shiftRight,teeth pos]
  have := Nat.mod_lt (b+offset5 p) pos
  rw [Nat.succ_mul (W/p+1)]
  exact ⟨h0,(((Nat.mod_modEq (b+offset5 p) p).add_right j).dvd_iff (dvd_refl p)).mpr hv,by omega⟩

private theorem swept5 {b j : ℕ} (k : ℕ) {p : ℕ} (hp : mark p = true)
    (hs : (strike5 b p).testBit j = true) (h : 5 ≤ p) (hl : p < k+5) :
    (sweep5 b k).testBit j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if mark (k+5) then sweep5 b k ||| strike5 b (k+5) else sweep5 b k).testBit j = true
    by_cases e : p = k+5
    · subst p; simp [hp,hs]
    · have := ih (by omega); split <;> simp [this]

private theorem prime_at5 {b j : ℕ} (hj : j < W) (hi : 6*(b+j)+5 < 33640000)
    (h : (band5 b).testBit j = true) : (6*(b+j)+5).Prime := by
  let n := 6*(b+j)+5
  change n.Prime
  by_contra hc
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd n
  have hl : n.minFac < 5801 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have hl' : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (by intro e; rw [e] at hp; contradiction)
  have h5 : 5 ≤ n.minFac := by
    have h2 := hp.two_le
    have ho := hp.eq_two_or_odd
    have a : n.minFac ≠ 2 := by intro e; rw [e] at hdiv; omega
    have c : n.minFac ≠ 3 := by intro e; rw [e] at hdiv; omega
    omega
  have hit := swept5 5796 ((mark_ok (by omega)).mpr hp) (strike5_ok hj hp h5 hl' hdiv) h5 (by omega)
  rw [band5,Nat.testBit_xor,hit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at h
  contradiction

/-! ### The progression `6i+1` -/

private def offset1 (p : ℕ) := if Nat.beq (p%6) 1 then (5*p+1)/6 else (p+1)/6

private def strike1 (b p : ℕ) :=
  let s := comb p (W/p+2) >>> ((b+offset1 p)%p)
  let z := (p+5)/6-b
  (s >>> z) <<< z

private def sweep1 (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => if mark (i+5) then a ||| strike1 b (i+5) else a)

private def band1 (b : ℕ) := ((1 <<< W) - 1) ^^^ sweep1 b 5796

private theorem strike1_ok {b j p : ℕ} (hj : j < W) (hp : p.Prime) (hl : 5 ≤ p)
    (hlt : p < 6*(b+j)+1) (hd : p ∣ 6*(b+j)+1) :
    (strike1 b p).testBit j = true := by
  have pos := hp.pos
  have h6 := not_dvd_six hp hl
  have mod := mod_six hp hl
  have ha : p ∣ 6*(b+offset1 p+j) := by
    unfold offset1
    split
    next he =>
      have := Nat.beq_eq.mp he
      rw [show 6*(b+(5*p+1)/6+j) = 6*(b+j)+1+5*p by omega]
      exact dvd_add hd (dvd_mul_left _ _)
    next he =>
      have : p%6 ≠ 1 := fun e => he (Nat.beq_eq.mpr e)
      rw [show 6*(b+(p+1)/6+j) = 6*(b+j)+1+p by omega]
      exact dvd_add hd (dvd_refl _)
  have hv := (hp.dvd_mul.mp ha).resolve_left h6
  have hk : W < (W/p+1)*p := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have h0 : (p+5)/6-b ≤ j := by omega
  rw [strike1, Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,Nat.add_sub_of_le h0,Nat.testBit_shiftRight,teeth pos]
  have := Nat.mod_lt (b+offset1 p) pos
  rw [Nat.succ_mul (W/p+1)]
  exact ⟨h0,(((Nat.mod_modEq (b+offset1 p) p).add_right j).dvd_iff (dvd_refl p)).mpr hv,by omega⟩

private theorem swept1 {b j : ℕ} (k : ℕ) {p : ℕ} (hp : mark p = true)
    (hs : (strike1 b p).testBit j = true) (h : 5 ≤ p) (hl : p < k+5) :
    (sweep1 b k).testBit j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if mark (k+5) then sweep1 b k ||| strike1 b (k+5) else sweep1 b k).testBit j = true
    by_cases e : p = k+5
    · subst p; simp [hp,hs]
    · have := ih (by omega); split <;> simp [this]

private theorem prime_at1 {b j : ℕ} (hj : j < W) (h2 : 2 ≤ 6*(b+j)+1)
    (hi : 6*(b+j)+1 < 33640000)
    (h : (band1 b).testBit j = true) : (6*(b+j)+1).Prime := by
  let n := 6*(b+j)+1
  change n.Prime
  by_contra hc
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd n
  have hl : n.minFac < 5801 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have hl' : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (by intro e; rw [e] at hp; contradiction)
  have h5 : 5 ≤ n.minFac := by
    have h2 := hp.two_le
    have ho := hp.eq_two_or_odd
    have a : n.minFac ≠ 2 := by intro e; rw [e] at hdiv; omega
    have c : n.minFac ≠ 3 := by intro e; rw [e] at hdiv; omega
    omega
  have hit := swept1 5796 ((mark_ok (by omega)).mpr hp) (strike1_ok hj hp h5 hl' hdiv) h5 (by omega)
  rw [band1,Nat.testBit_xor,hit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at h
  contradiction

/-! ### Covering by shifts -/

private def scan (s : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun q a => a ||| (s <<< (q/6))) 0

private theorem scan_ok {s j : ℕ} (xs : List ℕ) (h : (scan s xs).testBit j = true) :
    ∃ q ∈ xs, q/6 ≤ j ∧ s.testBit (j - q/6) = true := by
  induction xs with
  | nil => simp [scan] at h
  | cons q xs ih =>
    change (scan s xs ||| (s <<< (q/6))).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨r,hr,h1,h2⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,h1,h2⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨q,List.mem_cons_self ..,h.1,h.2⟩

private theorem read {a l j r : ℕ} (hl : l ≤ j) (hr : j < r)
    (h : Nat.beq ((a % (1 <<< r)) >>> l) ((1 <<< (r-l))-1) = true) : a.testBit j = true := by
  have he := congrArg (fun z : ℕ => z.testBit (j-l)) (Nat.beq_eq.mp h)
  simp only [Nat.one_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.add_sub_of_le hl, Nat.testBit_two_pow_sub_one, decide_eq_true hr,
    decide_eq_true (show j-l < r-l by omega), Bool.true_and] at he
  exact he

/-- Small summands `q ≡ 5 (mod 6)`, all `≤ 929`. -/
private def Q5 : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173,
   179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383,
   389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593,
   599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839,
   857, 863, 881, 887, 911, 929]

/-- Small summands `q ≡ 1 (mod 6)`, all `≤ 997`. -/
private def Q1 : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193,
   199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409,
   421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643,
   661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883,
   907, 919, 937, 967, 991, 997]

private theorem Q5_ok : ∀ q ∈ Q5, q.Prime ∧ q % 6 = 5 ∧ q < 1000 := by
  have h : ∀ q ∈ Q5, mark q = true ∧ q % 6 = 5 ∧ q < 1000 := by decide +kernel
  intro q hq
  obtain ⟨a,b,c⟩ := h q hq
  exact ⟨(mark_ok (by omega)).mp a,b,c⟩

private theorem Q1_ok : ∀ q ∈ Q1, q.Prime ∧ q % 6 = 1 ∧ q < 1000 := by
  have h : ∀ q ∈ Q1, mark q = true ∧ q % 6 = 1 ∧ q < 1000 := by decide +kernel
  intro q hq
  obtain ⟨a,b,c⟩ := h q hq
  exact ⟨(mark_ok (by omega)).mp a,b,c⟩

/-- Positions `j ∈ [lo, hi)` of block `k` (global index `g = k*1700000 + j`) for an index range
`[gmin, gmax]`. -/
private def lo (k gmin : ℕ) := if Nat.beq k 0 then gmin else 170
private def hi (k gmax : ℕ) := min W (gmax + 1 - k*1700000)

private def test (s : ℕ) (xs : List ℕ) (k gmin gmax : ℕ) : Bool :=
  Nat.beq ((scan s xs % (1 <<< hi k gmax)) >>> lo k gmin) ((1 <<< (hi k gmax - lo k gmin)) - 1)

-- class m ≡ 4 (mod 6): m = 6g+10, g ∈ [5554, 5555554]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkedA (k : Fin 4) : test (band5 (k.val*1700000)) Q5 k.val 5554 5555554 = true := by
  fin_cases k <;> decide +kernel

-- class m ≡ 0 (mod 6): m = 6g+6, g ∈ [5555, 5555554]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkedB (k : Fin 4) : test (band5 (k.val*1700000)) Q1 k.val 5555 5555554 = true := by
  fin_cases k <;> decide +kernel

-- class m ≡ 2 (mod 6): m = 6g+2, g ∈ [5556, 5555555]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkedC (k : Fin 4) : test (band1 (k.val*1700000)) Q1 k.val 5556 5555555 = true := by
  fin_cases k <;> decide +kernel

/-- Locate a global index in a block. -/
private theorem locate {g gmin gmax : ℕ} (h1 : gmin ≤ g) (h2 : g ≤ gmax) (h0 : 170 ≤ gmin)
    (hmax : gmax ≤ 5555555) :
    ∃ k : Fin 4, lo k.val gmin ≤ g - k.val*1700000 ∧ g - k.val*1700000 < hi k.val gmax ∧
      k.val*1700000 ≤ g := by
  refine ⟨⟨(g-170)/1700000, by omega⟩, ?_, ?_, ?_⟩
  · dsimp only [lo]
    split
    next h => have := Nat.beq_eq.mp h; omega
    next h =>
      have : (g-170)/1700000 ≠ 0 := fun e => h (Nat.beq_eq.mpr e)
      omega
  · dsimp only [hi, W]; omega
  · dsimp only; omega

private theorem goldA {m : ℕ} (h1 : 33334 ≤ m) (h2 : m ≤ 33333334) (h6 : m % 6 = 4) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 3 ∧ r ≠ 3 ∧ m = q + r := by
  obtain ⟨k,hl,hh,hb⟩ := locate (g := (m-10)/6) (gmin := 5554) (gmax := 5555554)
    (by omega) (by omega) (by omega) (by omega)
  set j := (m-10)/6 - k.val*1700000 with hj
  have hjW : j < W := lt_of_lt_of_le hh (min_le_left _ _)
  have hit := read hl hh (checkedA k)
  obtain ⟨q,hq,hd,hs⟩ := scan_ok Q5 hit
  obtain ⟨qp,qm,ql⟩ := Q5_ok q hq
  have hr := prime_at5 (b := k.val*1700000) (j := j - q/6) (by omega) (by omega) hs
  refine ⟨q, 6*(k.val*1700000+(j-q/6))+5, qp, hr, by omega, by omega, by omega⟩

private theorem goldB {m : ℕ} (h1 : 33334 ≤ m) (h2 : m ≤ 33333334) (h6 : m % 6 = 0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 3 ∧ r ≠ 3 ∧ m = q + r := by
  obtain ⟨k,hl,hh,hb⟩ := locate (g := (m-6)/6) (gmin := 5555) (gmax := 5555554)
    (by omega) (by omega) (by omega) (by omega)
  set j := (m-6)/6 - k.val*1700000 with hj
  have hjW : j < W := lt_of_lt_of_le hh (min_le_left _ _)
  have hit := read hl hh (checkedB k)
  obtain ⟨q,hq,hd,hs⟩ := scan_ok Q1 hit
  obtain ⟨qp,qm,ql⟩ := Q1_ok q hq
  have hr := prime_at5 (b := k.val*1700000) (j := j - q/6) (by omega) (by omega) hs
  refine ⟨q, 6*(k.val*1700000+(j-q/6))+5, qp, hr, by omega, by omega, by omega⟩

private theorem goldC {m : ℕ} (h1 : 33334 ≤ m) (h2 : m ≤ 33333334) (h6 : m % 6 = 2) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 3 ∧ r ≠ 3 ∧ m = q + r := by
  obtain ⟨k,hl,hh,hb⟩ := locate (g := (m-2)/6) (gmin := 5556) (gmax := 5555555)
    (by omega) (by omega) (by omega) (by omega)
  set j := (m-2)/6 - k.val*1700000 with hj
  have hjW : j < W := lt_of_lt_of_le hh (min_le_left _ _)
  have hit := read hl hh (checkedC k)
  obtain ⟨q,hq,hd,hs⟩ := scan_ok Q1 hit
  obtain ⟨qp,qm,ql⟩ := Q1_ok q hq
  have hr := prime_at1 (b := k.val*1700000) (j := j - q/6) (by omega) (by omega) (by omega) hs
  refine ⟨q, 6*(k.val*1700000+(j-q/6))+1, qp, hr, by omega, by omega, by omega⟩

theorem gold {m : ℕ} (h1 : 33334 ≤ m) (h2 : m ≤ 33333334) (he : m % 2 = 0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 3 ∧ r ≠ 3 ∧ m = q + r := by
  rcases (by omega : m % 6 = 4 ∨ m % 6 = 0 ∨ m % 6 = 2) with h|h|h
  · exact goldA h1 h2 h
  · exact goldB h1 h2 h
  · exact goldC h1 h2 h

end A6881H1

open OMA.S_oeis_a006881 in
theorem OMA.solution : OMA.R_oeis_a006881_R2_H3_R1.H1 := by
  intro n h1 h2 h4 h3 _
  obtain ⟨q, r, hq, hr, hq3, hr3, hm⟩ := A6881H1.gold (m := n/3) (by omega) (by omega) (by omega)
  unfold IsSumOfTwo IsSqfreeSemiprime
  refine ⟨3*q, 3*r, ⟨3, q, Nat.prime_three, hq, fun e => hq3 e.symm, rfl⟩,
    ⟨3, r, Nat.prime_three, hr, fun e => hr3 e.symm, rfl⟩, by omega⟩
