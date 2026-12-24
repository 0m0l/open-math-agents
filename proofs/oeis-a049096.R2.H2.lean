import OMAReductions.R_oeis_a049096_R2

/-!
# A049096, the bounded sieve through 2^20
-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A049096 (Benoit Cloitre's conjecture)
-- Source: https://oeis.org/A049096/a049096.pdf (Robert Israel, 2015)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd125ccdaefbc0a245647f1fa60697dc56351f4e/reductions/oeis-a049096.R2.lean (@wanghaozong88)

Israel describes the progressions underlying the sequence. The reduction
records a numerical upper estimate based on three initial progressions.
Here we use only two, from 3 and 5. A prime contributing at k forces k
into the halfway residue of a period D. For D = 2 mod 4 we can discard
at least one out of every three periods, and for D = 4 mod 8 we can
discard at least one out of five. In some cases we discard all of them.

Below 4096 we use exact periods modulo p and test the lift modulo p².
For larger primes the same lift test and products of the integers 2^j−1
give sufficient lower bounds. The integer weights round upwards in units
of 10^(-10). The kernel checks the prime masks, tests, and sums.

The prime window construction through prime_window is due to @jmillertasirio.
-- Credit: @jmillertasirio
-- Source: https://github.com/jmillertasirio/open-math-agents/blob/0149aa89cb7f0371fef7a1d0b48cc316c1bd5bc2/proofs/oeis-a140454.R1.H4.R1.H1.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326584
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5564
-/

namespace SquareSieve
open Finset
open scoped Classical

def comb (b w : ℕ) := (2^(b*w)-1) / (2^b-1)
/- For b > 0, a multiple of d
   in column b+j occurs exactly when j+(b mod d) is a multiple of d; the
   right shift drops the preceding columns. The first window instead starts
   each stripe at 2d to avoid crossing out d itself. -/

/- Build a repeated mask by doubling. Unlike division by a wide geometric
   denominator, each step only shifts and combines disjoint copies. -/
def brush (b : ℕ) : ℕ → ℕ :=
  Nat.rec 1 fun k prev => Nat.lor prev (Nat.shiftLeft prev (Nat.shiftLeft b k))

lemma brush_iff {b : ℕ} (hb : 0 < b) (k i : ℕ) :
    (brush b k).testBit i = true ↔ b ∣ i ∧ i < b * 2^k := by
  induction k generalizing i with
  | zero =>
    change (1 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    exact ⟨by rintro rfl; exact ⟨dvd_zero b, hb⟩, fun ⟨dv,lt⟩ => by
      by_contra h
      exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) dv)⟩
  | succ k ih =>
    change (brush b k ||| (brush b k <<< (b <<< k))).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.shiftLeft_eq, ih, ih, pow_succ, ← mul_assoc]
    constructor
    · rintro (⟨dv,lt⟩ | ⟨lo,dv,lt⟩)
      · exact ⟨dv, by omega⟩
      · exact ⟨by rw [← Nat.sub_add_cancel lo]; exact dvd_add dv (dvd_mul_right b _), by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases lo : b * 2^k ≤ i
      · exact .inr ⟨lo, Nat.dvd_sub dv (dvd_mul_right b _), by omega⟩
      · exact .inl ⟨dv, by omega⟩

def stripe (b w d : ℕ) := if b == 0 then comb d (w/d+1) <<< (d*2)
  else brush d ((w/d+1).log2+1) >>> (b%d)

def sieve (ok : ℕ → Bool) (b w : ℕ) : ℕ → ℕ :=
  Nat.rec (if b == 0 then 3 else 0) fun n rest =>
    bif ok (Nat.add n 2) then Nat.lor rest (stripe b w (Nat.add n 2)) else rest

lemma sieve_zero (ok : ℕ → Bool) (b w : ℕ) :
    sieve ok b w 0 = if b == 0 then 3 else 0 := rfl

lemma sieve_next (ok : ℕ → Bool) (b w n : ℕ) :
    sieve ok b w (n+1) = sieve ok b w n ||| (if ok (n+2) then stripe b w (n+2) else 0) := by
  change (bif ok (n+2) then sieve ok b w n ||| stripe b w (n+2) else sieve ok b w n) = _
  cases ok (n+2) <;> simp

def primes (ok : ℕ → Bool) (b w D : ℕ) := (2^w - 1) ^^^ (sieve ok b w D % 2^w)

lemma comb_id (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b w * (2^b - 1) + 1 = 2^(b*w) := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have e := geom_sum_mul_add (2^b - 1 : ℕ) w
  rw [Nat.sub_add_cancel h1.le, ← pow_mul] at e
  unfold comb
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma comb_succ (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b (w+1) = 2^b * comb b w ||| 1 := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  rw [← Nat.two_pow_add_eq_or_of_lt h1]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b - 1 by omega)
  apply Nat.add_right_cancel (m:=1)
  rw [comb_id b hb, Nat.mul_succ, pow_add, mul_comm (2^(b*w)), ← comb_id b hb w,
    add_mul, one_mul, add_assoc, Nat.sub_add_cancel h1.le]
  ring

lemma comb_iff {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (comb d k).testBit j = true ↔ d ∣ j ∧ j < d*k := by
  induction k generalizing j with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ d hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_mul,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, Nat.mul_succ]
    constructor
    · rintro (⟨h,e,lt⟩|rfl)
      · exact ⟨by rw [← Nat.sub_add_cancel h]; exact dvd_add e (dvd_refl _),by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases hz : j = 0
      · exact .inr hz
      · have := Nat.le_of_dvd (by omega) dv
        exact .inl ⟨this,Nat.dvd_sub dv (dvd_refl _),by omega⟩

lemma strike {d N j : ℕ} (hd : 2 ≤ d) (hj : j < N) :
    ((comb d (N/d+1) <<< (d*2)).testBit j = true) ↔ d ∣ j ∧ d < j := by
  have pos : 0 < d := by omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, comb_iff pos]
  constructor
  · rintro ⟨hle,hv,_⟩
    exact ⟨by rw [← Nat.sub_add_cancel hle]; exact dvd_add hv (dvd_mul_right _ _),by omega⟩
  · rintro ⟨h,lt⟩
    have b : d*2 ≤ j := by
      obtain ⟨k,rfl⟩ := h
      exact Nat.mul_le_mul_left d (show 2 ≤ k from Nat.succ_le_of_lt
        (Nat.lt_of_mul_lt_mul_left (by simpa using lt : d*1 < d*k)))
    have c : N < d*(N/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    exact ⟨b,Nat.dvd_sub h (dvd_mul_right _ _),by omega⟩

def Window (b w x : ℕ) : Prop := ∀ i, x.testBit i = true ↔ i < w ∧ (b+i).Prime

lemma stripe_spec {b w j d : ℕ} (hd : 2 ≤ d) (hb : b = 0 ∨ d < b) (hj : j < w) :
    (stripe b w d).testBit j = true ↔ d ∣ b+j ∧ d < b+j := by
  rcases hb with rfl|hb
  · rw [stripe, if_pos (by rfl), zero_add]; exact strike hd hj
  have pos : 0 < d := by omega
  have sm := Nat.mod_lt b pos
  have c : w < d*(w/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lt : j+b%d < d*(w/d+2) := by rw [Nat.mul_succ]; omega
  have upper : j+b%d < d * 2^((w/d+1).log2+1) :=
    lt.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_log2_self))
  rw [stripe,if_neg (by simp; omega),Nat.testBit_shiftRight,add_comm (b % d) j,brush_iff pos,
    and_iff_left upper,and_iff_left (by omega : d < b+j),Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod_mod,add_comm j,Nat.dvd_iff_mod_eq_zero]

lemma sieve_spec (ok : ℕ → Bool) {b w k j : ℕ} (hb : b = 0 ∨ k+1 < b) (hj : j < w) :
    (sieve ok b w k).testBit j = true ↔
    b+j < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ ok d = true ∧ d ∣ b+j ∧ d < b+j := by
  induction k with
  | zero =>
    have no : ¬ ∃ d, 2 ≤ d ∧ d ≤ 0+1 ∧ ok d = true ∧ d ∣ b+j ∧ d < b+j := by rintro ⟨d,hd,le,_⟩; omega
    rw [or_iff_left no,sieve_zero]
    rcases hb with rfl|lt
    · rw [if_pos (by rfl),show 3 = 2^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,zero_add]
    · simp only [if_neg (show ¬ (b == 0) = true by simp; omega),Nat.zero_testBit]; simp; omega
  | succ k ih =>
    have hit : (if ok (k+2) then stripe b w (k+2) else 0).testBit j = true ↔
        ok (k+2) = true ∧ k+2 ∣ b+j ∧ k+2 < b+j := by
      cases ok (k+2) <;> simp [stripe_spec (show 2 ≤ k+2 by omega) hb hj]
    rw [sieve_next,Nat.testBit_or,Bool.or_eq_true,ih (by omega),hit]
    constructor
    · rintro ((lt|⟨d,hd,le,e⟩)|e)
      · exact .inl lt
      · exact .inr ⟨d,hd,by omega,e⟩
      · exact .inr ⟨_,by omega,le_rfl,e⟩
    · rintro (lt|⟨d,hd,le,e⟩)
      · exact .inl (.inl lt)
      by_cases ht : d = k+2
      · exact .inr (ht ▸ e)
      · exact .inl (.inr ⟨d,hd,by omega,e⟩)

lemma prime_window {b w D : ℕ} {ok : ℕ → Bool}
    (good : ∀ p, p ≤ D+1 → p.Prime → ok p = true) (hb : b = 0 ∨ D+1 < b) (up : b+w ≤ (D+2)^2) :
    Window b w (primes ok b w D) := by
  intro j
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp only [hj,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and,
      Bool.eq_false_iff]
    rw [Ne, sieve_spec ok (k:=D) hb hj]
    constructor
    · intro z
      by_contra np
      apply z
      by_cases lt : b+j < 2
      · exact Or.inl lt
      have sq := Nat.minFac_sq_le_self (show 0 < b+j by omega) np
      have pr := Nat.minFac_prime (show b+j ≠ 1 by omega)
      have sl : (b+j).minFac < D+2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
      have ltj : (b+j).minFac < b+j := by have := pr.two_le; nlinarith
      exact Or.inr ⟨_,pr.two_le,by omega,good _ (by omega) pr,Nat.minFac_dvd _,ltj⟩
    · rintro p (lt|⟨d,hd,_,_,dv,hlt⟩)
      · exact lt.not_ge p.two_le
      · exact Nat.not_prime_of_dvd_of_lt dv hd hlt p
  · simp [hj]

/-- The first exponent among the divisors of p-1 giving residue 1, in increasing order. -/
def firstPeriod (p : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i rest =>
    let j := p-1-i
    bif (p-1)%j == 0 && (1 <<< j)%p == 1 then j else rest

/-- A multiple of all the numbers 2^j-1 for 1 ≤ j ≤ n. -/
def bag : ℕ → ℕ :=
  Nat.rec 1 fun i acc => acc * ((1 <<< (i+1))-1)

def floorPeriod (p : ℕ) :=
  bif bag 1024 % p != 0 then 1024 else
  bif bag 512 % p != 0 then 512 else
  bif bag 256 % p != 0 then 256 else
  bif bag 128 % p != 0 then 128 else
  bif bag 64 % p != 0 then 64 else
  bif bag 32 % p != 0 then 32 else
  bif bag 16 % p != 0 then 16 else 1

def liftFactor (p : ℕ) := bif (1 <<< (p-1)) % (p*p) == 1 then 1 else p
def scale : ℕ := 10000000000

def smallCost (d : ℕ) : ℕ :=
  if d % 2 ≠ 0 then 0 else
  if d % 4 = 2 then (if d % 3 = 0 then 0 else 2*scale/(3*d)+1) else
  if d % 8 = 4 then (if d % 5 = 0 then 0 else 4*scale/(5*d)+1) else scale/d+1

def cost (p : ℕ) : ℕ :=
  if p ≤ 5 then 0 else
  if p < 4096 then smallCost (firstPeriod p (p-1)*liftFactor p) else
  scale/(floorPeriod p * liftFactor p) + 1

def charge (b mask : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i acc =>
    bif (mask >>> i) % 2 == 1 then acc + cost (b+i) else acc

section

variable {p k n : ℕ}

/-- Work with the usual period modulo p. When the base-two Fermat test fails
modulo p², the prime p must divide twice any exponent at which p² occurs. -/
noncomputable def per (p : ℕ) := orderOf (2 : ZMod p)
noncomputable def cycleLen (p : ℕ) := per p * liftFactor p

lemma per_iff (p k : ℕ) : per p ∣ k ↔ 2^k ≡ 1 [MOD p] := by
  rw [per, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  norm_num

lemma per_test (h : 1 < p) (k : ℕ) :
    per p ∣ k ↔ (1 <<< k) % p = 1 := by
  rw [per_iff, Nat.one_shiftLeft]
  change 2^k % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt h]

lemma per_dvd (hp : p.Prime) (ho : p ≠ 2) : per p ∣ p-1 := by
  rw [per_iff, ← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm ho))

lemma per_pos (hp : p.Prime) (ho : p ≠ 2) : 0 < per p :=
  Nat.pos_of_dvd_of_pos (per_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)

lemma per_bounds (hp : p.Prime) (ho : p ≠ 2) : 0 < per p ∧ per p < p := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (per_dvd hp ho)
  exact ⟨per_pos hp ho, by have := hp.two_le; omega⟩

lemma lift_bounds (hp : p.Prime) : 0 < liftFactor p ∧ liftFactor p ≤ p := by
  have := hp.two_le
  unfold liftFactor
  cases ((1 <<< (p-1)) % (p*p) == 1) <;> simp <;> omega

lemma cycle_bounds (hp : p.Prime) (ho : p ≠ 2) :
    0 < cycleLen p ∧ cycleLen p ≤ p^2 := by
  obtain ⟨a,b⟩ := per_bounds hp ho
  obtain ⟨u,v⟩ := lift_bounds hp
  exact ⟨Nat.mul_pos a u, by rw [pow_two]; exact Nat.mul_le_mul b.le v⟩

lemma double_div {m : ℕ} (hit : m ∣ 2^k+1) : per m ∣ 2*k := by
  apply orderOf_dvd_of_pow_eq_one (x := (2 : ZMod m))
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at e
  rw [mul_comm, pow_mul, eq_neg_of_add_eq_zero_left e]
  ring

lemma lifted_div (hp : p.Prime) (ho : p ≠ 2) (hit : p^2 ∣ 2^k+1) :
    cycleLen p ∣ 2*k := by
  have a := double_div ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hit)
  have b := double_div hit
  have c := (per_bounds hp ho).2
  unfold cycleLen liftFactor
  by_cases f : (1 <<< (p-1)) % (p*p) = 1
  · simpa [f] using a
  simp only [show ((1 <<< (p-1)) % (p*p) == 1) = false by simp [f],cond_false]
  refine (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (per_pos hp ho) c)).symm.mul_dvd_of_dvd_of_dvd a ?_
  by_contra hn
  have cop := Nat.Coprime.of_dvd_left b (hp.coprime_iff_not_dvd.mpr hn).symm
  have phi : per (p^2) ∣ p*(p-1) := by
    have h : per (p^2) ∣ (p^2).totient := (per_iff _ _).mpr
      (Nat.ModEq.pow_totient (((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm ho)).pow_right 2))
    rwa [Nat.totient_prime_pow hp (by decide : 0 < 2),show 2-1 = 1 by rfl,pow_one] at h
  have big : 1 < p*p := by nlinarith [hp.two_le]
  exact f ((per_test big _).mp (by rw [← pow_two]; exact cop.dvd_of_dvd_mul_left phi))

/-- Only the halfway residue of the period can contribute. -/
lemma half_residue (hp : p.Prime) (ho : p ≠ 2) (hit : p^2 ∣ 2^k+1) :
    2*(k % cycleLen p) = cycleLen p := by
  have nz : ¬cycleLen p ∣ k := by
    intro hd
    have h₁ : per p ∣ k := (dvd_mul_right (per p) (liftFactor p)).trans hd
    have h₂ := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hit)
    push_cast at h₂
    rw [orderOf_dvd_iff_pow_eq_one.mp h₁] at h₂
    have bad : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num; simpa [one_add_one_eq_two] using h₂)
    exact ho ((Nat.dvd_prime Nat.prime_two).mp bad |>.resolve_left hp.ne_one)
  have hd := (cycle_bounds hp ho).1
  have dv := lifted_div hp ho hit
  generalize cycleLen p = d at *
  have neq := mt Nat.dvd_iff_mod_eq_zero.mpr nz
  have dv' : d ∣ 2*(k % d) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp dv
  have lt := Nat.mod_lt k hd
  obtain ⟨j,hj⟩ := dv'
  have low : 0 < j := by by_contra! hj0; simp [Nat.eq_zero_of_le_zero hj0] at hj; omega
  have high : j < 2 := Nat.lt_of_mul_lt_mul_left (show d*j < d*2 by omega)
  simpa [show j = 1 by omega] using hj

end

section

variable {p k n : ℕ}

lemma exact_period (hp : p.Prime) (ho : p ≠ 2) : firstPeriod p (p-1) = per p := by
  have h := per_dvd hp ho
  obtain ⟨a,b⟩ := per_bounds hp ho
  suffices g : ∀ i ≤ p-1, p-1-i < per p → firstPeriod p i = per p by
    exact g _ le_rfl (by omega)
  intro i
  induction i with
  | zero => intro h₀ h₁; omega
  | succ i ih =>
    intro h₀ h₁
    change (bif (p-1)%(p-1-i) == 0 && (1 <<< (p-1-i))%p == 1 then p-1-i else firstPeriod p i) = _
    by_cases e : p-1-i = per p
    · have q := (per_test hp.one_lt (per p)).mp (dvd_refl _)
      simp [e, Nat.dvd_iff_mod_eq_zero.mp h, q]
    · have c : (1 <<< (p-1-i)) % p ≠ 1 :=
        mt (per_test hp.one_lt _).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simp [cond_eq_ite, c, ih (by omega) (by omega)]

lemma bag_multiple (hj : 0 < k) (hk : k ≤ n) : 2^k-1 ∣ bag n := by
  induction n with
  | zero => omega
  | succ i ih =>
    change 2^k-1 ∣ bag i * ((1 <<< (i+1))-1)
    rw [Nat.one_shiftLeft]
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

lemma bag_bound (hp : p.Prime) (ho : p ≠ 2) (h : bag n % p ≠ 0) : n ≤ per p := by
  by_contra! hn
  have hh : 1 ≤ 2 ^ per p := Nat.one_le_two_pow
  have d : p ∣ 2 ^ per p - 1 :=
    (Nat.modEq_iff_dvd' hh).mp ((per_iff _ _).mp (dvd_refl _)).symm
  exact h (Nat.dvd_iff_mod_eq_zero.mp (d.trans (bag_multiple (per_pos hp ho) hn.le)))

lemma floor_bounds (hp : p.Prime) (ho : p ≠ 2) :
    0 < floorPeriod p ∧ floorPeriod p ≤ per p := by
  unfold floorPeriod
  simp only [cond_eq_ite, bne_iff_ne]
  repeat' first | split | exact ⟨by decide, bag_bound hp ho (by assumption)⟩ | exact ⟨by decide, per_pos hp ho⟩

end

section

variable {T d m w : ℕ}

lemma repeat_count (f : ℕ → Prop) [DecidablePred f] (t m : ℕ) :
    Nat.count (fun j => f (j % m)) (t*m) = t * Nat.count (fun j => f (j % m)) m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.count_add,ih]
    simp only [Nat.mul_add_mod_self_right]

/-- Send k to its period number. At most one k fits each such number.
The predicate f selects which period numbers may contribute. -/
lemma progression_bound (P : ℕ → Prop) [DecidablePred P] (f : ℕ → Prop) [DecidablePred f]
    (hd : 0 < d) (hm : 0 < m) (ht : m*d ∣ T)
    (hit : ∀ k, P k → 2*(k%d) = d ∧ f (k/d%m))
    (num : Nat.count (fun j => f (j%m)) m ≤ w) :
    scale * Nat.count P T ≤ (w*scale/(m*d)+1)*T := by
  obtain ⟨t,rfl⟩ := ht
  rw [mul_comm (m*d) t, ← mul_assoc]
  have h : Nat.count P (t*m*d) ≤ Nat.count (fun j => f (j%m)) (t*m) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine card_le_card_of_injOn (fun k => k/d) ?_ ?_
    · intro k hk
      obtain ⟨hk,pk⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (mem_range.mp hk)),(hit k pk).2⟩
    · intro i hi j hj e
      have ai := (hit i (mem_filter.mp hi).2).1
      have aj := (hit j (mem_filter.mp hj).2).1
      change i/d = j/d at e
      have g := Nat.mod_add_div i d
      rw [e] at g
      have := Nat.mod_add_div j d
      omega
  rw [repeat_count] at h
  have strict : w * scale < (w*scale/(m*d)+1)*(m*d) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hd)).mp (Nat.lt_succ_self _)
  calc
    _ ≤ scale * (t*w) := Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ num))
    _ = (w*scale)*t := by ring
    _ ≤ ((w*scale/(m*d)+1)*(m*d))*t := Nat.mul_le_mul_right _ strict.le
    _ = _ := by ring

lemma one_bound (P : ℕ → Prop) [DecidablePred P] (hd : 0 < d) (ht : d ∣ T)
    (hit : ∀ k, P k → 2*(k%d) = d) :
    scale * Nat.count P T ≤ (scale/d+1)*T := by
  simpa only [one_mul] using progression_bound (m := 1) (w := 1) (T := T) P (fun _ => True)
    hd (by decide) (by simpa using ht) (fun k h => ⟨hit k h,trivial⟩) (by decide)

end

section

variable {T d p k : ℕ}

def remaining (p k : ℕ) : Prop := p^2 ∣ 2^k+1 ∧ k%6 ≠ 3 ∧ k%20 ≠ 10

lemma twice_eq (h : 2*(k%d) = d) : 2*k = d*(2*(k/d)+1) := by
  linarith only [h, Nat.mod_add_div k d]

lemma omit_three (pk : remaining p k) (h : 2*(k%d) = d) (a : d%4 = 2) :
    d%3 ≠ 0 ∧ k/d%3 ≠ 1 := by
  have u := Nat.mod_add_div k d
  have v : 2 ∣ d * (k/d) := dvd_mul_of_dvd_left (by omega) _
  have b := pk.2.1
  have no : ¬3 ∣ d*(2*(k/d)+1) := by rw [← twice_eq h]; omega
  exact ⟨fun e => no (dvd_mul_of_dvd_left (by omega) _),fun e => no (dvd_mul_of_dvd_right (by omega) _)⟩

lemma omit_five (pk : remaining p k) (h : 2*(k%d) = d) (a : d%8 = 4) :
    d%5 ≠ 0 ∧ k/d%5 ≠ 2 := by
  have u := Nat.mod_add_div k d
  have v : 4 ∣ d * (k/d) := dvd_mul_of_dvd_left (by omega) _
  have b := pk.2.2
  have no : ¬5 ∣ d*(2*(k/d)+1) := by rw [← twice_eq h]; omega
  exact ⟨fun e => no (dvd_mul_of_dvd_left (by omega) _),fun e => no (dvd_mul_of_dvd_right (by omega) _)⟩

lemma count_none {P : ℕ → Prop} [DecidablePred P] (h : ∀ k, ¬P k) :
    Nat.count P T = 0 := by
  rw [Nat.count_eq_card_filter_range]
  simp [h]

lemma small_bound (hp : p.Prime) (ho : p ≠ 2) (hl : p < 4096)
    (ht : ∀ j, 0 < j → j ≤ 2^40 → j ∣ T) :
    scale * Nat.count (remaining p) T ≤ smallCost (cycleLen p) * T := by
  obtain ⟨hd,ul⟩ := cycle_bounds hp ho
  have top := ul.trans (Nat.pow_le_pow_left hl.le 2)
  have hit : ∀ k, remaining p k → 2*(k % cycleLen p) = cycleLen p :=
    fun _ h => half_residue hp ho h.1
  generalize cycleLen p = d at *
  unfold smallCost
  split
  · have e : Nat.count (remaining p) T = 0 := count_none (fun k hk => by have := hit k hk; omega)
    simp [e]
  split
  · rename_i a
    have h (k) (hk : remaining p k) := omit_three hk (hit k hk) a
    split
    · rename_i h3
      rw [count_none (fun k hk => (h k hk).1 h3),mul_zero,zero_mul]
    · exact progression_bound (remaining p) (fun j => j ≠ 1) hd (by decide)
        (ht _ (by omega) (by omega)) (fun k hk => ⟨hit k hk,(h k hk).2⟩) (by decide)
  split
  · rename_i a
    have h (k) (hk : remaining p k) := omit_five hk (hit k hk) a
    split
    · rename_i h5
      rw [count_none (fun k hk => (h k hk).1 h5),mul_zero,zero_mul]
    · exact progression_bound (remaining p) (fun j => j ≠ 2) hd (by decide)
        (ht _ (by omega) (by omega)) (fun k hk => ⟨hit k hk,(h k hk).2⟩) (by decide)
  exact one_bound (remaining p) hd (ht _ hd (by omega)) hit

lemma per_prime (hp : p.Prime) (hbig : 5 < p) (ub : p < 2^20)
    (ht : ∀ j, 0 < j → j ≤ 2^40 → j ∣ T) :
    scale * Nat.count (remaining p) T ≤ cost p * T := by
  have ho : p ≠ 2 := by omega
  rw [cost, if_neg (by omega)]
  split
  · rename_i hl
    rw [exact_period hp ho]
    exact small_bound hp ho hl ht
  obtain ⟨hd,ul⟩ := cycle_bounds hp ho
  have ht' := ht (cycleLen p) hd (ul.trans (Nat.pow_le_pow_left ub.le 2))
  obtain ⟨lo,hi⟩ := floor_bounds hp ho
  have aux : floorPeriod p * liftFactor p ≤ cycleLen p := Nat.mul_le_mul_right _ hi
  apply (one_bound (remaining p) hd ht' fun _ h => half_residue hp ho h.1).trans
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.div_le_div_left aux (Nat.mul_pos lo (lift_bounds hp).1)) _)

end

section

/-- Split the first 4096 candidates into shorter windows. All larger
windows use divisors through 1024. -/
def markDepth (b : ℕ) : ℕ := if b < 4096 then 63 else 1023

def pay (b w : ℕ) := charge b (primes (fun _ => true) b w (markDepth b)) w

def groupCost (b w : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i acc => acc + pay (b+i*w) w

def primeCost (p : ℕ) := if p.Prime then cost p else 0
def prefixCost (n : ℕ) : ℕ := ∑ p ∈ range n, primeCost p

lemma charge_sum {b x w : ℕ} (hx : Window b w x) (i : ℕ) (hi : i ≤ w) :
    charge b x i = ∑ j ∈ range i, primeCost (b+j) := by
  induction i with
  | zero => simp [charge]
  | succ i ih =>
    change (bif (x >>> i)%2 == 1 then charge b x i + cost (b+i) else charge b x i) = _
    have bit : (x >>> i)%2 = 1 ↔ (b+i).Prime := by
      have z := hx i
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, and_iff_right (by omega)] at z
      rwa [Nat.shiftRight_eq_div_pow]
    rw [sum_range_succ, ih (by omega)]
    simp only [cond_eq_ite,beq_iff_eq,bit,primeCost]
    split <;> simp

lemma pay_add {b w : ℕ} (hb : b = 0 ∨ 64 < b) (hw : w ∣ b) (h₁ : w = 512 ∨ w = 4096)
    (ht : b+w ≤ 1048576) : prefixCost (b+w) = prefixCost b + pay b w := by
  have bd : b = 0 ∨ markDepth b + 1 < b := by unfold markDepth; split <;> omega
  have up : b+w ≤ (markDepth b+2)^2 := by
    unfold markDepth
    split
    · rcases h₁ with rfl | rfl <;> omega
    · norm_num; omega
  have hx := prime_window (ok := fun _ => true) (fun _ _ _ => rfl) bd up
  rw [prefixCost, prefixCost, pay, charge_sum hx _ le_rfl, sum_range_add]

lemma group_add {b w n : ℕ} (hw : w ∣ b) (h₁ : w = 512 ∨ w = 4096)
    (ht : b+n*w ≤ 1048576) :
    prefixCost (b+n*w) = prefixCost b + groupCost b w n := by
  induction n with
  | zero => simp [groupCost]
  | succ i ih =>
    rw [Nat.succ_mul, ← add_assoc] at ht ⊢
    have dw : w ∣ b+i*w := dvd_add hw (dvd_mul_left _ _)
    have hb : b+i*w = 0 ∨ 64 < b+i*w := by
      rcases eq_zero_or_pos (b+i*w) with a|a
      · exact .inl a
      have := Nat.le_of_dvd a dw
      omega
    rw [pay_add hb dw h₁ ht,ih (by omega),add_assoc]
    rfl

lemma push_group {b w n v t : ℕ} (prev : prefixCost b = v) (hw : w ∣ b) (h₁ : w = 512 ∨ w = 4096)
    (ht : b+n*w ≤ 1048576) (hc : groupCost b w n = t) :
    prefixCost (b+n*w) = v + t := by
  rw [group_add hw h₁ ht,prev,hc]

end

section

variable {p k T : ℕ}

def covered (k : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ 2^20 ∧ p^2 ∣ 2^k+1
def unpaid (p k : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ remaining p k

lemma base_residue {q : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (v : firstPeriod p (p-1)*liftFactor p = q) (hit : p^2 ∣ 2^k+1) : 2*(k%q) = q := by
  rw [exact_period hp ho] at v
  change cycleLen p = q at v
  rw [← v]
  exact half_residue hp ho hit

lemma above_five (h : unpaid p k) : 5 < p := by
  obtain ⟨hp,ho,hit,u,v⟩ := h
  by_contra! le
  have alt : p = 3 ∨ p = 5 := by
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  rcases alt with rfl|rfl
  · have := base_residue (q := 6) hp ho (by decide +kernel) hit
    omega
  · have := base_residue (q := 20) hp ho (by decide +kernel) hit
    omega

lemma pay_unpaid (ub : p < 2^20) (ht : ∀ j, 0 < j → j ≤ 2^40 → j ∣ T) :
    scale * Nat.count (unpaid p) T ≤ primeCost p * T := by
  by_cases e : ∃ k, unpaid p k
  · obtain ⟨k,hk⟩ := e
    have a := above_five hk
    rw [primeCost, if_pos hk.1]
    exact (Nat.mul_le_mul_left _ (Nat.count_mono_left fun _ _ h => h.2.2)).trans
      (per_prime hk.1 a ub ht)
  · rw [count_none (not_exists.mp e),mul_zero]
    exact Nat.zero_le _

lemma cover_count (T b : ℕ) (U : ℕ → Prop) [DecidablePred U]
    (hx : ∀ k, U k → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < b ∧ p^2 ∣ 2^k+1) :
    Nat.count U T ≤ Nat.count (fun k => k%6 = 3) T + Nat.count (fun k => k%20 = 10) T +
      ∑ p ∈ range b, Nat.count (unpaid p) T := by
  let A := (range T).filter (fun k => k%6 = 3)
  let B := (range T).filter (fun k => k%20 = 10)
  let C := fun p => (range T).filter (unpaid p)
  have sub : ((range T).filter U) ⊆ (A ∪ B) ∪ (range b).biUnion C := by
    intro k hk
    obtain ⟨hk,hu⟩ := mem_filter.mp hk
    obtain ⟨p,hp,ho,lt,hit⟩ := hx k hu
    by_cases e : k%6 = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,e⟩))
    by_cases f : k%20 = 10
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,f⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_range.mpr lt, mem_filter.mpr ⟨hk,hp,ho,hit,e,f⟩⟩)
  simp only [Nat.count_eq_card_filter_range]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) card_biUnion_le)

lemma finite_bound (ht : ∀ j, 0 < j → j ≤ 2^40 → j ∣ T)
    (check : prefixCost 1048576 = 271071105) : 250 * Nat.count covered T ≤ 61*T := by
  have six := one_bound (fun k => k%6 = 3) (by decide : 0 < 6) (ht _ (by decide) (by decide))
    (fun _ h => by omega)
  have twenty := one_bound (fun k => k%20 = 10) (by decide : 0 < 20) (ht _ (by decide) (by decide))
    (fun _ h => by omega)
  have allp : scale * (∑ p ∈ range (2^20), Nat.count (unpaid p) T) ≤ prefixCost (2^20) * T := by
    rw [mul_sum, prefixCost,sum_mul]
    exact sum_le_sum (fun p hp => pay_unpaid (mem_range.mp hp) ht)
  have smaller (k) (h : covered k) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 2^20 ∧ p^2 ∣ 2^k+1 := by
    obtain ⟨p,hp,ho,le,hit⟩ := h
    have lt : p < 2^20 := lt_of_le_of_ne le (fun ep => by
      subst p
      exact Nat.not_prime_of_dvd_of_lt (dvd_pow_self 2 (by decide : 20 ≠ 0)) le_rfl (by decide) hp)
    exact ⟨p,hp,ho,lt,hit⟩
  have z := Nat.mul_le_mul_left scale (cover_count T _ covered smaller)
  rw [mul_add,mul_add] at z
  have b := z.trans (Nat.add_le_add (Nat.add_le_add six twenty) allp)
  rw [show (2:ℕ)^20 = 1048576 by decide,check] at b
  unfold scale at b
  omega

end

section

private lemma part0 : prefixCost 0 = 0 := by simp [prefixCost]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part1 : prefixCost 512 = 238059256 :=
  push_group (w := 512) (n := 1) (t := 238059256) part0 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part2 : prefixCost 1024 = 240187298 :=
  push_group (w := 512) (n := 1) (t := 2128042) part1 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part3 : prefixCost 1536 = 262671568 :=
  push_group (w := 512) (n := 1) (t := 22484270) part2 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part4 : prefixCost 2048 = 263111913 :=
  push_group (w := 512) (n := 1) (t := 440345) part3 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part5 : prefixCost 2560 = 263307035 :=
  push_group (w := 512) (n := 1) (t := 195122) part4 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part6 : prefixCost 3072 = 263534884 :=
  push_group (w := 512) (n := 1) (t := 227849) part5 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part7 : prefixCost 3584 = 263637289 :=
  push_group (w := 512) (n := 1) (t := 102405) part6 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part8 : prefixCost 4096 = 263721249 :=
  push_group (w := 512) (n := 1) (t := 83960) part7 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part9 : prefixCost 20480 = 267548650 :=
  push_group (w := 4096) (n := 4) (t := 3827401) part8 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part10 : prefixCost 36864 = 268196576 :=
  push_group (w := 4096) (n := 4) (t := 647926) part9 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part11 : prefixCost 53248 = 268565078 :=
  push_group (w := 4096) (n := 4) (t := 368502) part10 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part12 : prefixCost 69632 = 268836108 :=
  push_group (w := 4096) (n := 4) (t := 271030) part11 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part13 : prefixCost 86016 = 269028339 :=
  push_group (w := 4096) (n := 4) (t := 192231) part12 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part14 : prefixCost 102400 = 269193868 :=
  push_group (w := 4096) (n := 4) (t := 165529) part13 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part15 : prefixCost 118784 = 269322422 :=
  push_group (w := 4096) (n := 4) (t := 128554) part14 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part16 : prefixCost 135168 = 269442194 :=
  push_group (w := 4096) (n := 4) (t := 119772) part15 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part17 : prefixCost 151552 = 269541019 :=
  push_group (w := 4096) (n := 4) (t := 98825) part16 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part18 : prefixCost 167936 = 269628811 :=
  push_group (w := 4096) (n := 4) (t := 87792) part17 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part19 : prefixCost 184320 = 269713468 :=
  push_group (w := 4096) (n := 4) (t := 84657) part18 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part20 : prefixCost 200704 = 269783499 :=
  push_group (w := 4096) (n := 4) (t := 70031) part19 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part21 : prefixCost 217088 = 269848589 :=
  push_group (w := 4096) (n := 4) (t := 65090) part20 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part22 : prefixCost 233472 = 269908598 :=
  push_group (w := 4096) (n := 4) (t := 60009) part21 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part23 : prefixCost 249856 = 269963571 :=
  push_group (w := 4096) (n := 4) (t := 54973) part22 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part24 : prefixCost 266240 = 270015845 :=
  push_group (w := 4096) (n := 4) (t := 52274) part23 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part25 : prefixCost 282624 = 270065419 :=
  push_group (w := 4096) (n := 4) (t := 49574) part24 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part26 : prefixCost 299008 = 270109123 :=
  push_group (w := 4096) (n := 4) (t := 43704) part25 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part27 : prefixCost 315392 = 270151739 :=
  push_group (w := 4096) (n := 4) (t := 42616) part26 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part28 : prefixCost 331776 = 270192832 :=
  push_group (w := 4096) (n := 4) (t := 41093) part27 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part29 : prefixCost 348160 = 270230937 :=
  push_group (w := 4096) (n := 4) (t := 38105) part28 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part30 : prefixCost 364544 = 270266960 :=
  push_group (w := 4096) (n := 4) (t := 36023) part29 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part31 : prefixCost 380928 = 270300599 :=
  push_group (w := 4096) (n := 4) (t := 33639) part30 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part32 : prefixCost 397312 = 270333833 :=
  push_group (w := 4096) (n := 4) (t := 33234) part31 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part33 : prefixCost 413696 = 270364600 :=
  push_group (w := 4096) (n := 4) (t := 30767) part32 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part34 : prefixCost 430080 = 270395014 :=
  push_group (w := 4096) (n := 4) (t := 30414) part33 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part35 : prefixCost 446464 = 270424327 :=
  push_group (w := 4096) (n := 4) (t := 29313) part34 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part36 : prefixCost 462848 = 270451208 :=
  push_group (w := 4096) (n := 4) (t := 26881) part35 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part37 : prefixCost 479232 = 270478433 :=
  push_group (w := 4096) (n := 4) (t := 27225) part36 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part38 : prefixCost 495616 = 270504233 :=
  push_group (w := 4096) (n := 4) (t := 25800) part37 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part39 : prefixCost 512000 = 270529249 :=
  push_group (w := 4096) (n := 4) (t := 25016) part38 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part40 : prefixCost 528384 = 270554788 :=
  push_group (w := 4096) (n := 4) (t := 25539) part39 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part41 : prefixCost 544768 = 270578043 :=
  push_group (w := 4096) (n := 4) (t := 23255) part40 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part42 : prefixCost 561152 = 270600470 :=
  push_group (w := 4096) (n := 4) (t := 22427) part41 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part43 : prefixCost 577536 = 270622392 :=
  push_group (w := 4096) (n := 4) (t := 21922) part42 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part44 : prefixCost 593920 = 270643455 :=
  push_group (w := 4096) (n := 4) (t := 21063) part43 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part45 : prefixCost 610304 = 270665038 :=
  push_group (w := 4096) (n := 4) (t := 21583) part44 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part46 : prefixCost 626688 = 270684830 :=
  push_group (w := 4096) (n := 4) (t := 19792) part45 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part47 : prefixCost 643072 = 270703966 :=
  push_group (w := 4096) (n := 4) (t := 19136) part46 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part48 : prefixCost 659456 = 270723495 :=
  push_group (w := 4096) (n := 4) (t := 19529) part47 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part49 : prefixCost 675840 = 270742048 :=
  push_group (w := 4096) (n := 4) (t := 18553) part48 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part50 : prefixCost 692224 = 270760363 :=
  push_group (w := 4096) (n := 4) (t := 18315) part49 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part51 : prefixCost 708608 = 270778295 :=
  push_group (w := 4096) (n := 4) (t := 17932) part50 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part52 : prefixCost 724992 = 270795357 :=
  push_group (w := 4096) (n := 4) (t := 17062) part51 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part53 : prefixCost 741376 = 270812403 :=
  push_group (w := 4096) (n := 4) (t := 17046) part52 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part54 : prefixCost 757760 = 270828493 :=
  push_group (w := 4096) (n := 4) (t := 16090) part53 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part55 : prefixCost 774144 = 270844587 :=
  push_group (w := 4096) (n := 4) (t := 16094) part54 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part56 : prefixCost 790528 = 270860226 :=
  push_group (w := 4096) (n := 4) (t := 15639) part55 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part57 : prefixCost 806912 = 270875994 :=
  push_group (w := 4096) (n := 4) (t := 15768) part56 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part58 : prefixCost 823296 = 270891015 :=
  push_group (w := 4096) (n := 4) (t := 15021) part57 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part59 : prefixCost 839680 = 270905486 :=
  push_group (w := 4096) (n := 4) (t := 14471) part58 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part60 : prefixCost 856064 = 270919797 :=
  push_group (w := 4096) (n := 4) (t := 14311) part59 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part61 : prefixCost 872448 = 270934676 :=
  push_group (w := 4096) (n := 4) (t := 14879) part60 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part62 : prefixCost 888832 = 270948998 :=
  push_group (w := 4096) (n := 4) (t := 14322) part61 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part63 : prefixCost 905216 = 270961978 :=
  push_group (w := 4096) (n := 4) (t := 12980) part62 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part64 : prefixCost 921600 = 270975112 :=
  push_group (w := 4096) (n := 4) (t := 13134) part63 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part65 : prefixCost 937984 = 270988353 :=
  push_group (w := 4096) (n := 4) (t := 13241) part64 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part66 : prefixCost 954368 = 271001383 :=
  push_group (w := 4096) (n := 4) (t := 13030) part65 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part67 : prefixCost 970752 = 271014340 :=
  push_group (w := 4096) (n := 4) (t := 12957) part66 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part68 : prefixCost 987136 = 271026636 :=
  push_group (w := 4096) (n := 4) (t := 12296) part67 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part69 : prefixCost 1003520 = 271038506 :=
  push_group (w := 4096) (n := 4) (t := 11870) part68 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part70 : prefixCost 1019904 = 271050535 :=
  push_group (w := 4096) (n := 4) (t := 12029) part69 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private lemma part71 : prefixCost 1036288 = 271062355 :=
  push_group (w := 4096) (n := 4) (t := 11820) part70 (by decide) (by decide)
    (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem verified_cost : prefixCost 1048576 = 271071105 :=
  push_group (w := 4096) (n := 3) (t := 8750) part71 (by decide) (by decide)
    (by decide) (by decide +kernel)

end

end SquareSieve

/- Keep the sample length symbolic until all period arguments are complete. -/
private theorem use_bound (t : ℕ) (ht : ∀ j, 0 < j → j ≤ 2^40 → j ∣ t) :
    let C := fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1
    let B : ℕ := 2^20
    let T := t
    250 * @Nat.count (C B) (Classical.decPred _) T ≤ 61*T :=
  SquareSieve.finite_bound (T := t) ht SquareSieve.verified_cost

private theorem use_fact (u : ℕ) (hu : 2^40 ≤ u) :
    let C := fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1
    let B : ℕ := 2^20
    let T := u.factorial
    250 * @Nat.count (C B) (Classical.decPred _) T ≤ 61*T :=
  use_bound _ (fun _ hj h => Nat.dvd_factorial hj (le_trans h hu))

theorem OMA.solution : OMA.R_oeis_a049096_R2.H2 :=
  use_fact ((2^20)^2) (by rw [← pow_mul])
