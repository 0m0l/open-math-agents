import OMAReductions.R_oeis_a350072_R2_H2_R1_H1_R2

/-!
# A350072: consecutive primes in the finite C07 range

For each prime p ≤ 3,000,000 let q be the next prime. Then q² divides
p^(q-1) - 1 just for (p,q) = (53,59), and q³ never divides it. This
excludes a hypothesis of H1 outright; neither r nor b needs enumeration.

The sieve is a single natural number. Its lines of multiples are geometric
sums in base 2. From the prime bits we read consecutive pairs, cross-check
each predicted gap, then test the modular power in short windows. A 256-bit
overlap suffices because the checker must *find* each successor, including
one past the last block. There is no assumed bound on prime gaps.

Credit: @jmillertasirio
-/

namespace PrimeNeighbours
open OMA.S_oeis_a350072
-- For d>0 the binary expansion is a 1 every d places, k times.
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

-- Sieve from 2 through k+1. A set bit means composite, so only
-- still-clear positions have to contribute a new line of multiples.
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

-- A short fixed-window modular powering circuit: 6, 5, 5 low bits.
private def power (p e m : ℕ) :=
  let a := Nat.mod (Nat.pow p (Nat.div e 65536)) m
  let b := Nat.mod (Nat.mul (Nat.pow a 64) (Nat.pow p (Nat.mod (Nat.div e 1024) 64))) m
  let c := Nat.mod (Nat.mul (Nat.pow b 32) (Nat.pow p (Nat.mod (Nat.div e 32) 32))) m
  Nat.mod (Nat.mul (Nat.pow c 32) (Nat.pow p (Nat.mod e 32))) m

private theorem window (p m a b d : ℕ) :
    ((p^a % m)^d * p^b) % m = p^(a*d+b) % m := by
  rw [pow_add, pow_mul]
  exact ((Nat.mod_modEq (p^a) m).pow d).mul_right _

private theorem power_eq (p e m : ℕ) : power p e m = p^e % m := by
  change (((((((p ^ (e / 65536)) % m) ^ 64 * p ^ ((e / 1024) % 64)) % m) ^ 32 *
    p ^ ((e / 32) % 32)) % m) ^ 32 * p ^ (e % 32)) % m = _
  rw [window,window,window]
  congr 2
  omega

private theorem mod_criterion {p e m : ℕ} (hp : 0 < p) (hm : 1 < m) :
    m ∣ p^e - 1 ↔ power p e m = 1 := by
  rw [power_eq, ← Nat.modEq_iff_dvd' (show 1 ≤ p^e from Nat.pow_pos hp)]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hm, eq_comm]

-- Predict the least set bit. For s of 2-adic valuation d,
-- (s XOR (s-1))+1 = 2^(d+1). The first 256 powers mod 269 are
-- distinct. This lookup is just a hint: the prefix is checked each time.
private def lut := eval% Nat.rec (motive := fun _ => ℕ) 0
  (fun i a => a ||| (i <<< (8 * ((1 <<< (i+1)) % 269)))) 256

private def nextK (s : ℕ) :=
  Nat.land (Nat.shiftRight lut (Nat.mul 8 (Nat.mod (Nat.succ (Nat.xor s (Nat.sub s 1))) 269))) 255

private def prefixOK (s d : ℕ) :=
  Nat.beq (Nat.mod s (Nat.shiftLeft 1 d.succ)) (Nat.shiftLeft 1 d)

-- The view starts at a. Include a 256-bit overlap at the right
-- so that the last prime in the block has its actual successor checked.
private def View (s a stop : ℕ) :=
  ∀ i, a+i < stop+256 → (s.testBit i = true ↔ (a+i).Prime)

private theorem advance {s a stop : ℕ} (h : View s a stop) (d : ℕ) :
    View (s >>> d) (a+d) stop := by
  intro i hi
  rw [Nat.testBit_shiftRight, Nat.add_assoc]
  exact h _ (by omega)

private theorem jump {s a stop : ℕ} (hv : View s a stop) (ha : a ≤ stop)
    (h : prefixOK s (nextK s) = true) :
    (a + nextK s).Prime ∧ ∀ n, a ≤ n → n.Prime → a + nextK s ≤ n := by
  have hd : nextK s < 256 := Nat.lt_succ_of_le Nat.and_le_right
  have hbit (i : ℕ) (hi : i ≤ nextK s) : (a+i).Prime ↔ nextK s = i := by
    have he : s % (1 <<< (nextK s + 1)) = 1 <<< nextK s := Nat.beq_eq.mp h
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft] at he
    have hh := congrArg (fun n : ℕ => n.testBit i) he
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, decide_eq_true (show i < _ by omega),
      Bool.true_and] at hh
    rw [← hv i (by omega), hh, decide_eq_true_eq]
  refine ⟨(hbit _ le_rfl).mpr rfl, ?_⟩
  intro n hn hnp
  by_contra! hlt
  have h' := (hbit (n-a) (by omega)).mp (by rwa [Nat.add_sub_of_le hn])
  omega

private def ok (p q : ℕ) := (!Nat.beq (power p (q-1) (q*q)) 1) || Nat.beq p 53

-- The second natural number argument at each step is the prime bitmap
-- beginning just after p. Running out of fuel cannot certify a short run.
private def walk (stop : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun p _ => Nat.ble stop p) (fun _ cont p s =>
    Nat.ble stop p ||
    let d := nextK s
    let q := Nat.add p d.succ
    (prefixOK s d && ok p q && cont q (Nat.shiftRight s d.succ)))

private def Good (lo stop : ℕ) := ∀ p, lo ≤ p → p < stop → p.Prime →
    nextPrime p ^ 2 ∣ p ^ (nextPrime p - 1) - 1 → p = 53

private theorem spec (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

private theorem walk_ok {s p stop fuel : ℕ} (hv : View s (p+1) stop)
    (h : walk stop fuel p s = true) : Good p stop := by
  induction fuel generalizing p s with
  | zero =>
    change Nat.ble stop p = true at h
    rw [Nat.ble_eq] at h
    intro n hn hlt
    omega
  | succ k ih =>
    intro n hn hlt hnp hw
    let d := nextK s
    let q := p + (d+1)
    change (Nat.ble stop p || (prefixOK s d && ok p q &&
      walk stop k q (s >>> (d+1)))) = true at h
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hb,ht⟩,hr⟩
    · omega
    obtain ⟨hq,hm⟩ := jump hv (by omega) hb
    have hq' : q = p+1+nextK s := by unfold q d; omega
    have eq : nextPrime p = q := by
      rw [hq']
      exact le_antisymm (Nat.find_min' (Nat.exists_infinite_primes (p+1))
        ⟨Nat.le_add_right _ _,hq⟩) (hm _ (spec p).1 (spec p).2)
    by_cases e : p = n
    · subst n
      rw [eq,pow_two,mod_criterion hnp.pos] at hw
      · rw [ok,Bool.or_eq_true,Bool.not_eq_true',Nat.beq_eq] at ht
        exact ht.resolve_left (by rw [hw]; simp)
      · rw [hq']
        rw [← pow_two]
        exact one_lt_pow₀ hq.one_lt (by decide)
    have hnq : q ≤ n := hq' ▸ hm n (by omega) hnp
    have hv' : View (s >>> (d+1)) (q+1) stop := by
      rw [show q+1 = p+1+(d+1) by unfold q;omega]
      exact advance hv _
    exact ih hv' hr n hnq hlt hnp hw

-- Slice the bitmap into adjacent intervals. Each interval first finds
-- the least prime at or above lo, then checks successive pairs.
private def block (a lo width : ℕ) : Bool :=
  let s := (a >>> lo) % (1 <<< (width+256))
  let d := nextK s
  prefixOK s d && walk (lo+width) 1500 (lo+d) (s >>> (d+1))

private theorem block_ok {a N lo width : ℕ} (ha : Correct a N) (hl : 2 ≤ lo)
    (hn : lo+width+256 ≤ N) (hb : block a lo width = true) : Good lo (lo+width) := by
  let s := (a >>> lo) % (1 <<< (width+256))
  let d := nextK s
  have hv : View s lo (lo+width) := by
    intro i hi
    dsimp only [s]
    rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true (show i < width+256 by omega),
      Bool.true_and, Nat.testBit_shiftRight]
    exact ha _ (by omega) (by omega)
  change (prefixOK s d && walk (lo+width) 1500 (lo+d) (s >>> (d+1))) = true at hb
  obtain ⟨hb,hw⟩ := Bool.and_eq_true _ _ |>.mp hb
  have hm := (jump hv (Nat.le_add_right _ _) hb).2
  have hv' : View (s >>> (d+1)) (lo+d+1) (lo+width) := by
    rw [Nat.add_assoc]
    exact advance hv _
  intro p hp hlt hprime
  exact walk_ok hv' hw p (hm _ hp hprime) hlt hprime

private def blocks (a base width : ℕ) : ℕ → Bool :=
  Nat.rec true (fun i b => b && block a (base + i*width) width)

private theorem join {lo mid hi : ℕ} (l : Good lo mid) (r : Good mid hi) : Good lo hi := by
  intro p hp ht hpp
  rcases lt_or_ge p mid with h|h
  · exact l p hp h hpp
  · exact r p h ht hpp

private theorem blocks_ok {a N base width k : ℕ} (ha : Correct a N) (hl : 2 ≤ base)
    (hn : base + k*width + 256 ≤ N) (h : blocks a base width k = true) :
    Good base (base + k*width) := by
  induction k with
  | zero =>
    intro p hp ht
    omega
  | succ k ih =>
    change (blocks a base width k && block a (base + k*width) width) = true at h
    rw [Bool.and_eq_true] at h
    rw [Nat.succ_mul, ← Nat.add_assoc] at hn ⊢
    exact join (ih (by omega) h.1) (block_ok ha (by omega) hn h.2)

-- eval% only chooses a witness. Its equality to the verified sieve
-- and all six batches of consecutive pairs are checked by the kernel.
private def table := eval% bits 3000300 1732

set_option maxRecDepth 10000 in
private theorem table_correct : Correct table 3000300 := by
  have ht : bits 3000300 1732 = table := by decide +kernel
  rw [← ht]
  exact bits_ok _ _ (by decide)

private def batch (lo : ℕ) := blocks table lo 6250 80

private theorem batch_ok {lo : ℕ} (hl : 2 ≤ lo) (hu : lo ≤ 2500002)
    (h : batch lo = true) : Good lo (lo+500000) := by
  exact blocks_ok (base := lo) (width := 6250) (k := 80) table_correct hl (by omega) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem checked : Good 2 3000002 := by
  have h0 : batch 2 = true := by decide +kernel
  have h1 : batch 500002 = true := by decide +kernel
  have h2 : batch 1000002 = true := by decide +kernel
  have h3 : batch 1500002 = true := by decide +kernel
  have h4 : batch 2000002 = true := by decide +kernel
  have h5 : batch 2500002 = true := by decide +kernel
  exact join (join (join (batch_ok (by decide) (by decide) h0)
                          (batch_ok (by decide) (by decide) h1))
                    (join (batch_ok (by decide) (by decide) h2)
                          (batch_ok (by decide) (by decide) h3)))
              (join (batch_ok (by decide) (by decide) h4)
                    (batch_ok (by decide) (by decide) h5))

private theorem special : nextPrime 53 = 59 := by
  have h : nextPrime 53 ≤ 59 := Nat.find_min' (Nat.exists_infinite_primes (53+1))
    (m := 59) ⟨by decide, by decide⟩
  have hp := (spec 53).2
  have hn := (spec 53).1
  have : ∀ q : ℕ, 54 ≤ q → q ≤ 59 → q.Prime → q = 59 := by
    intro q hlo hhi
    interval_cases q <;> decide
  exact this _ hn h hp

/-- Up to the indicated limit, (53,59) is the only consecutive-prime pair
with the square divisibility. -/
theorem square {p : ℕ} (hp : p.Prime) (hl : p ≤ 3000000) :
    nextPrime p ^ 2 ∣ p ^ (nextPrime p - 1) - 1 ↔ p = 53 := by
  refine ⟨checked p hp.two_le (by omega) hp, ?_⟩
  rintro rfl
  rw [special]
  decide +kernel

/-- No such pair has the cube divisibility, not even (53,59). -/
theorem cube {p : ℕ} (hp : p.Prime) (hl : p ≤ 3000000) :
    ¬ nextPrime p ^ 3 ∣ p ^ (nextPrime p - 1) - 1 := by
  intro h
  have he := (square hp hl).mp ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h)
  rw [he,special] at h
  exact absurd h (by decide +kernel)

end PrimeNeighbours

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H1_R2.H1 := by
  intro p r b hp hlt _ _ _ _ _ h
  exact False.elim (PrimeNeighbours.cube hp (by omega) h)
