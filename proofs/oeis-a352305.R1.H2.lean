import OMAReductions.R_oeis_a352305_R1

/-!
# A352305: optimal sixth smaller summand in the finite window

Index 2*(b+j+1) by j. For a fixed prime 2*d+1, the other summand
is the odd integer at index j-d of the segment, so a single shift finds
all these partitions. Six threshold masks count the distinct smaller
primes. The largest sixth smaller summand is 2137, needed at 62715104.

Credit: @jmillertasirio
-/

namespace SixPairs
open Finset OMA.S_oeis_a352305

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/314846 (comb)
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

private def small := eval% bits 10000 100
private def mark (p : ℕ) := Nat.beq (small &&& (1 <<< p)) 0 == false

private theorem marked {d : ℕ} (hd : d < 5000) : mark (2*d+1) = true ↔ (2*d+1).Prime := by
  by_cases h : d = 0
  · subst d; decide +kernel
  have eq : small = bits 10000 100 := by decide +kernel
  have ht := bits_ok 10000 100 (by decide) (2*d+1) (by omega) (by omega)
  rw [mark, eq, Nat.one_shiftLeft, Nat.and_two_pow, ← ht]
  cases (bits 10000 100).testBit (2*d+1) <;> simp
  rw [← Bool.not_eq_true,Nat.beq_eq]
  positivity

private def W : ℕ := 1001068

private def stripe (b d : ℕ) :=
  let p := 2*d+1
  let s := comb p (W / p + 2)
  if Nat.beq b 0 then s <<< (p+d) else s >>> ((b+p-d)%p)

private def strike (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun d a => if mark (2*d+1) then a ||| stripe b d else a)

private def band (b : ℕ) := ((1 <<< W) - 1) ^^^ strike b 5000

private structure T where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

private def bump (t : T) (x : ℕ) : T :=
  ⟨t.a ||| x, t.b ||| (t.a &&& x), t.c ||| (t.b &&& x),
   t.d ||| (t.c &&& x), t.e ||| (t.d &&& x), t.f ||| (t.e &&& x)⟩

private def hits (b s d : ℕ) :=
  let r := s <<< d
  let l := 2*d+1-b
  (r >>> l) <<< l

private def scan (b s : ℕ) : ℕ → T :=
  Nat.rec ⟨0,0,0,0,0,0⟩ (fun d t => if mark (2*d+1) then bump t (hits b s d) else t)

private def test (k : ℕ) : Bool :=
  let b := k*1000000
  let l := if Nat.beq k 0 then 94 else 1068
  let r := min W (49999999-b)
  Nat.beq (((scan b (band b) 1069).f % (1 <<< r)) >>> l) ((1 <<< (r-l)) - 1)
-- An odd composite has a prime divisor 2*d+1 below 10000. For b=0
-- the first multiple marked must be the *third* multiple of that prime.
private theorem stripe_ok {b j d : ℕ} (hj : j < W) (hp : (2*d+1).Prime)
    (hd : d < b+j) (hdvd : 2*d+1 ∣ 2*(b+j)+1) : (stripe b d).testBit j = true := by
  let p := 2*d+1
  have pos : 0 < p := hp.pos
  have ht : W < (W / p + 1)*p := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have hl : W + p < (W / p + 2)*p := by rw [Nat.succ_mul]; omega
  have hm : p ∣ b + p - d + j := by
    have ha : p ∣ 2 * (b + p - d + j) := by
      rw [show 2 * (b + p - d + j) = 2*(b+j)+1+p by dsimp [p]; omega]
      exact dvd_add hdvd (dvd_refl p)
    refine (hp.dvd_mul.mp ha).resolve_left ?_
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.two_le
    omega
  change (if Nat.beq b 0 then comb p (W/p+2) <<< (p+d)
    else comb p (W/p+2) >>> ((b+p-d)%p)).testBit j = true
  split
  next he =>
    have hz := Nat.beq_eq.mp he
    have dvd : p ∣ j-d := by
      rw [show b+p-d+j = p + (j-d) by dsimp [p]; omega] at hm
      exact (Nat.dvd_add_right (dvd_refl p)).mp hm
    have := Nat.le_of_dvd (by omega : 0 < j-d) dvd
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, teeth pos]
    exact ⟨by omega, by rw [show j-(p+d) = j-d-p by omega]; exact Nat.dvd_sub dvd (dvd_refl p), by omega⟩
  next =>
    rw [Nat.testBit_shiftRight, teeth pos]
    have := Nat.mod_lt (b+p-d) pos
    exact ⟨(((Nat.mod_modEq (b+p-d) p).add_right j).dvd_iff (dvd_refl p)).mpr hm, by omega⟩

private theorem erased {b j d : ℕ} (hs : (stripe b d).testBit j = true)
    (hp : mark (2*d+1) = true) (k : ℕ) (hd : d < k) : (strike b k).testBit j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if mark (2*k+1) then strike b k ||| stripe b k else strike b k).testBit j = true
    by_cases e : d = k
    · subst d; simp [hp,hs]
    · have := ih (by omega); split <;> simp [this]

private theorem prime_at {b j : ℕ} (hj : j < W) (lo : 0 < b+j) (hi : b+j < 50000000)
    (h : (band b).testBit j = true) : (2*(b+j)+1).Prime := by
  let n := 2*(b+j)+1
  change n.Prime
  by_contra hc
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd n
  have ho := hp.eq_two_or_odd.resolve_left (by intro e; rw [e] at hdiv; omega)
  let d := n.minFac/2
  have he : n.minFac = 2*d+1 := by dsimp [d]; omega
  have hl : n.minFac < 10000 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have hl' : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (by intro e; rw [e] at hp; contradiction)
  rw [he] at hp hdiv
  have hbit := erased (stripe_ok hj hp (by omega) hdiv) ((marked (by omega : d < 5000)).mpr hp) 5000 (by omega)
  rw [band,Nat.testBit_xor,hbit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hj] at h
  contradiction
/-- Partitions with smaller prime strictly below M. -/
def below (n M : ℕ) := (range M).filter fun p => p.Prime ∧ (n-p).Prime ∧ p < n-p

private theorem mono {n a b : ℕ} (h : a ≤ b) : below n a ⊆ below n b :=
  filter_subset_filter _ (range_mono h)

private theorem extra {b j d : ℕ} (hj : j < W) (hi : b+j < 50000000)
    (hp : (2*d+1).Prime) (h : (hits b (band b) d).testBit j = true) :
    (below (2*(b+j+1)) (2*d)).card < (below (2*(b+j+1)) (2*(d+1))).card := by
  simp only [hits, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hl,hs,ht⟩ := h
  rw [Nat.add_sub_of_le hl] at hs ht
  have hq := prime_at (j := j-d) (b := b) (by omega) (by omega) (by omega) ht
  apply card_lt_card
  refine ⟨mono (by omega), fun bad => ?_⟩
  have hmem : 2*d+1 ∈ below (2*(b+j+1)) (2*(d+1)) := by
    simp only [below, mem_filter, mem_range]
    rw [show 2*(b+j+1)-(2*d+1) = 2*(b+(j-d))+1 by omega]
    exact ⟨by omega,hp,hq,by omega⟩
  have := mem_range.mp (mem_filter.mp (bad hmem)).1
  omega

private def Good (j m : ℕ) (t : T) : Prop :=
  (t.a.testBit j → 1 ≤ m) ∧ (t.b.testBit j → 2 ≤ m) ∧
  (t.c.testBit j → 3 ≤ m) ∧ (t.d.testBit j → 4 ≤ m) ∧
  (t.e.testBit j → 5 ≤ m) ∧ (t.f.testBit j → 6 ≤ m)

private theorem update {j m n x : ℕ} {t : T} (h : Good j m t) (hm : m ≤ n)
    (hx : x.testBit j → m < n) : Good j n (bump t x) := by
  simp only [Good,bump,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at *
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro (a|a) <;> [exact (ha a).trans hm; exact (Nat.succ_le_succ (Nat.zero_le _)).trans (hx a)]
  all_goals rintro (a|⟨a,b⟩)
  all_goals first | exact (hb a).trans hm | exact (hc a).trans hm | exact (hd a).trans hm |
    exact (he a).trans hm | exact (hf a).trans hm | apply Nat.le_trans _ (hx b); apply Nat.succ_le_succ; solve_by_elim

private theorem scan_ok {b j : ℕ} (hj : j < W) (hi : b+j < 50000000)
    (k : ℕ) (hk : k ≤ 1069) :
    Good j (below (2*(b+j+1)) (2*k)).card (scan b (band b) k) := by
  induction k with
  | zero => simp [Good,scan]
  | succ k ih =>
    have prev := ih (by omega)
    have hm := card_le_card (mono (n := 2*(b+j+1)) (show 2*k ≤ 2*(k+1) by omega))
    change Good _ _ (if mark (2*k+1) then bump (scan b (band b) k) (hits b (band b) k)
      else scan b (band b) k)
    split
    next h => exact update prev hm (extra hj hi ((marked (by omega : k < 5000)).mp h))
    next => unfold Good at *; rcases prev with ⟨a,c,d,e,f,g⟩; exact ⟨fun h => (a h).trans hm,
      fun h => (c h).trans hm,fun h => (d h).trans hm,fun h => (e h).trans hm,
      fun h => (f h).trans hm,fun h => (g h).trans hm⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (k : Fin 50) : test k.val = true := by
  fin_cases k <;> decide +kernel

private theorem read {a l j r : ℕ} (hl : l ≤ j) (hr : j < r)
    (h : Nat.beq ((a % (1 <<< r)) >>> l) ((1 <<< (r-l))-1) = true) : a.testBit j = true := by
  have he := congrArg (fun z : ℕ => z.testBit (j-l)) (Nat.beq_eq.mp h)
  simp only [Nat.one_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.add_sub_of_le hl, Nat.testBit_two_pow_sub_one, decide_eq_true hr,
    decide_eq_true (show j-l < r-l by omega), Bool.true_and] at he
  exact he

theorem upper (n : ℕ) (hn : 188 < n ∧ Even n ∧ n < 100000000) : 6 ≤ (below n 2138).card := by
  obtain ⟨hl,⟨m,rfl⟩,hh⟩ := hn
  let k := (m-1069)/1000000
  let b := k*1000000
  let j := m-1-b
  have he : m+m = 2*(b+j+1) := by dsimp [j,b,k]; omega
  have hw : j < W := by dsimp [W,j,b,k]; omega
  have hi : b+j < 50000000 := by omega
  have h := checked ⟨k,by dsimp [k]; omega⟩
  let l := if Nat.beq k 0 then 94 else 1068
  have hlj : l ≤ j := by
    dsimp only [l]
    split
    next h0 => have := Nat.beq_eq.mp h0; dsimp [j,b]; omega
    next h0 => have : k ≠ 0 := fun e => h0 (Nat.beq_eq.mpr e); dsimp [j,b,k] at *; omega
  have bit := read (a := (scan b (band b) 1069).f) (r := min W (49999999-b)) hlj
    (by omega) h
  rw [he]
  exact (scan_ok hw hi 1069 (by decide)).2.2.2.2.2 bit

-- An upper bound in the reverse direction: the five positions below
-- 2137 which even survive trial division of both primes.
private def product : ℕ → ℕ :=
  Nat.rec 1 (fun i a => if mark (i+1) then a*(i+1) else a)

private theorem no_factor {q : ℕ} (hq : q.Prime) (k : ℕ) (hk : k < q) : ¬q ∣ product k := by
  induction k with
  | zero => exact hq.not_dvd_one
  | succ k ih =>
    change ¬q ∣ (if mark (k+1) then product k * (k+1) else product k)
    split
    · rw [hq.dvd_mul]
      exact not_or.mpr ⟨ih (by omega),fun h => by have := Nat.le_of_dvd (by omega : 0 < k+1) h; omega⟩
    · exact ih (by omega)

private def wheel := eval% product 8000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem necessary : (below 62715104 2137).card ≤ 5 := by
  have hw : wheel = product 8000 := by decide +kernel
  have ht : ((range 2137).filter (fun p => (p = 2 ∨ mark p = true) ∧
      (62715104-p).Coprime wheel)).card ≤ 5 := by decide +kernel
  refine le_trans (card_le_card ?_) ht
  intro p h
  obtain ⟨hr,hp,hq,-⟩ := mem_filter.mp h
  have pr := mem_range.mp hr
  refine mem_filter.mpr ⟨hr,?_,?_⟩
  · rcases hp.eq_two_or_odd with (e|e)
    · exact Or.inl e
    right
    have he : p = 2*(p/2)+1 := by omega
    have hm := marked (show p/2 < 5000 by omega)
    rw [← he] at hm
    exact hm.mpr hp
  · rw [hw]
    exact hq.coprime_iff_not_dvd.mpr (no_factor hq _ (by omega))

theorem sharp (M : ℕ) : (∀ n : ℕ, 188 < n ∧ Even n ∧ n < 100000000 →
    6 ≤ (below n (M+1)).card) ↔ 2137 ≤ M := by
  constructor
  · intro h
    have h' := h 62715104 ⟨by decide,⟨31357552,by decide⟩,by decide⟩
    by_contra! hM
    exact absurd (h'.trans ((card_le_card (mono (by omega : M+1 ≤ 2137))).trans necessary)) (by decide)
  · intro h n hn
    exact (upper n hn).trans (card_le_card (mono (by omega)))

end SixPairs

theorem OMA.solution : OMA.R_oeis_a352305_R1.H2 := by
  intro n hn
  have h := (SixPairs.sharp 2137).mpr le_rfl n hn
  refine h.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨-,a,b,c⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),a,b,c⟩
