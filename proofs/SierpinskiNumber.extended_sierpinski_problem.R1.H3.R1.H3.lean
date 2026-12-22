import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R1_H3_R1

/-!
# Proof of `SierpinskiNumber.extended_sierpinski_problem.R1.H3.R1.H3`

Every `k` in `(78557, 271129)` with `k % 6 = 3` satisfies `k = 78561 + 6 * i` (`i < 32095`)
and has a prime `k * 2 ^ n + 1` with `1 ≤ n ≤ 1200`, contradicting the hypothesis
`∀ n ≤ 1200, (k * 2 ^ n + 1).Composite`.
- For `n = 1..8`, a 1-bit periodic sieve on the 32095-bit index mask certifies primality for
  27048 values of `k`.
- For the remaining 5047 values of `k`, explicit Proth witnesses `(n, a)` with
  `19 ≤ n ≤ 1200` certify primality via Proth's theorem.

Credit: @josephabickel
-/

namespace OMA.P_SierpH3

open OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H3_R1

private theorem proth_prime_local {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlt : k < 2 ^ n)
    (hdvd : k * 2 ^ n + 1 ∣ a ^ (k * 2 ^ (n - 1)) + 1) :
    (k * 2 ^ n + 1).Prime := by
  set N := k * 2 ^ n + 1
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have h2 : 2 ≤ k * 2 ^ n := le_trans h1 (Nat.le_mul_of_pos_left _ hk)
    omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have h2N : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_pow : p ∣ a ^ (k * 2 ^ (n - 1)) + 1 := hp_dvd.trans hdvd
  have hneg1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = -1 := by
    have h0 : ((a ^ (k * 2 ^ (n - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_pow
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hone : (a : ZMod p) ^ (k * 2 ^ n) = 1 := by
    have hexp : k * 2 ^ n = k * 2 ^ (n - 1) + k * 2 ^ (n - 1) := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [this]; ring
    rw [hexp, pow_add, hneg1]
    ring
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (mul_pos hk (pow_pos (by decide) _)).ne'] at hneg1
    exact one_ne_zero (neg_eq_zero.mp hneg1.symm)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  set d := orderOf (a : ZMod p)
  have hd_dvd_full : d ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hone
  have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_not_half : ¬ d ∣ k * 2 ^ (n - 1) := by
    intro hdvd_h
    have h1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_h
    rw [hneg1] at h1
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hp2
    have := hp.two_le
    omega
  have h2n_dvd_d : 2 ^ n ∣ d := by
    obtain ⟨u, v, hu, hv, hduv⟩ := dvd_mul.mp hd_dvd_full
    obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    have he_eq : e = n := by
      by_contra hne
      have hle' : e ≤ n - 1 := by omega
      have hdiv_h : d ∣ k * 2 ^ (n - 1) := by
        rw [hduv]
        exact Nat.mul_dvd_mul hu (pow_dvd_pow 2 hle')
      exact hd_not_half hdiv_h
    rw [hduv, he_eq]
    exact dvd_mul_left (2 ^ n) u
  have h2n_dvd_p1 : 2 ^ n ∣ p - 1 := h2n_dvd_d.trans hd_dvd_p1
  have hp_gt : 2 ^ n < p := by
    have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hp1_pos h2n_dvd_p1
    omega
  have hsq : N < p * p := by
    have h2pos : 0 < 2 ^ n := pow_pos (by decide) n
    have h1 : 2 ^ n + 1 ≤ p := by omega
    have h2 : (2 ^ n + 1) * (2 ^ n + 1) ≤ p * p := Nat.mul_le_mul h1 h1
    have h3 : k * 2 ^ n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_right hlt h2pos
    have h4 : N < (2 ^ n + 1) * (2 ^ n + 1) := by dsimp [N]; nlinarith
    omega
  by_contra hnp
  have hle_sq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  omega

def apMaskGo (L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, s, acc =>
    if L ≤ s then acc
    else apMaskGo L fuel (s + s) (acc ||| (acc <<< s))

def apMask (step L : ℕ) : ℕ := apMaskGo L 16 step 1

private theorem apMaskGo_bit_dvd {L fuel s acc step : ℕ} (hs : step ∣ s)
    (hacc : ∀ m, acc.testBit m = true → step ∣ m) :
    ∀ m, (apMaskGo L fuel s acc).testBit m = true → step ∣ m := by
  induction fuel generalizing s acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold apMaskGo
    split
    · exact hacc
    · refine ih (dvd_add hs hs) ?_
      intro m hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with h1 | h2
      · exact hacc m h1
      · rw [Nat.testBit_shiftLeft] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have hd := hacc (m - s) h2.2
        have hsum : m = (m - s) + s := (Nat.sub_add_cancel h2.1).symm
        rw [hsum]
        exact dvd_add hd hs

private theorem apMask_bit_dvd {step L m : ℕ} (hm : (apMask step L).testBit m = true) :
    step ∣ m := by
  refine apMaskGo_bit_dvd (dvd_refl step) ?_ m hm
  intro x hx
  have hx0 : x = 0 := by
    have h1 : (1 : ℕ) = 2 ^ 0 := rfl
    rw [h1, Nat.testBit_two_pow] at hx
    exact (by simpa using hx : 0 = x).symm
  subst hx0
  exact dvd_zero step

private theorem apMaskGo_bit_true {L fuel t step acc : ℕ} (_hstep : 0 < step)
    (hcov : ∀ j < 2 ^ t, acc.testBit (j * step) = true) :
    ∀ j, j * step < L → j < 2 ^ (t + fuel) →
      (apMaskGo L fuel (2 ^ t * step) acc).testBit (j * step) = true := by
  induction fuel generalizing t acc with
  | zero =>
    intro j _ hj
    exact hcov j (by simpa using hj)
  | succ fuel ih =>
    unfold apMaskGo
    split
    · rename_i hLs
      intro j hjL _
      have hj : j < 2 ^ t := by nlinarith
      exact hcov j hj
    · intro j hjL hj
      have h2s : 2 ^ t * step + 2 ^ t * step = 2 ^ (t + 1) * step := by
        rw [pow_succ]; ring
      rw [h2s]
      refine ih (t := t + 1) ?_ j hjL (by rw [show t + 1 + fuel = t + (fuel + 1) by omega]; exact hj)
      intro u hu
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hu1 : u < 2 ^ t
      · exact Or.inl (hcov u hu1)
      · right
        rw [Nat.testBit_shiftLeft]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hge : 2 ^ t * step ≤ u * step := Nat.mul_le_mul_right step (by omega)
        refine ⟨hge, ?_⟩
        have hsub : u * step - 2 ^ t * step = (u - 2 ^ t) * step := by
          rw [Nat.sub_mul]
        rw [hsub]
        have hu2 : u - 2 ^ t < 2 ^ t := by rw [pow_succ] at hu; omega
        exact hcov (u - 2 ^ t) hu2

private theorem apMask_bit_true {step L j : ℕ} (hstep : 0 < step) (hL : L ≤ 65536)
    (hj : j * step < L) : (apMask step L).testBit (j * step) = true := by
  unfold apMask
  have hgoal : (apMaskGo L 16 (2 ^ 0 * step) 1).testBit (j * step) = true := by
    refine apMaskGo_bit_true hstep ?_ j hj ?_
    · intro u hu
      have hu0 : u = 0 := by omega
      subst hu0
      simp
    · have : j < 65536 := by nlinarith
      simpa using this
  simpa using hgoal

def compMaskGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, d, acc => compMaskGo rem (d + 1) (acc ||| (apMask d 8333 <<< (2 * d)))

def compMask : ℕ := compMaskGo 91 2 0

private theorem compMaskGo_composite {rem d acc p : ℕ} (hd : 2 ≤ d)
    (hacc : acc.testBit p = true → ¬ p.Prime) :
    (compMaskGo rem d acc).testBit p = true → ¬ p.Prime := by
  induction rem generalizing d acc with
  | zero => exact hacc
  | succ rem ih =>
    unfold compMaskGo
    refine ih (by omega) ?_
    intro hm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with h1 | h2
    · exact hacc h1
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hdvd : d ∣ p - 2 * d := apMask_bit_dvd h2.2
      have hdvd_p : d ∣ p := by
        have hsum : p = (p - 2 * d) + 2 * d := (Nat.sub_add_cancel h2.1).symm
        rw [hsum]
        exact dvd_add hdvd (dvd_mul_left d 2)
      intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd_p with h | h <;> omega

private theorem compMask_prime_false {p : ℕ} (hp : p.Prime) :
    compMask.testBit p = false := by
  cases h : compMask.testBit p
  · rfl
  · exfalso
    exact compMaskGo_composite (by decide : 2 ≤ 2) (by simp) h hp

def powModPure (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % N else acc
      powModPure N fuel ((base * base) % N) (exp / 2) acc'

def findRoot (n p : ℕ) : ℕ :=
  let a := (6 <<< n) % p
  let b := ((78561 <<< n) + 1) % p
  let rhs := (p - b) % p
  (rhs * powModPure p 14 a (p - 2) 1) % p

def sieveLoop (cm n : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, acc => (true, acc)
  | rem + 1, p, acc =>
    if cm.testBit p then
      sieveLoop cm n rem (p + 1) acc
    else
      let r := findRoot n p
      if r < p && (((78561 + 6 * r) <<< n) + 1) % p == 0 then
        sieveLoop cm n rem (p + 1) (acc ||| (apMask p 32095 <<< r))
      else
        (false, acc)

private theorem sieveLoop_sound {cm n rem start acc hit : ℕ}
    (hs : sieveLoop cm n rem start acc = (true, hit)) :
    (∀ i, acc.testBit i = true → hit.testBit i = true) ∧
    (∀ p, start ≤ p → p < start + rem → cm.testBit p = false →
      ∃ r < p, (((78561 + 6 * r) <<< n) + 1) % p = 0 ∧
        ∀ i, (apMask p 32095 <<< r).testBit i = true → hit.testBit i = true) := by
  induction rem generalizing start acc with
  | zero =>
    unfold sieveLoop at hs
    injection hs with _ hacc
    subst hacc
    exact ⟨fun _ h => h, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    unfold sieveLoop at hs
    by_cases hcm : cm.testBit start = true
    · rw [if_pos hcm] at hs
      obtain ⟨hmono, hrest⟩ := ih hs
      refine ⟨hmono, fun p hp1 hp2 hcp => ?_⟩
      have hne : p ≠ start := fun he => by rw [he, hcm] at hcp; contradiction
      exact hrest p (by omega) (by omega) hcp
    · rw [if_neg hcm] at hs
      dsimp only at hs
      set r := findRoot n start
      by_cases hok : (r < start && (((78561 + 6 * r) <<< n) + 1) % start == 0) = true
      · rw [if_pos hok] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨hmono, hrest⟩ := ih hs
        refine ⟨fun i hi => hmono i (by rw [Nat.testBit_or, hi]; rfl), fun p hp1 hp2 hcp => ?_⟩
        by_cases hpeq : p = start
        · subst hpeq
          exact ⟨r, hok.1, hok.2, fun i hi => hmono i (by rw [Nat.testBit_or, hi]; simp)⟩
        · exact hrest p (by omega) (by omega) hcp
      · rw [if_neg hok] at hs
        simp at hs

private theorem sieve_cert_prime {n B hit i : ℕ} (hn : 1 ≤ n) (hi : i < 32095)
    (hB : 271129 * 2 ^ n + 1 < B * B) (hB5 : 5 ≤ B)
    (hs : sieveLoop compMask n (B - 4) 5 0 = (true, hit))
    (hbit : hit.testBit i = false) :
    ((78561 + 6 * i) * 2 ^ n + 1).Prime := by
  set k := 78561 + 6 * i
  set N := k * 2 ^ n + 1
  have hk_lt : k < 271129 := by dsimp [k]; omega
  have hN_ge2 : 2 ≤ N := by
    have h2n : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have : 2 ≤ k * 2 ^ n := le_trans h2n (Nat.le_mul_of_pos_left _ (by dsimp [k]; omega))
    omega
  have hN_lt : N < B * B := by
    have : k * 2 ^ n + 1 ≤ 271129 * 2 ^ n + 1 := by
      have := Nat.mul_le_mul_right (2 ^ n) hk_lt.le; omega
    omega
  by_contra hnp
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_sq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt_B : p < B := by nlinarith
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_dvd
    have h2N : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
    omega
  have hp_ne3 : p ≠ 3 := by
    intro h3; rw [h3] at hp_dvd
    have h3N : N % 3 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have h3k : 3 ∣ k := ⟨26187 + 2 * i, by dsimp [k]; omega⟩
    have h3mul : (k * 2 ^ n) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3k _)
    omega
  have hp_ne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hcm : compMask.testBit p = false := compMask_prime_false hp
  obtain ⟨_, hrest⟩ := sieveLoop_sound hs
  have hp_range : p < 5 + (B - 4) := by omega
  obtain ⟨r, hrp, hr0, hhit⟩ := hrest p hp5 hp_range hcm
  rw [Nat.shiftLeft_eq] at hr0
  have hdvd_r : p ∣ (78561 + 6 * r) * 2 ^ n + 1 := Nat.dvd_of_mod_eq_zero hr0
  have hdvd_i : p ∣ (78561 + 6 * i) * 2 ^ n + 1 := hp_dvd
  have hcop6 : ¬ p ∣ 6 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    rcases (show p = 5 ∨ p = 6 by omega) with h5 | h6
    · rw [h5] at hd; exact absurd hd (by decide)
    · rw [h6] at hp; exact absurd hp (by decide)
  have hcop2 : ¬ p ∣ 2 ^ n := fun hd =>
    hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hri : r ≤ i := by
    by_contra hlt
    have hd_sub : p ∣ ((78561 + 6 * r) * 2 ^ n + 1) - ((78561 + 6 * i) * 2 ^ n + 1) :=
      Nat.dvd_sub hdvd_r hdvd_i
    have heq : ((78561 + 6 * r) * 2 ^ n + 1) - ((78561 + 6 * i) * 2 ^ n + 1) =
        6 * 2 ^ n * (r - i) := by
      zify [show i ≤ r by omega,
        show (78561 + 6 * i) * 2 ^ n + 1 ≤ (78561 + 6 * r) * 2 ^ n + 1 by
          have := Nat.mul_le_mul_right (2 ^ n) (show 78561 + 6 * i ≤ 78561 + 6 * r by omega); omega]
      ring
    rw [heq] at hd_sub
    have hd1 : p ∣ (r - i) := by
      rcases hp.dvd_mul.mp hd_sub with h62 | hri'
      · rcases hp.dvd_mul.mp h62 with h6 | h2
        · exact absurd h6 hcop6
        · exact absurd h2 hcop2
      · exact hri'
    have hle := Nat.le_of_dvd (by omega) hd1
    omega
  have hd_sub : p ∣ ((78561 + 6 * i) * 2 ^ n + 1) - ((78561 + 6 * r) * 2 ^ n + 1) :=
    Nat.dvd_sub hdvd_i hdvd_r
  have heq : ((78561 + 6 * i) * 2 ^ n + 1) - ((78561 + 6 * r) * 2 ^ n + 1) =
      6 * 2 ^ n * (i - r) := by
    zify [hri,
      show (78561 + 6 * r) * 2 ^ n + 1 ≤ (78561 + 6 * i) * 2 ^ n + 1 by
        have := Nat.mul_le_mul_right (2 ^ n) (show 78561 + 6 * r ≤ 78561 + 6 * i by omega); omega]
    ring
  rw [heq] at hd_sub
  have hd_ir : p ∣ (i - r) := by
    rcases hp.dvd_mul.mp hd_sub with h62 | hir'
    · rcases hp.dvd_mul.mp h62 with h6 | h2
      · exact absurd h6 hcop6
      · exact absurd h2 hcop2
    · exact hir'
  obtain ⟨j, hj⟩ := hd_ir
  have hjmul : j * p < 32095 := by rw [mul_comm, ← hj]; omega
  have hbit_ap : (apMask p 32095 <<< r).testBit i = true := by
    rw [Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hri, ?_⟩
    rw [hj, mul_comm]
    exact apMask_bit_true (by omega) (by decide) hjmul
  have htrue := hhit i hbit_ap
  rw [hbit] at htrue
  contradiction

def powModGo (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % N else acc
      powModGo N fuel ((base * base) % N) (exp / 2) acc'

def sqModIter (N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => sqModIter N m ((x * x) % N)

def prothCheck (k n a : ℕ) : Bool :=
  let N := (k <<< n) + 1
  let x := powModGo N 20 (a % N) k 1
  let y := sqModIter N (n - 1) x
  y == N - 1

private theorem powModGo_spec (N fuel base exp acc : ℕ) (hfuel : exp < 2 ^ fuel) :
    powModGo N fuel base exp acc ≡ acc * base ^ exp [MOD N] := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he0 : exp = 0 := by simp at hfuel; omega
    subst he0
    simp [powModGo, Nat.ModEq]
  | succ fuel ih =>
    unfold powModGo
    by_cases he0 : exp = 0
    · subst he0; simp [Nat.ModEq]
    · simp only [beq_iff_eq, he0, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
      have hrec := ih ((base * base) % N) (exp / 2)
        (if exp % 2 == 1 then (acc * base) % N else acc) hhalf
      have hpow_mod : ((base * base) % N) ^ (exp / 2) ≡ (base * base) ^ (exp / 2) [MOD N] :=
        (Nat.mod_modEq _ N).pow _
      have hbase2 : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← sq, ← pow_mul]
      rcases Nat.mod_two_eq_zero_or_one exp with h0 | h1
      · simp only [h0, beq_iff_eq] at hrec ⊢
        have hexp : exp = 2 * (exp / 2) := by omega
        calc powModGo N fuel ((base * base) % N) (exp / 2) acc
            ≡ acc * ((base * base) % N) ^ (exp / 2) [MOD N] := hrec
          _ ≡ acc * (base * base) ^ (exp / 2) [MOD N] := hpow_mod.mul_left acc
          _ = acc * base ^ exp := by rw [hbase2]; conv_rhs => rw [hexp]
      · simp only [h1, beq_iff_eq, ↓reduceIte] at hrec ⊢
        have hexp : exp = 1 + 2 * (exp / 2) := by omega
        have hacc_mod : (acc * base) % N ≡ acc * base [MOD N] := Nat.mod_modEq _ N
        calc powModGo N fuel ((base * base) % N) (exp / 2) ((acc * base) % N)
            ≡ ((acc * base) % N) * ((base * base) % N) ^ (exp / 2) [MOD N] := hrec
          _ ≡ (acc * base) * (base * base) ^ (exp / 2) [MOD N] := hacc_mod.mul hpow_mod
          _ = acc * base ^ exp := by
            rw [hbase2, show base ^ exp = base * base ^ (2 * (exp / 2)) by
              conv_lhs => rw [hexp, pow_add, pow_one]]
            ring

private theorem sqModIter_spec (N m x : ℕ) :
    sqModIter N m x ≡ x ^ (2 ^ m) [MOD N] := by
  induction m generalizing x with
  | zero => simp [sqModIter, Nat.ModEq]
  | succ m ih =>
    unfold sqModIter
    have hrec := ih ((x * x) % N)
    have hsq : ((x * x) % N) ^ (2 ^ m) ≡ (x * x) ^ (2 ^ m) [MOD N] := (Nat.mod_modEq _ N).pow _
    calc sqModIter N m ((x * x) % N)
        ≡ ((x * x) % N) ^ (2 ^ m) [MOD N] := hrec
      _ ≡ (x * x) ^ (2 ^ m) [MOD N] := hsq
      _ = x ^ (2 ^ (m + 1)) := by rw [← sq, ← pow_mul, pow_succ']

private theorem prothCheck_prime {k n a : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < 2 ^ 19)
    (hn19 : 19 ≤ n) (hchk : prothCheck k n a = true) :
    (k * 2 ^ n + 1).Prime := by
  unfold prothCheck at hchk
  simp only [Nat.shiftLeft_eq, beq_iff_eq] at hchk
  set N := k * 2 ^ n + 1
  have h1 : powModGo N 20 (a % N) k 1 ≡ a ^ k [MOD N] := by
    have hp := powModGo_spec N 20 (a % N) k 1 (by omega)
    rw [one_mul] at hp
    exact hp.trans ((Nat.mod_modEq a N).pow k)
  have h2 : sqModIter N (n - 1) (powModGo N 20 (a % N) k 1) ≡ a ^ (k * 2 ^ (n - 1)) [MOD N] := by
    calc sqModIter N (n - 1) (powModGo N 20 (a % N) k 1)
        ≡ (powModGo N 20 (a % N) k 1) ^ (2 ^ (n - 1)) [MOD N] := sqModIter_spec N (n - 1) _
      _ ≡ (a ^ k) ^ (2 ^ (n - 1)) [MOD N] := h1.pow _
      _ = a ^ (k * 2 ^ (n - 1)) := by rw [← pow_mul]
  rw [hchk] at h2
  have hdvd : N ∣ a ^ (k * 2 ^ (n - 1)) + 1 := by
    have hadd : (N - 1) + 1 ≡ a ^ (k * 2 ^ (n - 1)) + 1 [MOD N] := h2.add_right 1
    have hN1 : (N - 1) + 1 = N := rfl
    rw [hN1] at hadd
    exact (Nat.modEq_zero_iff_dvd).mp (hadd.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)))
  have hlt : k < 2 ^ n := lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) hn19)
  exact proth_prime_local hk1 (by omega) hlt hdvd

def certMask (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  L.foldl (fun acc t => acc ||| (1 <<< t.1)) 0

private theorem certMask_foldl_mem {L : List (ℕ × ℕ × ℕ)} {acc i : ℕ}
    (h : (L.foldl (fun a t => a ||| (1 <<< t.1)) acc).testBit i = true) :
    acc.testBit i = true ∨ ∃ n a, (i, n, a) ∈ L := by
  induction L generalizing acc with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h1 | ⟨n, a, hmem⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with hacc | hhd
      · exact Or.inl hacc
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hhd
        simp only [decide_eq_true_eq] at hhd
        rcases hd with ⟨i0, n0, a0⟩
        dsimp only at hhd
        subst hhd
        exact Or.inr ⟨n0, a0, List.mem_cons_self ..⟩
    · exact Or.inr ⟨n, a, List.mem_cons_of_mem _ hmem⟩

private theorem certMask_mem {L : List (ℕ × ℕ × ℕ)} {i : ℕ}
    (h : (certMask L).testBit i = true) : ∃ n a, (i, n, a) ∈ L := by
  rcases certMask_foldl_mem h with h0 | h1
  · simp at h0
  · exact h1

def sieveSpecs : List (ℕ × ℕ) :=
  [(1, 737), (2, 1042), (3, 1473), (4, 2083), (5, 2946), (6, 4166), (7, 5892), (8, 8332)]

def allSieveGo (cm : ℕ) : List (ℕ × ℕ) → ℕ → Bool × ℕ
  | [], acc => (true, acc)
  | (n, B) :: rest, acc =>
    match sieveLoop cm n (B - 4) 5 0 with
    | (true, hit) => allSieveGo cm rest (acc &&& hit)
    | (false, _) => (false, 0)

def allSieve : Bool × ℕ :=
  allSieveGo compMask sieveSpecs ((1 <<< 32095) - 1)

private theorem allSieveGo_sound {cm : ℕ} {specs : List (ℕ × ℕ)} {acc surv i : ℕ}
    (hgo : allSieveGo cm specs acc = (true, surv))
    (hacc : acc.testBit i = true) (hsurv : surv.testBit i = false) :
    ∃ n B hit, (n, B) ∈ specs ∧ sieveLoop cm n (B - 4) 5 0 = (true, hit) ∧ hit.testBit i = false := by
  induction specs generalizing acc with
  | nil =>
    unfold allSieveGo at hgo
    injection hgo with _ heq
    rw [heq, hsurv] at hacc
    contradiction
  | cons hd tl ih =>
    rcases hd with ⟨n, B⟩
    unfold allSieveGo at hgo
    cases hr : sieveLoop cm n (B - 4) 5 0 with
    | mk ok hit =>
      rw [hr] at hgo
      cases ok with
      | false => simp at hgo
      | true =>
        dsimp only at hgo
        by_cases hhit : hit.testBit i = false
        · exact ⟨n, B, hit, List.mem_cons_self .., hr, hhit⟩
        · have hht : hit.testBit i = true := by cases h : hit.testBit i <;> simp_all
          have hacc' : (acc &&& hit).testBit i = true := by rw [Nat.testBit_and, hacc, hht]; rfl
          obtain ⟨n', B', hit', hmem, hloop, hbit⟩ := ih hgo hacc'
          exact ⟨n', B', hit', List.mem_cons_of_mem _ hmem, hloop, hbit⟩

private theorem sieveSpecs_valid :
    sieveSpecs.all (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ 1200 ∧ 5 ≤ p.2 ∧ 271129 * 2 ^ p.1 + 1 < p.2 * p.2)) = true := by
  decide +kernel

def certs0 : List (ℕ × ℕ × ℕ) := [(2, 21, 5), (55, 24, 5), (95, 39, 23), (146, 20, 5), (200, 21, 5), (270, 47, 7), (352, 28, 17), (457, 22, 5), (505, 19, 7), (560, 32, 5), (640, 20, 5), (701, 26, 11), (743, 35, 5), (820, 25, 5), (873, 29, 11), (916, 22, 7), (970, 29, 5), (1005, 21, 5), (1076, 22, 7), (1121, 22, 7), (1198, 37, 7), (1233, 22, 5), (1306, 44, 5), (1349, 21, 7), (1405, 25, 5), (1443, 62, 5), (1481, 20, 5), (1522, 33, 5), (1573, 21, 7), (1625, 20, 5), (1662, 22, 5), (1712, 20, 7), (1746, 19, 5), (1801, 34, 17), (1842, 80, 11), (1880, 29, 5), (1940, 28, 5), (2001, 24, 5), (2050, 24, 5), (2097, 50, 5), (2137, 52, 13), (2210, 19, 7), (2270, 64, 5), (2305, 19, 11), (2372, 29, 5), (2397, 21, 5), (2475, 47, 7), (2526, 20, 5), (2584, 28, 7), (2613, 207, 5), (2676, 27, 5), (2769, 20, 7), (2847, 25, 5), (2930, 21, 5), (2982, 20, 11), (3029, 37, 7), (3073, 19, 5), (3120, 19, 7), (3187, 193, 5), (3221, 31, 5), (3327, 21, 5), (3370, 23, 7), (3416, 26, 11), (3455, 108, 5), (3501, 40, 5), (3574, 32, 7), (3626, 31, 5), (3673, 59, 5), (3718, 19, 5), (3784, 26, 7), (3817, 52, 11), (3893, 19, 5), (3950, 19, 13), (4054, 25, 7), (4093, 23, 5), (4126, 23, 5), (4188, 19, 5), (4244, 33, 7), (4286, 27, 5), (4330, 23, 7), (4431, 34, 11), (4490, 19, 13), (4530, 32, 5), (4572, 34, 5), (4627, 20, 23), (4680, 20, 5), (4702, 24, 7), (4771, 20, 5), (4831, 31, 5), (4877, 20, 11), (4927, 20, 7), (4949, 26, 17), (5013, 34, 5), (5067, 41, 5), (5163, 29, 7), (5203, 37, 13), (5242, 25, 5), (5292, 20, 11), (5362, 21, 5), (5434, 21, 7), (5478, 33, 13), (5538, 19, 5), (5590, 21, 5), (5627, 30, 5), (5658, 21, 7), (5717, 21, 5), (5792, 22, 5), (5846, 19, 5), (5880, 43, 11), (5939, 27, 7), (5987, 58, 5), (6034, 32, 19), (6067, 42, 5), (6108, 21, 11), (6213, 30, 5), (6250, 21, 5), (6307, 33, 5), (6351, 24, 5), (6408, 37, 13), (6462, 553, 5), (6505, 28, 5), (6540, 21, 5), (6605, 20, 5), (6661, 92, 5), (6706, 23, 5), (6767, 34, 5), (6827, 36, 7), (6893, 23, 5), (6951, 24, 5), (6995, 19, 13), (7077, 21, 5), (7142, 22, 5), (7172, 38, 5), (7243, 22, 5), (7305, 23, 7), (7343, 19, 5), (7387, 42, 5), (7453, 19, 5), (7492, 34, 5), (7529, 23, 7), (7640, 37, 5), (7675, 24, 5), (7712, 30, 5), (7778, 22, 5), (7856, 31, 5), (7888, 23, 5), (7941, 22, 11), (7987, 24, 13), (8026, 27, 5), (8087, 40, 31), (8146, 20, 5), (8210, 32, 5), (8257, 20, 7), (8295, 109, 5), (8361, 23, 5), (8406, 26, 7), (8460, 24, 5), (8491, 27, 5), (8558, 21, 11), (8593, 30, 5), (8647, 22, 5), (8703, 27, 5), (8745, 27, 7), (8813, 43, 5), (8871, 22, 11), (8903, 23, 5), (8967, 25, 5), (9008, 19, 5), (9060, 36, 5), (9097, 21, 5), (9150, 35, 19), (9227, 34, 5), (9291, 19, 5), (9345, 35, 11), (9404, 22, 11), (9491, 32, 5), (9545, 29, 5), (9599, 28, 13), (9642, 22, 5), (9675, 92, 5), (9711, 27, 5), (9774, 19, 11), (9808, 26, 5), (9863, 23, 5), (9916, 35, 5), (9965, 72, 5), (10015, 55, 7), (10070, 21, 5), (10103, 37, 11), (10153, 23, 5), (10196, 20, 5), (10280, 21, 5), (10329, 39, 11), (10398, 78, 5), (10474, 19, 13), (10526, 24, 5), (10595, 27, 29), (10650, 25, 5), (10733, 30, 5), (10770, 33, 5), (10810, 24, 5), (10873, 34, 5), (10915, 31, 11), (10952, 41, 5), (11002, 22, 5), (11055, 43, 13), (11113, 42, 5), (11172, 26, 5), (11235, 73, 5), (11264, 26, 19), (11306, 23, 5), (11350, 21, 5), (11421, 104, 5), (11466, 23, 5), (11527, 20, 13), (11575, 35, 7), (11657, 93, 5), (11736, 51, 5), (11769, 51, 7), (11812, 20, 7), (11878, 37, 7), (11899, 19, 7), (11936, 20, 5), (11983, 22, 5), (12065, 21, 5), (12103, 93, 13), (12184, 23, 7), (12227, 29, 5), (12280, 61, 5), (12336, 30, 7), (12371, 40, 5), (12426, 179, 5), (12491, 40, 5), (12580, 20, 5), (12632, 24, 11), (12665, 21, 5), (12708, 34, 5), (12737, 60, 13), (12788, 21, 13), (12833, 57, 7), (12895, 20, 5), (12940, 29, 5), (13013, 39, 5), (13051, 20, 5), (13126, 34, 7), (13149, 21, 7), (13199, 20, 7), (13273, 23, 5), (13316, 19, 5), (13396, 35, 5), (13438, 25, 7), (13485, 19, 23), (13511, 19, 5), (13575, 40, 5), (13631, 24, 5), (13700, 20, 5), (13755, 23, 11), (13791, 35, 5), (13816, 22, 7), (13871, 51, 5), (13907, 21, 5), (13960, 24, 5), (14029, 40, 7), (14102, 21, 5), (14141, 22, 7), (14187, 21, 5), (14222, 21, 5), (14275, 19, 11), (14317, 21, 5), (14366, 54, 7), (14417, 24, 11), (14490, 19, 13), (14536, 27, 5), (14585, 24, 5), (14632, 22, 5), (14688, 21, 7), (14743, 35, 5), (14795, 24, 5), (14842, 49, 5), (14886, 20, 5), (14947, 28, 11), (14994, 23, 11), (15051, 19, 5), (15079, 25, 7), (15117, 30, 5), (15199, 22, 11), (15298, 30, 5), (15327, 56, 7), (15412, 37, 5), (15449, 21, 13), (15481, 20, 5), (15513, 19, 5), (15576, 38, 13), (15610, 19, 13), (15665, 57, 5), (15720, 23, 11), (15779, 23, 11), (15823, 23, 5), (15901, 20, 5), (15934, 21, 7), (15996, 22, 7), (16039, 19, 13), (16076, 30, 11), (16156, 34, 23), (16208, 19, 5), (16270, 19, 19), (16311, 22, 7), (16356, 26, 7), (16382, 25, 5), (16456, 19, 5), (16508, 33, 7), (16538, 21, 13), (16589, 23, 7), (16657, 30, 5), (16751, 42, 19), (16794, 22, 7), (16891, 39, 5), (16930, 47, 7), (16969, 20, 19), (17001, 19, 5), (17075, 31, 11), (17117, 22, 5), (17189, 21, 11), (17220, 20, 5), (17257, 25, 5), (17311, 98, 11), (17359, 22, 7), (17434, 20, 7), (17502, 30, 5), (17551, 22, 19), (17665, 20, 5), (17698, 22, 5), (17722, 56, 11), (17756, 27, 5), (17815, 19, 11), (17851, 22, 7), (17893, 23, 5), (17926, 19, 5), (17964, 24, 7), (18035, 19, 11), (18071, 48, 5), (18117, 44, 11), (18153, 39, 5), (18201, 26, 11), (18253, 246, 5), (18302, 66, 5), (18358, 41, 7), (18398, 37, 13), (18448, 29, 7), (18521, 26, 7), (18568, 23, 5), (18622, 54, 5), (18663, 50, 5), (18705, 25, 5), (18750, 21, 5), (18800, 43, 7), (18853, 22, 5), (18903, 29, 7), (18957, 26, 5), (19006, 32, 5), (19048, 25, 7), (19079, 26, 7), (19119, 24, 7), (19177, 29, 5), (19227, 24, 7), (19264, 19, 13), (19301, 30, 7), (19329, 24, 7), (19373, 21, 19), (19427, 46, 5), (19452, 21, 5), (19485, 41, 5), (19532, 40, 13), (19575, 87, 7), (19620, 20, 5), (19666, 23, 5), (19723, 27, 5), (19763, 33, 7), (19819, 66, 7), (19861, 28, 5), (19907, 22, 5), (19964, 22, 11), (20012, 20, 7), (20063, 26, 5), (20122, 41, 5), (20174, 22, 11), (20213, 51, 5), (20239, 22, 11), (20298, 19, 5), (20350, 71, 11), (20400, 28, 5), (20437, 29, 5), (20486, 24, 5), (20526, 186, 7), (20564, 24, 7), (20628, 23, 5), (20689, 21, 11), (20756, 20, 5), (20801, 23, 5), (20857, 24, 13), (20907, 28, 7), (20954, 20, 7), (21013, 29, 7), (21056, 19, 5), (21107, 72, 7), (21150, 28, 5), (21226, 19, 5), (21282, 88, 11), (21354, 27, 11), (21405, 27, 11), (21468, 23, 5), (21498, 29, 11), (21560, 35, 11), (21629, 23, 7), (21666, 67, 5), (21702, 28, 11), (21756, 20, 5), (21793, 22, 5), (21850, 21, 5), (21897, 53, 5), (21950, 19, 7), (21995, 23, 11), (22037, 22, 5), (22085, 21, 5), (22125, 32, 5), (22163, 31, 5), (22241, 22, 11), (22298, 34, 5), (22335, 29, 5), (22371, 32, 5), (22401, 19, 5), (22443, 19, 5), (22497, 37, 5), (22565, 53, 5), (22626, 28, 5), (22659, 25, 11), (22727, 22, 5), (22748, 23, 5), (22837, 22, 5), (22867, 20, 11), (22894, 23, 7), (22952, 20, 7), (22983, 19, 5), (23057, 24, 19), (23112, 24, 7), (23145, 43, 11), (23176, 22, 7), (23216, 39, 5), (23291, 31, 5), (23335, 72, 5), (23374, 22, 7), (23398, 39, 5), (23451, 134, 11), (23475, 24, 5), (23541, 19, 5), (23581, 26, 11), (23639, 19, 11), (23670, 33, 5), (23731, 20, 5), (23774, 25, 11), (23819, 23, 13), (23888, 27, 5), (23930, 24, 5), (23976, 20, 5), (24028, 38, 5), (24075, 36, 5), (24118, 30, 5), (24152, 46, 5), (24222, 36, 7), (24338, 26, 5), (24388, 34, 5), (24434, 24, 13), (24488, 21, 7), (24567, 33, 5), (24633, 23, 5), (24695, 21, 5), (24761, 39, 5), (24828, 19, 5), (24888, 21, 7), (24945, 29, 5), (24981, 19, 5), (25031, 32, 5), (25066, 22, 7), (25097, 30, 5), (25160, 28, 5), (25211, 20, 5), (25239, 23, 7), (25293, 30, 5), (25355, 19, 7), (25426, 31, 5), (25482, 22, 5), (25516, 40, 5), (25569, 20, 11), (25624, 21, 13), (25664, 33, 7), (25693, 30, 5), (25728, 22, 5), (25774, 19, 13), (25801, 36, 5), (25869, 20, 7), (25930, 21, 5), (25993, 21, 7), (26030, 21, 5), (26082, 28, 17), (26131, 19, 5), (26196, 36, 5), (26224, 34, 11), (26267, 34, 5), (26317, 20, 7), (26372, 22, 5), (26423, 22, 5), (26463, 21, 7), (26531, 28, 5), (26560, 25, 5), (26637, 25, 5), (26686, 39, 5), (26721, 34, 23), (26772, 21, 5), (26816, 24, 5), (26868, 22, 5), (26906, 22, 7), (26957, 24, 11), (27014, 23, 11), (27059, 21, 19), (27115, 47, 7), (27171, 20, 5), (27204, 19, 13), (27251, 20, 5), (27287, 134, 5), (27327, 29, 5), (27360, 20, 5), (27404, 33, 13), (27470, 67, 11), (27496, 19, 5), (27548, 30, 5), (27598, 21, 13), (27636, 24, 5), (27666, 36, 5), (27696, 30, 11), (27726, 19, 5), (27775, 19, 7), (27812, 22, 5), (27846, 20, 5), (27890, 51, 7), (27913, 29, 7), (27955, 56, 5), (28001, 35, 5), (28047, 26, 5), (28101, 19, 5), (28167, 20, 7), (28200, 41, 5), (28240, 28, 5), (28291, 20, 5), (28337, 124, 7), (28407, 20, 11), (28448, 19, 5), (28499, 63, 7), (28513, 57, 7), (28569, 24, 7), (28613, 42, 5), (28653, 46, 5), (28711, 20, 5), (28795, 56, 5), (28841, 20, 5), (28868, 22, 5), (28933, 21, 7), (29012, 72, 11), (29064, 23, 19), (29093, 26, 5), (29132, 26, 5), (29195, 40, 5), (29255, 28, 5), (29292, 20, 7), (29344, 23, 11), (29383, 21, 17), (29432, 30, 5), (29467, 45, 5), (29521, 24, 5), (29565, 35, 7), (29617, 49, 5), (29654, 33, 7), (29695, 28, 5), (29754, 24, 11), (29836, 42, 7), (29860, 21, 5), (29899, 30, 7), (29945, 29, 5), (29975, 35, 11), (30037, 20, 13), (30081, 51, 5), (30118, 33, 17), (30139, 24, 11), (30190, 20, 5), (30242, 70, 5), (30278, 19, 5), (30319, 21, 7), (30363, 27, 5), (30405, 29, 5), (30456, 22, 7), (30487, 58, 5), (30548, 19, 5), (30592, 48, 7), (30627, 25, 5), (30699, 21, 11), (30734, 24, 11), (30812, 24, 7), (30855, 23, 7), (30880, 19, 13), (30904, 26, 7), (30960, 19, 7), (31013, 33, 7), (31093, 31, 5), (31161, 23, 5), (31213, 23, 5), (31257, 33, 5), (31317, 52, 7), (31371, 20, 5), (31391, 34, 13), (31447, 25, 5), (31509, 21, 7), (31553, 41, 7), (31602, 20, 7), (31645, 23, 11), (31677, 21, 5), (31746, 19, 5), (31819, 26, 7), (31875, 39, 11), (31923, 34, 5), (31978, 22, 5), (32015, 27, 11), (32050, 27, 11)]

def certs1 : List (ℕ × ℕ × ℕ) := [(16, 52, 5), (61, 20, 5), (96, 20, 5), (152, 25, 5), (230, 41, 5), (273, 22, 5), (360, 20, 5), (458, 30, 5), (506, 31, 5), (562, 22, 5), (651, 28, 5), (708, 37, 7), (754, 19, 7), (821, 31, 5), (877, 61, 5), (918, 43, 5), (973, 19, 5), (1011, 46, 17), (1080, 21, 5), (1122, 24, 7), (1201, 26, 7), (1236, 23, 5), (1311, 28, 5), (1356, 22, 7), (1411, 24, 5), (1444, 19, 13), (1488, 23, 5), (1532, 29, 5), (1581, 20, 5), (1632, 22, 5), (1663, 42, 5), (1716, 19, 5), (1751, 19, 5), (1804, 28, 7), (1845, 45, 5), (1882, 22, 5), (1948, 43, 5), (2003, 23, 5), (2052, 20, 13), (2100, 52, 5), (2142, 36, 11), (2212, 22, 5), (2275, 33, 5), (2321, 24, 5), (2375, 21, 5), (2412, 20, 7), (2481, 19, 5), (2528, 31, 5), (2586, 19, 5), (2627, 25, 5), (2678, 21, 13), (2806, 30, 11), (2851, 34, 23), (2942, 21, 5), (2986, 23, 5), (3046, 59, 5), (3074, 19, 7), (3136, 56, 5), (3195, 29, 5), (3262, 36, 11), (3333, 26, 5), (3371, 104, 5), (3427, 45, 5), (3461, 23, 5), (3502, 21, 5), (3581, 38, 7), (3628, 61, 11), (3683, 62, 5), (3735, 36, 5), (3795, 19, 7), (3820, 39, 7), (3913, 30, 5), (3952, 21, 5), (4062, 30, 5), (4096, 20, 5), (4132, 24, 7), (4194, 22, 7), (4250, 23, 17), (4288, 23, 5), (4334, 26, 17), (4446, 19, 5), (4492, 30, 5), (4531, 19, 5), (4575, 44, 5), (4631, 23, 5), (4681, 19, 5), (4709, 44, 17), (4778, 98, 5), (4832, 34, 5), (4883, 30, 5), (4929, 19, 7), (4960, 24, 5), (5027, 26, 5), (5070, 27, 7), (5168, 54, 5), (5209, 22, 7), (5257, 38, 5), (5294, 25, 11), (5363, 22, 5), (5436, 20, 5), (5482, 26, 5), (5539, 21, 7), (5591, 30, 7), (5628, 21, 11), (5664, 22, 7), (5720, 19, 7), (5796, 34, 11), (5847, 42, 5), (5887, 21, 5), (5940, 24, 5), (5993, 26, 5), (6038, 21, 23), (6071, 39, 5), (6123, 366, 5), (6214, 30, 7), (6253, 19, 5), (6309, 22, 17), (6359, 19, 23), (6416, 38, 7), (6465, 36, 5), (6511, 31, 5), (6551, 43, 5), (6612, 32, 7), (6673, 30, 5), (6732, 29, 5), (6777, 22, 5), (6828, 25, 13), (6897, 37, 5), (6955, 33, 5), (7012, 22, 5), (7094, 26, 7), (7148, 43, 5), (7186, 30, 11), (7245, 47, 11), (7313, 23, 5), (7351, 35, 5), (7396, 27, 5), (7456, 20, 5), (7502, 21, 5), (7548, 19, 5), (7641, 24, 5), (7681, 24, 5), (7718, 30, 5), (7792, 20, 11), (7857, 20, 7), (7898, 19, 5), (7947, 25, 5), (8005, 23, 7), (8030, 32, 5), (8097, 40, 7), (8151, 22, 11), (8211, 24, 5), (8260, 36, 5), (8299, 27, 11), (8363, 19, 5), (8411, 26, 7), (8475, 33, 5), (8497, 25, 5), (8564, 40, 13), (8615, 20, 5), (8652, 20, 13), (8714, 25, 7), (8750, 23, 11), (8815, 31, 13), (8876, 19, 5), (8912, 25, 5), (8971, 42, 13), (9010, 28, 5), (9061, 22, 11), (9098, 25, 7), (9153, 30, 5), (9228, 21, 7), (9292, 24, 7), (9352, 20, 29), (9412, 36, 11), (9493, 22, 5), (9547, 20, 7), (9600, 43, 17), (9648, 25, 11), (9685, 20, 5), (9732, 21, 5), (9778, 19, 5), (9820, 32, 5), (9872, 22, 5), (9920, 95, 13), (9973, 23, 5), (10032, 37, 5), (10072, 21, 5), (10110, 39, 7), (10156, 27, 5), (10203, 30, 5), (10288, 19, 5), (10333, 37, 7), (10410, 23, 13), (10475, 39, 7), (10530, 24, 5), (10603, 19, 5), (10653, 21, 17), (10735, 24, 5), (10781, 20, 5), (10815, 20, 5), (10885, 23, 11), (10919, 20, 7), (10956, 31, 5), (11013, 22, 5), (11062, 36, 7), (11120, 59, 7), (11177, 24, 7), (11237, 40, 13), (11267, 30, 5), (11309, 23, 7), (11351, 35, 5), (11422, 22, 5), (11502, 88, 7), (11531, 19, 5), (11587, 36, 7), (11682, 21, 5), (11741, 22, 13), (11782, 32, 11), (11818, 22, 5), (11883, 23, 5), (11902, 34, 5), (11941, 23, 5), (11985, 25, 5), (12066, 22, 7), (12112, 22, 5), (12197, 22, 5), (12231, 27, 5), (12285, 72, 5), (12338, 38, 5), (12386, 52, 5), (12440, 29, 5), (12496, 28, 5), (12583, 41, 7), (12637, 21, 5), (12670, 20, 5), (12710, 20, 5), (12751, 27, 5), (12790, 23, 19), (12847, 28, 11), (12898, 21, 13), (12950, 23, 13), (13017, 54, 5), (13064, 21, 7), (13127, 22, 5), (13153, 61, 11), (13208, 22, 5), (13274, 22, 11), (13320, 19, 7), (13413, 23, 5), (13447, 44, 17), (13489, 22, 13), (13521, 26, 7), (13578, 23, 5), (13638, 253, 11), (13701, 19, 5), (13756, 19, 5), (13793, 22, 5), (13832, 30, 5), (13885, 48, 5), (13913, 23, 5), (13963, 19, 5), (14032, 24, 11), (14107, 36, 7), (14142, 24, 7), (14196, 19, 5), (14226, 39, 5), (14282, 22, 5), (14318, 21, 7), (14367, 22, 5), (14419, 20, 7), (14500, 28, 5), (14537, 38, 5), (14603, 59, 5), (14636, 48, 5), (14690, 44, 5), (14747, 29, 5), (14800, 31, 23), (14844, 29, 7), (14907, 24, 13), (14949, 35, 7), (14995, 19, 7), (15056, 22, 7), (15080, 27, 7), (15121, 46, 7), (15200, 23, 7), (15303, 25, 7), (15354, 26, 7), (15415, 19, 7), (15450, 89, 5), (15482, 29, 5), (15530, 20, 5), (15577, 33, 5), (15612, 21, 5), (15669, 30, 7), (15723, 19, 5), (15782, 21, 5), (15850, 37, 5), (15908, 29, 7), (15943, 21, 13), (15997, 24, 7), (16041, 32, 5), (16081, 58, 11), (16160, 53, 5), (16221, 27, 5), (16271, 20, 5), (16317, 32, 29), (16357, 21, 5), (16402, 20, 11), (16459, 22, 19), (16510, 20, 5), (16541, 22, 11), (16594, 57, 23), (16662, 36, 7), (16769, 21, 13), (16797, 33, 5), (16893, 21, 7), (16931, 20, 5), (16970, 21, 5), (17002, 20, 7), (17076, 22, 17), (17126, 26, 7), (17201, 24, 5), (17230, 21, 5), (17270, 25, 5), (17317, 20, 7), (17373, 29, 7), (17437, 20, 17), (17511, 24, 5), (17560, 57, 5), (17667, 38, 5), (17702, 101, 5), (17733, 25, 11), (17758, 21, 13), (17819, 21, 13), (17857, 21, 5), (17895, 52, 5), (17932, 20, 19), (17966, 39, 5), (18036, 20, 5), (18081, 24, 5), (18120, 20, 5), (18155, 41, 5), (18216, 48, 5), (18267, 20, 7), (18311, 47, 5), (18365, 39, 11), (18407, 21, 5), (18451, 19, 5), (18530, 19, 7), (18571, 19, 5), (18626, 50, 7), (18677, 20, 13), (18715, 24, 5), (18755, 25, 5), (18806, 27, 5), (18855, 23, 7), (18906, 51, 5), (18965, 39, 7), (19007, 25, 5), (19051, 20, 5), (19082, 29, 5), (19132, 32, 13), (19193, 45, 13), (19236, 20, 5), (19265, 101, 5), (19308, 33, 7), (19331, 20, 5), (19376, 59, 5), (19428, 19, 5), (19454, 31, 7), (19490, 24, 5), (19539, 24, 7), (19583, 77, 7), (19641, 19, 5), (19668, 37, 7), (19737, 33, 5), (19772, 20, 7), (19821, 35, 5), (19865, 19, 7), (19917, 33, 5), (19971, 30, 13), (20022, 34, 5), (20072, 28, 11), (20126, 28, 5), (20175, 25, 5), (20215, 20, 5), (20246, 30, 7), (20302, 78, 5), (20358, 39, 5), (20409, 30, 11), (20442, 21, 5), (20497, 22, 5), (20531, 26, 19), (20568, 22, 5), (20635, 19, 7), (20717, 54, 5), (20764, 39, 7), (20809, 118, 7), (20860, 20, 5), (20918, 31, 5), (20955, 23, 7), (21016, 22, 13), (21057, 22, 5), (21123, 23, 5), (21170, 19, 11), (21240, 19, 13), (21283, 26, 5), (21357, 25, 5), (21414, 20, 37), (21472, 21, 5), (21511, 19, 5), (21562, 34, 5), (21641, 56, 5), (21673, 23, 5), (21706, 19, 5), (21766, 19, 5), (21807, 30, 5), (21856, 30, 7), (21898, 30, 5), (21953, 25, 7), (21998, 23, 5), (22038, 22, 5), (22094, 42, 7), (22128, 25, 7), (22168, 21, 11), (22248, 43, 5), (22299, 72, 19), (22338, 31, 5), (22375, 20, 5), (22406, 20, 5), (22450, 20, 5), (22498, 19, 5), (22572, 26, 5), (22627, 28, 17), (22665, 27, 11), (22730, 19, 7), (22759, 48, 7), (22843, 31, 5), (22871, 52, 5), (22900, 20, 5), (22954, 26, 11), (22985, 20, 5), (23059, 29, 17), (23114, 22, 13), (23146, 20, 5), (23179, 22, 13), (23237, 20, 7), (23293, 26, 5), (23337, 36, 11), (23375, 43, 13), (23408, 19, 5), (23452, 46, 5), (23479, 31, 7), (23546, 20, 5), (23582, 30, 5), (23643, 41, 7), (23674, 28, 17), (23734, 65, 7), (23775, 19, 11), (23832, 41, 5), (23895, 20, 5), (23937, 24, 17), (23977, 21, 5), (24030, 27, 13), (24082, 28, 11), (24126, 20, 5), (24159, 19, 13), (24224, 21, 13), (24350, 143, 7), (24390, 27, 7), (24436, 20, 5), (24502, 34, 5), (24570, 19, 19), (24636, 40, 5), (24700, 35, 7), (24763, 63, 5), (24835, 20, 5), (24890, 19, 7), (24952, 33, 5), (24982, 36, 11), (25033, 22, 5), (25067, 20, 11), (25102, 24, 11), (25165, 24, 5), (25213, 37, 7), (25260, 56, 5), (25295, 36, 5), (25372, 102, 5), (25431, 20, 5), (25486, 80, 5), (25525, 35, 7), (25580, 19, 11), (25628, 22, 5), (25667, 22, 5), (25698, 23, 5), (25732, 21, 5), (25777, 42, 5), (25804, 27, 7), (25875, 20, 5), (25949, 21, 11), (26000, 27, 7), (26045, 19, 7), (26086, 32, 5), (26137, 22, 5), (26199, 22, 7), (26240, 20, 5), (26281, 20, 5), (26323, 19, 5), (26390, 24, 5), (26427, 24, 7), (26465, 27, 7), (26532, 174, 5), (26561, 20, 5), (26638, 29, 7), (26690, 23, 7), (26723, 74, 5), (26777, 21, 5), (26819, 27, 7), (26880, 35, 17), (26911, 54, 7), (26958, 25, 7), (27019, 22, 7), (27075, 20, 5), (27129, 21, 11), (27176, 19, 5), (27211, 31, 5), (27262, 26, 5), (27290, 24, 5), (27335, 21, 5), (27365, 28, 5), (27405, 21, 5), (27475, 41, 5), (27497, 22, 5), (27553, 25, 7), (27603, 30, 5), (27640, 24, 5), (27669, 23, 23), (27708, 70, 5), (27736, 19, 5), (27782, 29, 5), (27820, 33, 5), (27853, 23, 5), (27893, 19, 5), (27918, 27, 5), (27964, 22, 7), (28004, 36, 13), (28053, 35, 5), (28113, 98, 5), (28170, 19, 23), (28206, 30, 7), (28246, 23, 5), (28308, 19, 5), (28352, 40, 11), (28409, 26, 7), (28452, 36, 11), (28500, 21, 5), (28515, 23, 7), (28572, 21, 5), (28616, 23, 5), (28667, 49, 5), (28716, 60, 5), (28806, 79, 5), (28848, 37, 7), (28876, 26, 11), (28953, 38, 5), (29016, 22, 7), (29065, 23, 13), (29100, 35, 13), (29133, 27, 5), (29205, 28, 5), (29263, 22, 5), (29295, 31, 31), (29348, 42, 5), (29390, 21, 5), (29437, 28, 13), (29468, 35, 5), (29534, 20, 13), (29569, 32, 11), (29618, 31, 5), (29660, 31, 7), (29708, 21, 11), (29757, 21, 5), (29837, 25, 5), (29864, 21, 7), (29906, 42, 7), (29949, 24, 7), (29978, 62, 5), (30041, 27, 5), (30083, 90, 5), (30121, 34, 13), (30147, 20, 13), (30203, 21, 7), (30247, 45, 5), (30283, 19, 5), (30330, 29, 5), (30371, 34, 7), (30406, 35, 5), (30462, 24, 7), (30494, 27, 7), (30549, 32, 17), (30594, 32, 7), (30628, 38, 5), (30702, 25, 5), (30761, 23, 5), (30817, 36, 7), (30862, 20, 7), (30881, 38, 7), (30916, 32, 5), (30972, 65, 5), (31042, 33, 5), (31102, 22, 5), (31175, 24, 5), (31214, 25, 7), (31263, 22, 5), (31326, 20, 5), (31373, 19, 5), (31395, 19, 17), (31448, 41, 7), (31511, 56, 5), (31557, 20, 11), (31606, 28, 5), (31648, 25, 7), (31683, 23, 5), (31747, 40, 11), (31826, 20, 5), (31877, 28, 7), (31925, 28, 5), (31980, 24, 5), (32021, 24, 5), (32062, 21, 5)]

def certs2 : List (ℕ × ℕ × ℕ) := [(29, 35, 13), (65, 21, 5), (102, 48, 11), (170, 43, 11), (235, 29, 5), (303, 27, 5), (361, 30, 11), (470, 23, 13), (525, 28, 5), (569, 21, 7), (667, 25, 5), (722, 37, 5), (760, 23, 7), (830, 24, 5), (878, 23, 5), (921, 20, 5), (974, 19, 7), (1025, 27, 7), (1096, 23, 5), (1133, 22, 5), (1206, 24, 5), (1257, 29, 5), (1315, 20, 5), (1360, 31, 11), (1419, 22, 7), (1450, 47, 43), (1492, 26, 5), (1540, 19, 11), (1590, 29, 5), (1635, 24, 5), (1665, 48, 5), (1717, 172, 11), (1756, 20, 5), (1810, 35, 7), (1856, 23, 5), (1887, 29, 5), (1950, 20, 5), (2011, 43, 5), (2057, 22, 5), (2102, 45, 5), (2153, 45, 17), (2215, 20, 5), (2278, 39, 5), (2322, 25, 5), (2377, 32, 7), (2416, 28, 5), (2487, 24, 7), (2545, 59, 7), (2587, 21, 5), (2636, 38, 7), (2683, 21, 7), (2815, 25, 5), (2853, 29, 7), (2944, 23, 7), (2995, 28, 5), (3049, 27, 13), (3075, 19, 11), (3138, 87, 5), (3206, 19, 5), (3305, 52, 5), (3336, 20, 5), (3374, 23, 17), (3432, 34, 5), (3465, 31, 11), (3516, 19, 5), (3587, 25, 5), (3640, 20, 5), (3687, 22, 5), (3742, 29, 5), (3799, 21, 7), (3831, 22, 13), (3922, 21, 5), (3967, 40, 7), (4064, 29, 7), (4097, 24, 7), (4143, 30, 5), (4209, 27, 7), (4258, 19, 5), (4293, 81, 7), (4337, 41, 5), (4453, 34, 5), (4498, 26, 5), (4533, 33, 11), (4576, 24, 5), (4641, 20, 5), (4690, 28, 5), (4730, 41, 5), (4785, 32, 5), (4834, 20, 7), (4888, 19, 5), (4930, 21, 5), (4964, 20, 11), (5042, 57, 5), (5107, 20, 7), (5170, 41, 5), (5210, 37, 5), (5258, 22, 5), (5300, 25, 5), (5366, 24, 5), (5450, 24, 5), (5490, 24, 5), (5545, 19, 7), (5592, 20, 7), (5629, 23, 13), (5679, 21, 7), (5723, 119, 5), (5797, 29, 5), (5853, 23, 5), (5891, 27, 5), (5947, 21, 5), (5994, 37, 11), (6040, 39, 13), (6074, 32, 19), (6147, 41, 5), (6232, 28, 11), (6266, 20, 5), (6318, 21, 13), (6367, 21, 5), (6430, 51, 13), (6470, 25, 5), (6512, 21, 5), (6553, 43, 5), (6631, 54, 7), (6676, 19, 5), (6735, 20, 5), (6785, 21, 5), (6840, 23, 11), (6906, 20, 5), (6963, 19, 5), (7018, 39, 5), (7106, 22, 7), (7160, 64, 5), (7192, 22, 5), (7255, 32, 5), (7317, 46, 5), (7352, 49, 5), (7402, 26, 5), (7459, 24, 13), (7511, 26, 13), (7560, 23, 17), (7646, 19, 5), (7688, 19, 5), (7719, 19, 7), (7796, 32, 5), (7858, 33, 17), (7903, 50, 5), (7956, 48, 5), (8008, 23, 5), (8033, 21, 11), (8110, 21, 5), (8152, 30, 5), (8219, 22, 7), (8262, 25, 5), (8302, 25, 5), (8366, 28, 5), (8414, 21, 17), (8480, 24, 5), (8499, 25, 7), (8565, 24, 5), (8621, 39, 5), (8654, 82, 11), (8716, 100, 5), (8755, 21, 5), (8816, 36, 5), (8878, 33, 7), (8925, 19, 11), (8973, 26, 5), (9011, 24, 5), (9062, 45, 5), (9108, 49, 7), (9158, 19, 5), (9231, 19, 5), (9293, 21, 11), (9354, 28, 17), (9417, 42, 5), (9510, 29, 5), (9549, 23, 11), (9613, 22, 5), (9650, 41, 5), (9692, 26, 5), (9742, 20, 29), (9781, 19, 5), (9823, 31, 5), (9877, 24, 11), (9932, 21, 5), (9996, 20, 5), (10048, 30, 5), (10082, 25, 5), (10119, 30, 13), (10162, 26, 5), (10211, 20, 5), (10296, 31, 5), (10335, 48, 5), (10441, 24, 5), (10487, 22, 5), (10537, 24, 7), (10609, 23, 7), (10658, 27, 5), (10740, 27, 7), (10782, 21, 5), (10826, 51, 5), (10886, 20, 5), (10922, 40, 19), (10957, 22, 5), (11018, 25, 13), (11076, 22, 11), (11131, 44, 5), (11180, 23, 13), (11243, 22, 5), (11271, 19, 5), (11311, 20, 5), (11355, 52, 5), (11432, 29, 5), (11503, 109, 11), (11535, 23, 7), (11593, 19, 5), (11687, 26, 5), (11746, 20, 5), (11786, 26, 13), (11842, 56, 11), (11888, 34, 5), (11908, 37, 7), (11950, 53, 5), (11995, 32, 5), (12068, 22, 5), (12114, 21, 11), (12200, 32, 5), (12238, 30, 5), (12296, 60, 5), (12353, 25, 7), (12392, 22, 5), (12448, 75, 5), (12532, 22, 5), (12587, 32, 29), (12641, 24, 5), (12672, 21, 5), (12713, 19, 5), (12762, 38, 5), (12798, 19, 5), (12856, 23, 5), (12905, 51, 13), (12961, 30, 11), (13018, 23, 5), (13068, 23, 5), (13128, 21, 7), (13163, 19, 5), (13220, 23, 7), (13278, 19, 5), (13332, 24, 11), (13416, 26, 7), (13458, 29, 7), (13490, 44, 5), (13526, 28, 5), (13581, 31, 5), (13642, 24, 13), (13706, 22, 11), (13757, 21, 5), (13794, 23, 7), (13845, 33, 5), (13889, 20, 17), (13918, 31, 5), (13976, 23, 5), (14040, 20, 5), (14110, 28, 5), (14158, 23, 5), (14200, 24, 5), (14233, 27, 5), (14296, 30, 7), (14329, 26, 11), (14371, 31, 5), (14420, 20, 5), (14501, 20, 5), (14557, 48, 13), (14604, 28, 13), (14648, 63, 5), (14695, 24, 5), (14752, 29, 5), (14807, 24, 7), (14858, 71, 5), (14911, 20, 5), (14950, 27, 7), (15002, 46, 5), (15058, 79, 5), (15086, 20, 5), (15133, 35, 5), (15201, 20, 5), (15305, 24, 5), (15368, 27, 5), (15418, 74, 5), (15451, 40, 5), (15492, 20, 11), (15537, 32, 7), (15584, 24, 7), (15614, 24, 19), (15670, 20, 5), (15726, 23, 5), (15790, 21, 5), (15855, 20, 5), (15912, 22, 5), (15957, 21, 5), (16003, 34, 5), (16043, 34, 5), (16093, 29, 11), (16162, 20, 7), (16230, 59, 7), (16283, 25, 7), (16326, 31, 5), (16362, 29, 5), (16412, 29, 5), (16461, 26, 7), (16515, 24, 5), (16542, 52, 7), (16605, 29, 5), (16675, 19, 7), (16772, 20, 17), (16821, 19, 5), (16901, 23, 5), (16935, 31, 13), (16971, 22, 23), (17012, 37, 5), (17083, 23, 5), (17136, 24, 5), (17203, 27, 5), (17231, 23, 5), (17280, 21, 5), (17319, 37, 7), (17387, 21, 5), (17438, 19, 5), (17515, 35, 11), (17572, 34, 5), (17668, 26, 5), (17705, 33, 5), (17735, 33, 5), (17770, 20, 5), (17824, 49, 11), (17865, 32, 5), (17901, 30, 7), (17940, 44, 5), (17973, 59, 5), (18040, 53, 5), (18086, 40, 5), (18126, 20, 5), (18157, 20, 7), (18218, 26, 5), (18277, 26, 5), (18313, 55, 5), (18371, 20, 5), (18416, 20, 5), (18456, 42, 23), (18540, 24, 5), (18576, 19, 5), (18645, 23, 7), (18680, 23, 7), (18729, 27, 11), (18764, 23, 7), (18813, 45, 11), (18860, 19, 11), (18910, 19, 13), (18972, 24, 7), (19016, 26, 7), (19065, 39, 13), (19086, 38, 7), (19138, 34, 5), (19199, 19, 7), (19238, 22, 5), (19266, 19, 5), (19310, 95, 7), (19334, 34, 11), (19377, 22, 5), (19429, 20, 7), (19462, 28, 11), (19491, 26, 7), (19541, 24, 5), (19587, 20, 13), (19643, 38, 5), (19692, 22, 5), (19740, 27, 13), (19773, 26, 5), (19826, 31, 5), (19870, 20, 5), (19926, 50, 7), (19972, 25, 5), (20023, 21, 7), (20077, 20, 17), (20133, 58, 5), (20177, 24, 7), (20216, 38, 11), (20252, 113, 5), (20306, 23, 5), (20360, 21, 5), (20411, 23, 5), (20451, 32, 5), (20504, 25, 7), (20532, 26, 5), (20576, 30, 7), (20652, 22, 5), (20730, 19, 11), (20772, 20, 7), (20811, 24, 5), (20861, 35, 5), (20923, 19, 5), (20978, 22, 5), (21018, 29, 7), (21058, 39, 5), (21130, 27, 11), (21173, 21, 7), (21263, 21, 11), (21288, 43, 5), (21361, 24, 5), (21417, 26, 5), (21478, 33, 7), (21513, 22, 5), (21572, 26, 5), (21642, 29, 5), (21682, 40, 11), (21711, 20, 5), (21770, 32, 5), (21816, 35, 5), (21869, 50, 11), (21900, 36, 5), (21960, 49, 5), (22010, 24, 5), (22047, 33, 5), (22098, 19, 5), (22131, 24, 5), (22176, 55, 5), (22261, 22, 7), (22302, 34, 5), (22341, 24, 5), (22378, 34, 5), (22412, 20, 11), (22452, 20, 7), (22502, 24, 11), (22579, 21, 11), (22632, 40, 7), (22671, 19, 5), (22733, 21, 11), (22776, 22, 7), (22845, 24, 5), (22877, 86, 5), (22906, 27, 5), (22955, 25, 5), (22996, 55, 5), (23061, 36, 5), (23121, 20, 5), (23148, 50, 5), (23195, 21, 5), (23241, 38, 11), (23298, 31, 5), (23338, 26, 5), (23380, 21, 5), (23409, 23, 11), (23455, 20, 5), (23480, 48, 5), (23566, 39, 5), (23587, 65, 5), (23650, 23, 7), (23675, 25, 5), (23747, 38, 5), (23781, 19, 5), (23853, 75, 5), (23899, 20, 19), (23942, 22, 5), (23981, 30, 11), (24039, 23, 13), (24091, 20, 5), (24130, 61, 5), (24172, 44, 19), (24229, 19, 13), (24362, 24, 7), (24393, 19, 5), (24438, 25, 7), (24511, 75, 5), (24583, 26, 5), (24648, 22, 5), (24701, 28, 5), (24768, 178, 5), (24843, 19, 5), (24904, 22, 7), (24956, 38, 11), (24994, 24, 17), (25034, 33, 7), (25078, 21, 11), (25103, 34, 5), (25174, 28, 11), (25217, 21, 5), (25265, 33, 5), (25301, 23, 5), (25376, 19, 5), (25451, 19, 5), (25495, 19, 7), (25533, 65, 7), (25582, 20, 7), (25629, 57, 7), (25671, 22, 11), (25701, 20, 5), (25736, 23, 5), (25782, 76, 7), (25805, 19, 19), (25876, 38, 7), (25950, 23, 11), (26003, 25, 7), (26053, 25, 7), (26104, 20, 11), (26149, 45, 19), (26202, 25, 5), (26248, 19, 5), (26287, 28, 11), (26328, 203, 5), (26392, 22, 5), (26434, 28, 13), (26466, 28, 5), (26538, 22, 5), (26570, 21, 5), (26639, 33, 13), (26696, 20, 5), (26735, 40, 5), (26793, 59, 5), (26833, 19, 5), (26882, 34, 5), (26913, 35, 5), (26960, 28, 5), (27023, 25, 17), (27089, 23, 7), (27136, 36, 5), (27180, 39, 17), (27215, 23, 7), (27264, 27, 13), (27295, 24, 5), (27336, 22, 7), (27378, 22, 5), (27407, 21, 5), (27477, 21, 5), (27504, 34, 7), (27568, 87, 5), (27614, 26, 7), (27645, 24, 5), (27670, 39, 11), (27716, 30, 7), (27737, 21, 5), (27786, 22, 11), (27823, 23, 5), (27857, 29, 5), (27895, 24, 5), (27920, 33, 5), (27966, 28, 5), (28015, 25, 5), (28056, 20, 5), (28128, 42, 5), (28172, 44, 7), (28207, 45, 5), (28247, 28, 11), (28309, 20, 17), (28355, 25, 5), (28418, 22, 5), (28457, 54, 5), (28501, 32, 5), (28523, 19, 5), (28575, 20, 5), (28621, 26, 13), (28670, 48, 5), (28740, 29, 5), (28810, 23, 11), (28856, 22, 13), (28898, 27, 5), (28960, 19, 7), (29019, 24, 13), (29066, 22, 13), (29101, 19, 5), (29138, 27, 5), (29213, 21, 7), (29268, 74, 5), (29296, 20, 5), (29350, 21, 5), (29398, 23, 5), (29441, 35, 5), (29479, 19, 13), (29545, 21, 5), (29579, 29, 7), (29619, 87, 7), (29663, 30, 5), (29712, 56, 7), (29759, 31, 19), (29843, 19, 5), (29873, 35, 5), (29908, 27, 5), (29957, 24, 11), (29983, 31, 5), (30047, 21, 5), (30095, 40, 5), (30123, 37, 11), (30156, 55, 5), (30207, 24, 7), (30248, 25, 7), (30288, 22, 5), (30340, 19, 13), (30383, 27, 5), (30408, 22, 5), (30466, 31, 5), (30497, 40, 7), (30557, 37, 5), (30595, 20, 5), (30638, 19, 5), (30706, 27, 5), (30768, 23, 5), (30818, 21, 11), (30865, 27, 7), (30885, 28, 5), (30937, 26, 5), (30976, 19, 5), (31066, 20, 5), (31116, 59, 5), (31178, 23, 5), (31222, 141, 5), (31272, 24, 7), (31327, 30, 5), (31375, 28, 5), (31406, 47, 5), (31453, 21, 7), (31518, 38, 5), (31558, 70, 5), (31611, 19, 5), (31653, 21, 17), (31700, 71, 7), (31749, 21, 11), (31844, 25, 7), (31883, 23, 5), (31927, 24, 17), (31985, 81, 5), (32024, 21, 11), (32064, 21, 17)]

def certs3 : List (ℕ × ℕ × ℕ) := [(37, 21, 5), (72, 58, 5), (106, 28, 5), (172, 30, 5), (236, 19, 5), (317, 34, 5), (363, 19, 5), (474, 57, 7), (527, 52, 11), (571, 20, 5), (673, 23, 5), (725, 29, 5), (767, 38, 5), (835, 21, 5), (890, 19, 7), (928, 21, 13), (975, 31, 11), (1031, 31, 5), (1099, 20, 13), (1136, 39, 5), (1215, 23, 7), (1259, 19, 7), (1316, 27, 5), (1365, 24, 5), (1421, 39, 5), (1453, 26, 5), (1500, 24, 5), (1543, 19, 5), (1599, 26, 7), (1636, 30, 7), (1670, 20, 5), (1723, 38, 5), (1758, 82, 5), (1817, 26, 5), (1865, 39, 7), (1895, 24, 5), (1954, 25, 7), (2012, 25, 5), (2062, 20, 7), (2104, 24, 19), (2166, 20, 5), (2227, 22, 5), (2283, 26, 5), (2328, 21, 11), (2384, 23, 7), (2425, 23, 7), (2494, 30, 7), (2555, 25, 5), (2592, 21, 5), (2643, 27, 5), (2685, 20, 5), (2823, 33, 7), (2875, 19, 7), (2958, 59, 5), (3000, 21, 5), (3051, 23, 5), (3081, 19, 5), (3140, 24, 5), (3207, 25, 5), (3312, 29, 5), (3343, 26, 5), (3376, 34, 11), (3434, 21, 13), (3480, 44, 5), (3526, 30, 7), (3588, 35, 5), (3642, 22, 5), (3691, 27, 5), (3746, 19, 5), (3800, 19, 7), (3840, 65, 5), (3928, 53, 11), (3992, 46, 5), (4066, 23, 5), (4104, 30, 7), (4144, 31, 11), (4215, 28, 5), (4261, 26, 11), (4300, 19, 13), (4372, 21, 5), (4470, 20, 5), (4499, 33, 7), (4538, 25, 11), (4581, 32, 5), (4643, 27, 5), (4691, 19, 5), (4736, 36, 5), (4788, 22, 5), (4845, 19, 7), (4890, 20, 5), (4935, 21, 5), (4973, 30, 5), (5045, 20, 5), (5122, 24, 7), (5171, 28, 5), (5224, 21, 7), (5259, 30, 7), (5321, 40, 5), (5398, 26, 5), (5453, 22, 5), (5496, 34, 7), (5547, 21, 5), (5608, 26, 5), (5631, 22, 11), (5680, 23, 7), (5725, 32, 5), (5830, 25, 5), (5860, 53, 5), (5895, 56, 5), (5952, 28, 29), (6006, 22, 11), (6045, 35, 7), (6075, 27, 11), (6152, 25, 5), (6238, 37, 7), (6273, 31, 5), (6321, 20, 5), (6372, 21, 5), (6437, 24, 13), (6479, 26, 7), (6514, 62, 7), (6562, 29, 5), (6634, 23, 11), (6687, 34, 5), (6736, 27, 5), (6798, 23, 5), (6841, 36, 5), (6917, 22, 5), (6965, 21, 5), (7021, 28, 5), (7107, 22, 5), (7161, 42, 11), (7193, 27, 5), (7259, 22, 11), (7321, 28, 5), (7359, 19, 11), (7411, 28, 5), (7475, 23, 7), (7512, 22, 5), (7564, 33, 11), (7650, 20, 5), (7691, 22, 7), (7746, 48, 5), (7798, 21, 29), (7861, 26, 11), (7908, 47, 5), (7978, 19, 5), (8013, 34, 5), (8038, 22, 5), (8120, 28, 5), (8162, 41, 5), (8229, 26, 7), (8269, 24, 7), (8303, 23, 5), (8367, 34, 5), (8425, 20, 5), (8481, 24, 5), (8502, 20, 7), (8567, 21, 5), (8623, 26, 5), (8656, 42, 11), (8717, 30, 5), (8760, 19, 11), (8818, 46, 5), (8880, 41, 5), (8927, 46, 5), (8981, 54, 13), (9013, 30, 5), (9085, 32, 5), (9120, 19, 7), (9160, 21, 5), (9248, 89, 11), (9296, 19, 5), (9370, 27, 17), (9423, 34, 5), (9515, 96, 5), (9552, 81, 5), (9619, 31, 7), (9657, 20, 7), (9694, 19, 7), (9746, 43, 5), (9785, 21, 5), (9833, 94, 5), (9878, 37, 7), (9934, 20, 11), (9999, 24, 7), (10051, 22, 7), (10088, 25, 7), (10122, 22, 5), (10168, 57, 11), (10234, 21, 17), (10300, 28, 5), (10341, 27, 5), (10457, 20, 7), (10500, 29, 5), (10558, 25, 29), (10614, 27, 7), (10666, 40, 5), (10741, 32, 5), (10790, 20, 5), (10829, 45, 13), (10887, 22, 5), (10929, 22, 13), (10959, 20, 7), (11023, 39, 5), (11079, 21, 7), (11152, 25, 5), (11181, 40, 5), (11246, 60, 5), (11281, 48, 5), (11316, 20, 5), (11368, 30, 5), (11441, 59, 5), (11509, 19, 7), (11538, 42, 5), (11596, 23, 5), (11698, 23, 5), (11750, 33, 5), (11789, 58, 7), (11852, 49, 5), (11892, 28, 7), (11916, 22, 13), (11957, 28, 7), (12007, 21, 5), (12070, 19, 19), (12118, 19, 5), (12203, 34, 5), (12246, 22, 13), (12308, 49, 13), (12355, 20, 5), (12394, 20, 7), (12452, 21, 5), (12534, 20, 7), (12589, 19, 11), (12649, 19, 29), (12676, 26, 7), (12715, 49, 5), (12763, 37, 11), (12803, 19, 5), (12860, 53, 5), (12913, 21, 7), (12975, 20, 5), (13020, 20, 5), (13076, 30, 13), (13131, 20, 5), (13168, 29, 19), (13233, 19, 5), (13285, 21, 5), (13335, 31, 11), (13421, 19, 5), (13460, 27, 11), (13493, 21, 11), (13531, 24, 5), (13592, 28, 7), (13647, 33, 5), (13712, 37, 5), (13764, 21, 7), (13797, 28, 11), (13848, 25, 11), (13893, 41, 11), (13921, 22, 7), (13980, 92, 5), (14047, 29, 5), (14121, 64, 5), (14160, 41, 5), (14207, 68, 7), (14242, 20, 7), (14303, 57, 7), (14338, 27, 5), (14382, 33, 5), (14422, 28, 13), (14508, 30, 5), (14562, 25, 5), (14607, 25, 5), (14651, 19, 5), (14701, 20, 5), (14753, 21, 17), (14813, 23, 5), (14862, 25, 5), (14917, 46, 5), (14955, 29, 5), (15003, 19, 5), (15063, 26, 5), (15088, 19, 5), (15142, 22, 5), (15227, 28, 11), (15310, 43, 7), (15373, 50, 5), (15425, 35, 7), (15458, 30, 5), (15493, 22, 5), (15541, 20, 5), (15591, 42, 7), (15638, 25, 13), (15689, 30, 7), (15729, 24, 11), (15795, 19, 17), (15857, 25, 5), (15915, 20, 5), (15961, 22, 7), (16009, 23, 13), (16046, 24, 5), (16125, 32, 5), (16166, 20, 5), (16237, 36, 11), (16284, 19, 11), (16335, 27, 13), (16365, 21, 5), (16417, 46, 5), (16475, 20, 5), (16516, 22, 11), (16543, 22, 5), (16624, 31, 7), (16702, 86, 5), (16773, 58, 5), (16836, 19, 5), (16909, 21, 13), (16936, 26, 7), (16978, 27, 5), (17015, 31, 7), (17087, 26, 5), (17143, 19, 5), (17204, 19, 7), (17236, 22, 11), (17281, 27, 5), (17327, 33, 5), (17390, 25, 5), (17442, 41, 5), (17518, 23, 5), (17586, 31, 5), (17678, 19, 5), (17706, 20, 5), (17737, 26, 5), (17778, 19, 5), (17827, 25, 5), (17867, 22, 5), (17907, 20, 13), (17942, 26, 5), (17996, 31, 5), (18045, 23, 7), (18087, 22, 5), (18132, 33, 5), (18171, 26, 7), (18229, 20, 29), (18278, 23, 5), (18318, 19, 5), (18374, 22, 7), (18418, 26, 5), (18461, 19, 5), (18552, 30, 5), (18582, 20, 7), (18648, 19, 5), (18684, 28, 7), (18733, 43, 5), (18767, 24, 19), (18820, 21, 5), (18888, 66, 5), (18911, 20, 5), (18974, 30, 17), (19020, 49, 5), (19066, 58, 7), (19090, 59, 11), (19146, 31, 5), (19202, 38, 5), (19242, 24, 13), (19267, 22, 5), (19311, 32, 5), (19341, 24, 5), (19392, 24, 7), (19430, 19, 7), (19464, 29, 7), (19500, 23, 13), (19552, 25, 5), (19588, 25, 13), (19645, 20, 5), (19695, 24, 5), (19741, 23, 5), (19777, 57, 5), (19828, 23, 5), (19877, 33, 5), (19931, 19, 5), (19973, 33, 7), (20030, 19, 13), (20086, 22, 11), (20135, 21, 5), (20192, 20, 7), (20219, 35, 7), (20255, 33, 5), (20309, 21, 7), (20373, 23, 5), (20416, 35, 5), (20463, 19, 5), (20505, 33, 5), (20535, 53, 5), (20577, 21, 5), (20660, 20, 5), (20735, 19, 7), (20773, 41, 7), (20831, 23, 5), (20862, 21, 5), (20927, 30, 5), (20981, 30, 7), (21027, 136, 7), (21060, 20, 5), (21135, 24, 5), (21183, 58, 5), (21266, 34, 13), (21321, 24, 5), (21362, 32, 11), (21429, 45, 7), (21480, 24, 5), (21521, 19, 5), (21583, 25, 11), (21645, 20, 5), (21683, 35, 5), (21712, 20, 11), (21772, 24, 7), (21821, 31, 5), (21877, 28, 11), (21907, 41, 5), (21966, 19, 5), (22012, 32, 7), (22051, 26, 11), (22102, 29, 5), (22133, 25, 7), (22189, 24, 17), (22267, 22, 5), (22303, 22, 5), (22348, 29, 7), (22379, 19, 11), (22418, 27, 5), (22465, 21, 5), (22503, 19, 5), (22588, 29, 7), (22633, 42, 5), (22682, 37, 5), (22738, 67, 5), (22780, 21, 5), (22846, 22, 7), (22881, 20, 5), (22924, 19, 7), (22956, 19, 5), (23015, 19, 7), (23067, 22, 5), (23125, 27, 11), (23158, 67, 5), (23201, 34, 13), (23250, 20, 5), (23300, 21, 5), (23354, 22, 11), (23382, 24, 7), (23415, 21, 5), (23460, 19, 11), (23482, 29, 5), (23567, 20, 11), (23608, 21, 13), (23652, 30, 5), (23689, 22, 7), (23753, 19, 5), (23791, 50, 11), (23860, 53, 5), (23908, 21, 7), (23944, 32, 7), (23983, 19, 5), (24042, 20, 7), (24097, 26, 5), (24133, 57, 11), (24188, 19, 5), (24248, 38, 5), (24373, 19, 5), (24400, 20, 5), (24441, 24, 5), (24514, 31, 13), (24590, 32, 5), (24649, 24, 7), (24711, 19, 5), (24781, 22, 7), (24844, 23, 11), (24912, 21, 5), (24958, 35, 5), (25006, 30, 7), (25040, 29, 5), (25085, 36, 5), (25116, 48, 5), (25181, 27, 5), (25218, 27, 5), (25271, 68, 5), (25302, 26, 5), (25385, 39, 7), (25455, 23, 7), (25496, 27, 5), (25535, 27, 11), (25586, 19, 5), (25644, 25, 11), (25677, 22, 5), (25702, 58, 5), (25745, 19, 7), (25783, 54, 5), (25816, 19, 5), (25891, 19, 5), (25953, 29, 7), (26016, 32, 5), (26055, 25, 5), (26108, 26, 5), (26160, 44, 5), (26212, 24, 11), (26252, 22, 5), (26291, 23, 5), (26334, 21, 11), (26407, 21, 5), (26436, 20, 5), (26475, 20, 5), (26544, 24, 19), (26580, 40, 5), (26641, 22, 7), (26698, 23, 5), (26742, 22, 5), (26798, 46, 5), (26842, 24, 13), (26886, 19, 5), (26920, 21, 5), (26966, 24, 5), (27028, 35, 5), (27091, 26, 13), (27141, 51, 5), (27185, 20, 5), (27225, 21, 5), (27276, 26, 7), (27297, 38, 5), (27339, 20, 7), (27382, 34, 5), (27409, 33, 13), (27479, 36, 11), (27511, 26, 29), (27570, 21, 5), (27617, 21, 5), (27647, 20, 7), (27675, 20, 5), (27717, 24, 19), (27745, 23, 7), (27791, 19, 5), (27825, 27, 17), (27860, 23, 13), (27901, 74, 7), (27922, 37, 5), (27969, 20, 7), (28016, 19, 5), (28067, 32, 7), (28131, 31, 5), (28177, 22, 5), (28210, 21, 5), (28262, 22, 5), (28312, 57, 5), (28356, 30, 11), (28422, 73, 5), (28458, 25, 11), (28502, 26, 5), (28534, 25, 11), (28577, 22, 5), (28625, 87, 7), (28688, 25, 11), (28750, 23, 11), (28820, 32, 5), (28858, 39, 5), (28912, 37, 5), (28966, 19, 5), (29030, 20, 5), (29071, 20, 5), (29104, 27, 7), (29153, 19, 5), (29216, 23, 5), (29274, 28, 11), (29302, 54, 5), (29359, 19, 7), (29400, 23, 17), (29443, 19, 5), (29488, 41, 7), (29548, 53, 17), (29583, 29, 11), (29620, 23, 7), (29672, 22, 5), (29715, 24, 5), (29766, 48, 5), (29848, 21, 13), (29877, 25, 5), (29928, 21, 7), (29962, 22, 5), (29996, 47, 5), (30050, 23, 7), (30102, 30, 5), (30125, 27, 11), (30157, 25, 5), (30209, 21, 11), (30251, 75, 5), (30301, 36, 5), (30342, 21, 5), (30384, 21, 19), (30410, 21, 5), (30473, 19, 5), (30509, 37, 13), (30559, 47, 7), (30599, 19, 11), (30650, 27, 11), (30714, 21, 7), (30776, 30, 11), (30821, 68, 5), (30866, 76, 5), (30888, 33, 13), (30942, 45, 5), (30977, 36, 7), (31075, 19, 11), (31126, 24, 5), (31190, 24, 5), (31226, 34, 7), (31276, 20, 5), (31330, 61, 5), (31380, 23, 7), (31411, 42, 7), (31462, 21, 5), (31527, 24, 13), (31565, 21, 5), (31616, 27, 5), (31655, 20, 5), (31703, 35, 5), (31756, 30, 23), (31845, 21, 5), (31889, 21, 11), (31928, 86, 5), (31991, 20, 5), (32026, 19, 5), (32076, 43, 5)]

def certs4 : List (ℕ × ℕ × ℕ) := [(40, 28, 5), (76, 30, 13), (125, 19, 7), (176, 26, 13), (248, 69, 7), (318, 21, 7), (403, 26, 5), (481, 32, 5), (534, 19, 11), (597, 57, 5), (681, 22, 11), (728, 33, 13), (776, 46, 7), (842, 25, 5), (896, 23, 5), (952, 29, 5), (977, 50, 5), (1032, 26, 5), (1103, 30, 5), (1168, 23, 5), (1216, 19, 5), (1264, 27, 11), (1326, 20, 5), (1367, 22, 5), (1430, 19, 11), (1458, 19, 5), (1505, 21, 5), (1546, 19, 5), (1601, 38, 11), (1640, 25, 5), (1677, 20, 7), (1727, 44, 11), (1770, 21, 5), (1824, 24, 11), (1866, 26, 7), (1906, 42, 7), (1961, 43, 5), (2018, 21, 7), (2075, 21, 5), (2107, 20, 13), (2172, 30, 5), (2237, 33, 5), (2285, 23, 7), (2340, 25, 5), (2391, 20, 5), (2461, 23, 5), (2498, 22, 5), (2557, 54, 5), (2595, 44, 5), (2650, 24, 5), (2715, 40, 5), (2830, 39, 7), (2876, 26, 7), (2960, 37, 5), (3012, 34, 5), (3053, 19, 5), (3082, 36, 7), (3152, 30, 5), (3210, 20, 5), (3314, 20, 7), (3350, 20, 5), (3383, 21, 7), (3440, 60, 5), (3482, 20, 7), (3535, 20, 5), (3595, 53, 5), (3643, 21, 7), (3697, 50, 5), (3753, 25, 7), (3801, 27, 5), (3854, 20, 7), (3931, 23, 5), (3993, 19, 5), (4071, 83, 5), (4109, 20, 13), (4146, 19, 5), (4221, 22, 11), (4271, 20, 5), (4308, 29, 7), (4384, 30, 7), (4472, 22, 5), (4512, 20, 7), (4546, 22, 13), (4585, 32, 5), (4657, 28, 17), (4692, 88, 11), (4750, 27, 17), (4792, 56, 7), (4852, 20, 11), (4911, 26, 7), (4936, 166, 7), (4975, 20, 5), (5049, 21, 7), (5135, 32, 5), (5174, 19, 7), (5226, 27, 5), (5275, 23, 7), (5325, 45, 5), (5405, 29, 5), (5457, 33, 5), (5503, 19, 5), (5550, 25, 5), (5615, 19, 7), (5646, 50, 7), (5694, 19, 23), (5730, 27, 11), (5833, 19, 5), (5863, 95, 5), (5903, 25, 17), (5968, 23, 5), (6007, 26, 5), (6052, 20, 7), (6080, 20, 5), (6176, 30, 7), (6241, 23, 5), (6275, 33, 5), (6325, 27, 13), (6379, 36, 7), (6438, 21, 7), (6480, 19, 7), (6516, 27, 5), (6563, 30, 5), (6647, 21, 5), (6689, 29, 7), (6760, 20, 5), (6806, 54, 7), (6864, 23, 7), (6935, 45, 5), (6975, 19, 23), (7025, 21, 5), (7120, 32, 5), (7166, 22, 7), (7211, 50, 19), (7263, 23, 5), (7323, 38, 5), (7365, 35, 11), (7421, 20, 5), (7476, 19, 5), (7516, 27, 5), (7580, 20, 5), (7652, 26, 5), (7694, 43, 7), (7758, 25, 11), (7803, 22, 5), (7865, 39, 11), (7927, 25, 5), (7980, 21, 5), (8015, 24, 5), (8053, 26, 5), (8122, 21, 5), (8176, 20, 5), (8242, 32, 7), (8271, 26, 7), (8310, 20, 5), (8373, 23, 5), (8439, 33, 13), (8485, 19, 7), (8526, 20, 5), (8568, 78, 5), (8626, 103, 5), (8673, 21, 13), (8719, 20, 7), (8775, 32, 5), (8836, 22, 13), (8882, 50, 5), (8937, 34, 5), (8986, 26, 23), (9027, 36, 11), (9086, 43, 5), (9125, 33, 5), (9174, 36, 13), (9258, 29, 7), (9298, 49, 13), (9371, 24, 5), (9427, 49, 5), (9531, 60, 5), (9553, 27, 5), (9621, 24, 5), (9658, 37, 7), (9696, 20, 5), (9747, 24, 7), (9790, 36, 5), (9838, 27, 5), (9881, 32, 5), (9941, 19, 5), (10006, 27, 5), (10055, 29, 5), (10095, 44, 5), (10130, 35, 11), (10173, 37, 13), (10242, 22, 5), (10307, 21, 5), (10360, 23, 11), (10460, 28, 5), (10501, 91, 5), (10564, 19, 7), (10621, 42, 7), (10681, 19, 5), (10744, 19, 7), (10801, 19, 5), (10833, 21, 11), (10891, 52, 5), (10939, 49, 7), (10966, 24, 5), (11027, 30, 5), (11090, 40, 5), (11155, 29, 5), (11182, 22, 5), (11247, 20, 11), (11288, 21, 17), (11320, 19, 7), (11377, 37, 5), (11442, 33, 5), (11516, 22, 7), (11554, 30, 11), (11600, 20, 5), (11706, 39, 5), (11755, 21, 5), (11790, 37, 5), (11855, 168, 5), (11893, 65, 13), (11917, 30, 5), (11965, 19, 11), (12013, 22, 5), (12079, 39, 19), (12130, 21, 5), (12216, 35, 5), (12253, 26, 5), (12310, 29, 5), (12356, 55, 5), (12401, 119, 5), (12453, 23, 5), (12546, 30, 7), (12593, 22, 5), (12652, 24, 7), (12677, 22, 5), (12716, 27, 5), (12765, 44, 5), (12818, 19, 5), (12867, 34, 5), (12917, 22, 5), (12976, 28, 5), (13033, 23, 5), (13091, 19, 5), (13140, 37, 5), (13185, 20, 5), (13238, 29, 11), (13302, 22, 5), (13336, 34, 7), (13423, 207, 5), (13462, 20, 11), (13500, 23, 7), (13549, 23, 7), (13600, 19, 7), (13679, 22, 7), (13720, 23, 17), (13772, 22, 5), (13808, 33, 13), (13849, 21, 7), (13894, 24, 13), (13931, 22, 7), (13985, 21, 5), (14058, 27, 5), (14127, 20, 11), (14162, 20, 11), (14211, 80, 5), (14247, 28, 13), (14305, 23, 7), (14340, 20, 5), (14393, 22, 5), (14424, 29, 7), (14513, 19, 5), (14568, 34, 5), (14611, 79, 5), (14653, 19, 5), (14706, 30, 13), (14760, 24, 5), (14818, 29, 7), (14865, 20, 5), (14926, 100, 5), (14963, 47, 5), (15007, 22, 5), (15070, 32, 5), (15093, 23, 5), (15149, 43, 7), (15240, 19, 7), (15319, 23, 7), (15374, 19, 13), (15429, 20, 13), (15460, 45, 5), (15495, 23, 7), (15552, 22, 5), (15598, 21, 7), (15640, 21, 5), (15705, 33, 5), (15740, 24, 5), (15803, 165, 19), (15862, 21, 5), (15923, 22, 5), (15982, 28, 7), (16010, 25, 5), (16050, 28, 5), (16126, 28, 5), (16167, 45, 5), (16242, 30, 5), (16287, 21, 5), (16343, 19, 5), (16368, 31, 5), (16421, 20, 5), (16485, 20, 5), (16521, 22, 7), (16557, 25, 5), (16626, 20, 5), (16714, 19, 7), (16782, 24, 7), (16844, 19, 13), (16910, 19, 7), (16942, 28, 17), (16979, 20, 7), (17022, 21, 5), (17095, 52, 5), (17147, 50, 5), (17207, 20, 11), (17238, 30, 5), (17286, 19, 5), (17330, 33, 5), (17396, 22, 7), (17460, 24, 5), (17522, 20, 13), (17613, 61, 7), (17686, 27, 5), (17707, 50, 5), (17741, 26, 7), (17787, 34, 5), (17840, 21, 5), (17869, 20, 11), (17915, 25, 5), (17945, 24, 5), (18001, 23, 5), (18048, 22, 5), (18096, 22, 7), (18137, 22, 5), (18173, 25, 7), (18235, 21, 5), (18281, 78, 11), (18322, 20, 7), (18376, 80, 5), (18421, 48, 5), (18465, 45, 5), (18553, 19, 5), (18603, 26, 5), (18649, 23, 17), (18688, 22, 5), (18736, 54, 13), (18771, 32, 5), (18826, 22, 11), (18890, 47, 7), (18917, 20, 7), (18996, 32, 5), (19023, 33, 19), (19070, 19, 17), (19100, 72, 5), (19160, 37, 5), (19205, 20, 5), (19250, 36, 5), (19268, 21, 11), (19321, 26, 17), (19345, 29, 5), (19403, 22, 5), (19433, 19, 5), (19474, 83, 13), (19513, 35, 5), (19554, 19, 19), (19591, 19, 5), (19648, 22, 5), (19703, 30, 5), (19742, 21, 5), (19783, 53, 11), (19830, 32, 5), (19881, 22, 7), (19940, 20, 5), (19986, 167, 5), (20032, 33, 5), (20087, 26, 5), (20143, 26, 5), (20195, 337, 5), (20220, 20, 5), (20256, 55, 5), (20313, 39, 5), (20378, 50, 5), (20417, 37, 5), (20473, 39, 5), (20511, 26, 11), (20536, 20, 5), (20588, 25, 7), (20665, 41, 5), (20743, 30, 5), (20778, 19, 5), (20834, 64, 11), (20863, 19, 5), (20932, 21, 5), (21001, 20, 5), (21028, 35, 5), (21068, 30, 5), (21136, 20, 5), (21190, 19, 7), (21267, 32, 17), (21324, 25, 11), (21379, 23, 11), (21436, 36, 5), (21484, 22, 7), (21522, 32, 7), (21590, 28, 5), (21646, 64, 5), (21685, 21, 5), (21727, 21, 5), (21773, 22, 5), (21823, 21, 13), (21878, 97, 11), (21919, 19, 13), (21969, 26, 7), (22016, 19, 5), (22061, 23, 5), (22105, 20, 5), (22143, 19, 5), (22191, 22, 7), (22271, 35, 5), (22307, 25, 5), (22349, 20, 19), (22381, 40, 5), (22422, 37, 5), (22467, 21, 5), (22520, 68, 5), (22593, 27, 5), (22638, 34, 5), (22683, 30, 5), (22740, 29, 5), (22789, 26, 7), (22848, 37, 13), (22883, 27, 5), (22936, 23, 5), (22964, 26, 7), (23024, 20, 11), (23081, 27, 5), (23126, 28, 5), (23162, 24, 11), (23202, 33, 5), (23260, 40, 5), (23305, 19, 13), (23356, 30, 11), (23384, 23, 7), (23423, 22, 5), (23466, 31, 5), (23496, 23, 5), (23568, 23, 5), (23615, 35, 7), (23657, 57, 5), (23695, 20, 5), (23755, 53, 5), (23797, 29, 5), (23868, 25, 7), (23914, 39, 7), (23954, 19, 13), (23984, 28, 13), (24047, 22, 5), (24103, 19, 5), (24140, 33, 5), (24190, 29, 5), (24258, 22, 5), (24375, 71, 13), (24406, 26, 7), (24453, 19, 5), (24530, 24, 5), (24600, 21, 5), (24654, 27, 11), (24716, 27, 5), (24789, 21, 7), (24852, 24, 7), (24922, 21, 5), (24968, 34, 5), (25010, 24, 5), (25043, 53, 7), (25091, 26, 7), (25125, 36, 5), (25184, 25, 7), (25221, 20, 5), (25278, 73, 7), (25307, 24, 7), (25398, 19, 5), (25461, 27, 5), (25499, 22, 7), (25536, 30, 11), (25587, 22, 5), (25645, 23, 7), (25680, 33, 5), (25704, 20, 17), (25748, 19, 5), (25785, 20, 5), (25825, 55, 19), (25894, 22, 7), (25957, 25, 5), (26021, 48, 5), (26060, 19, 7), (26112, 54, 5), (26161, 75, 5), (26217, 30, 5), (26257, 21, 5), (26310, 23, 7), (26343, 21, 7), (26411, 36, 5), (26441, 31, 5), (26498, 21, 7), (26545, 256, 5), (26593, 19, 5), (26646, 26, 7), (26701, 24, 5), (26744, 23, 7), (26805, 21, 5), (26849, 36, 17), (26888, 31, 5), (26928, 22, 5), (26968, 23, 5), (27031, 20, 5), (27098, 23, 5), (27144, 19, 7), (27186, 27, 5), (27231, 23, 5), (27279, 21, 13), (27298, 27, 5), (27340, 23, 11), (27386, 19, 5), (27442, 69, 5), (27486, 42, 11), (27518, 46, 5), (27576, 27, 5), (27619, 44, 7), (27651, 19, 5), (27682, 53, 5), (27718, 22, 5), (27754, 33, 11), (27793, 23, 5), (27827, 100, 19), (27870, 19, 13), (27902, 20, 23), (27928, 25, 7), (27971, 43, 5), (28017, 46, 5), (28069, 20, 7), (28145, 19, 7), (28178, 38, 5), (28218, 34, 5), (28263, 23, 5), (28313, 25, 7), (28380, 28, 5), (28423, 38, 5), (28465, 21, 5), (28507, 22, 5), (28536, 24, 5), (28585, 21, 5), (28627, 32, 7), (28690, 63, 13), (28766, 38, 7), (28825, 37, 5), (28860, 25, 5), (28923, 23, 5), (28970, 20, 5), (29031, 27, 5), (29086, 32, 5), (29107, 38, 5), (29160, 35, 11), (29220, 69, 5), (29276, 31, 5), (29305, 20, 5), (29362, 20, 7), (29401, 58, 7), (29451, 22, 19), (29489, 21, 7), (29553, 46, 5), (29591, 36, 5), (29627, 38, 5), (29678, 31, 5), (29725, 19, 17), (29780, 25, 5), (29851, 34, 13), (29878, 39, 5), (29931, 23, 5), (29968, 22, 5), (30006, 56, 5), (30053, 33, 7), (30105, 28, 5), (30126, 43, 5), (30160, 20, 5), (30211, 19, 5), (30254, 20, 11), (30304, 29, 19), (30343, 33, 7), (30391, 26, 7), (30438, 19, 5), (30475, 23, 7), (30510, 23, 7), (30568, 137, 7), (30613, 55, 5), (30656, 34, 11), (30720, 33, 5), (30781, 24, 5), (30823, 19, 5), (30867, 90, 5), (30892, 28, 7), (30945, 28, 5), (30981, 24, 5), (31079, 21, 13), (31127, 24, 7), (31192, 26, 5), (31228, 37, 7), (31278, 33, 7), (31334, 19, 11), (31382, 80, 13), (31415, 19, 7), (31467, 24, 7), (31528, 21, 23), (31572, 21, 5), (31627, 20, 13), (31660, 21, 5), (31709, 20, 7), (31782, 40, 11), (31847, 81, 5), (31892, 24, 13), (31933, 26, 5), (31993, 19, 5), (32028, 27, 5), (32078, 27, 5)]

def certs5 : List (ℕ × ℕ × ℕ) := [(44, 19, 11), (78, 35, 5), (131, 30, 7), (177, 145, 5), (254, 37, 13), (323, 19, 5), (412, 21, 5), (489, 19, 7), (538, 34, 5), (611, 19, 5), (683, 23, 5), (729, 28, 7), (778, 31, 5), (843, 19, 5), (900, 132, 5), (958, 22, 5), (978, 25, 7), (1050, 43, 11), (1107, 29, 5), (1178, 39, 5), (1218, 46, 5), (1265, 19, 7), (1331, 19, 5), (1374, 19, 13), (1431, 19, 5), (1460, 33, 5), (1506, 67, 5), (1556, 19, 5), (1603, 30, 5), (1654, 28, 31), (1696, 22, 19), (1733, 21, 17), (1780, 75, 7), (1828, 67, 5), (1868, 26, 5), (1915, 45, 5), (1968, 26, 5), (2025, 19, 13), (2085, 32, 5), (2117, 53, 5), (2179, 37, 59), (2244, 32, 7), (2293, 171, 5), (2349, 30, 19), (2393, 21, 13), (2464, 37, 13), (2507, 41, 5), (2564, 27, 7), (2601, 35, 5), (2654, 20, 11), (2732, 21, 5), (2832, 20, 7), (2881, 30, 17), (2963, 27, 5), (3013, 26, 5), (3056, 20, 5), (3089, 27, 7), (3153, 25, 13), (3212, 25, 5), (3316, 31, 5), (3360, 25, 5), (3392, 41, 5), (3441, 20, 5), (3495, 25, 5), (3544, 24, 7), (3597, 44, 7), (3649, 22, 11), (3700, 39, 11), (3770, 44, 5), (3803, 46, 5), (3866, 24, 5), (3932, 32, 11), (3998, 35, 5), (4083, 22, 5), (4111, 30, 7), (4148, 93, 11), (4225, 32, 5), (4277, 25, 5), (4316, 87, 5), (4398, 31, 5), (4477, 21, 5), (4520, 25, 5), (4558, 26, 5), (4601, 24, 5), (4661, 46, 7), (4693, 19, 5), (4757, 33, 5), (4802, 30, 5), (4858, 19, 5), (4916, 19, 5), (4942, 45, 5), (4979, 24, 7), (5051, 20, 5), (5139, 19, 7), (5177, 20, 7), (5228, 19, 5), (5276, 20, 5), (5338, 53, 7), (5408, 21, 11), (5462, 49, 5), (5517, 22, 5), (5580, 28, 5), (5616, 331, 5), (5651, 24, 5), (5706, 20, 5), (5757, 20, 7), (5835, 93, 5), (5865, 21, 5), (5910, 132, 5), (5972, 80, 23), (6008, 34, 5), (6056, 19, 5), (6087, 21, 5), (6182, 25, 5), (6245, 533, 5), (6291, 26, 13), (6328, 35, 5), (6386, 52, 5), (6440, 31, 13), (6491, 40, 5), (6519, 31, 11), (6575, 24, 5), (6651, 19, 5), (6692, 24, 11), (6761, 19, 5), (6812, 28, 7), (6865, 23, 11), (6937, 20, 19), (6976, 30, 17), (7030, 19, 13), (7122, 20, 7), (7167, 21, 5), (7227, 25, 5), (7267, 58, 5), (7324, 22, 17), (7368, 26, 5), (7428, 29, 13), (7480, 27, 19), (7517, 34, 5), (7615, 25, 5), (7655, 47, 7), (7701, 20, 5), (7770, 92, 5), (7814, 22, 17), (7871, 19, 5), (7931, 43, 5), (7981, 83, 5), (8017, 34, 5), (8061, 20, 5), (8129, 19, 11), (8184, 23, 17), (8243, 26, 5), (8272, 21, 5), (8322, 25, 5), (8381, 22, 11), (8450, 31, 7), (8486, 84, 5), (8535, 24, 5), (8570, 28, 5), (8631, 19, 5), (8682, 21, 5), (8720, 43, 7), (8786, 19, 5), (8849, 26, 17), (8885, 21, 5), (8944, 19, 7), (8993, 35, 5), (9036, 20, 5), (9090, 20, 5), (9135, 20, 5), (9202, 33, 5), (9266, 28, 5), (9307, 24, 19), (9390, 19, 19), (9433, 41, 7), (9532, 37, 5), (9556, 20, 5), (9622, 36, 11), (9659, 27, 17), (9697, 28, 11), (9753, 205, 13), (9798, 21, 7), (9840, 28, 5), (9894, 20, 7), (9945, 27, 7), (10008, 27, 5), (10060, 20, 5), (10096, 24, 5), (10132, 36, 7), (10185, 25, 5), (10244, 23, 7), (10308, 23, 5), (10385, 24, 5), (10461, 23, 5), (10502, 40, 19), (10565, 24, 5), (10638, 23, 5), (10693, 29, 7), (10747, 24, 7), (10803, 127, 5), (10840, 20, 5), (10903, 27, 5), (10947, 21, 5), (10973, 29, 7), (11033, 38, 5), (11091, 19, 5), (11168, 34, 5), (11188, 27, 5), (11254, 23, 11), (11290, 51, 13), (11326, 20, 5), (11381, 39, 5), (11453, 23, 5), (11517, 61, 5), (11557, 24, 11), (11646, 36, 5), (11711, 27, 5), (11761, 20, 5), (11798, 149, 7), (11857, 49, 5), (11895, 19, 11), (11923, 27, 5), (11967, 20, 7), (12014, 147, 7), (12080, 20, 5), (12140, 39, 7), (12218, 31, 5), (12258, 19, 5), (12321, 23, 5), (12361, 22, 7), (12413, 33, 7), (12469, 49, 11), (12548, 51, 5), (12607, 26, 5), (12660, 44, 5), (12684, 22, 11), (12723, 23, 5), (12768, 22, 5), (12826, 24, 5), (12872, 29, 5), (12920, 29, 5), (12977, 74, 5), (13034, 20, 17), (13097, 44, 11), (13141, 30, 7), (13195, 19, 11), (13243, 19, 5), (13304, 33, 11), (13339, 24, 11), (13430, 35, 7), (13470, 36, 5), (13504, 28, 7), (13551, 31, 5), (13602, 22, 5), (13681, 20, 5), (13729, 28, 17), (13777, 25, 5), (13812, 29, 5), (13850, 120, 5), (13895, 25, 5), (13934, 29, 7), (13987, 109, 5), (14074, 24, 17), (14130, 20, 5), (14165, 20, 5), (14214, 21, 13), (14251, 32, 5), (14308, 25, 17), (14349, 84, 13), (14397, 30, 5), (14426, 20, 5), (14517, 32, 7), (14571, 30, 13), (14613, 23, 5), (14662, 42, 5), (14723, 37, 11), (14771, 23, 5), (14821, 22, 17), (14870, 36, 5), (14935, 84, 5), (14977, 30, 5), (15010, 25, 5), (15075, 24, 5), (15106, 19, 5), (15155, 21, 5), (15270, 21, 5), (15322, 28, 7), (15388, 19, 5), (15436, 19, 5), (15470, 19, 11), (15500, 37, 5), (15557, 20, 7), (15600, 20, 5), (15642, 26, 5), (15709, 32, 11), (15741, 19, 5), (15808, 25, 11), (15865, 21, 5), (15924, 26, 7), (15984, 20, 7), (16018, 25, 17), (16073, 26, 5), (16143, 23, 5), (16174, 53, 7), (16246, 24, 5), (16298, 21, 7), (16347, 33, 5), (16370, 33, 5), (16422, 20, 17), (16487, 24, 7), (16527, 20, 11), (16567, 20, 11), (16638, 22, 5), (16732, 25, 5), (16783, 30, 5), (16874, 35, 7), (16913, 59, 5), (16947, 94, 5), (16981, 40, 5), (17028, 39, 5), (17096, 54, 7), (17159, 25, 11), (17212, 22, 5), (17240, 33, 5), (17288, 25, 7), (17334, 36, 7), (17397, 81, 5), (17481, 24, 5), (17537, 28, 11), (17616, 35, 5), (17691, 30, 7), (17709, 34, 7), (17745, 24, 5), (17788, 49, 7), (17841, 24, 5), (17873, 43, 5), (17918, 19, 5), (17958, 26, 5), (18003, 23, 5), (18057, 48, 11), (18099, 20, 7), (18149, 26, 13), (18183, 21, 11), (18244, 19, 11), (18283, 27, 5), (18325, 41, 5), (18387, 21, 5), (18432, 28, 7), (18510, 21, 5), (18557, 29, 5), (18614, 37, 7), (18650, 25, 5), (18691, 19, 5), (18741, 31, 5), (18772, 37, 5), (18836, 43, 5), (18892, 24, 13), (18926, 31, 5), (18998, 34, 5), (19028, 22, 5), (19075, 25, 5), (19102, 21, 5), (19167, 53, 5), (19210, 27, 7), (19251, 20, 5), (19273, 22, 5), (19322, 28, 11), (19346, 19, 5), (19418, 19, 5), (19434, 25, 13), (19475, 19, 7), (19518, 46, 5), (19558, 71, 5), (19592, 33, 5), (19651, 22, 11), (19706, 19, 5), (19744, 24, 11), (19799, 24, 7), (19835, 21, 5), (19884, 24, 11), (19955, 19, 7), (20001, 52, 5), (20034, 19, 13), (20098, 22, 5), (20156, 39, 5), (20197, 30, 5), (20223, 26, 5), (20275, 25, 5), (20325, 32, 5), (20380, 41, 5), (20422, 21, 5), (20476, 32, 5), (20513, 38, 5), (20542, 33, 5), (20595, 23, 13), (20670, 20, 5), (20745, 21, 5), (20785, 57, 5), (20835, 20, 5), (20876, 46, 13), (20943, 46, 5), (21003, 21, 7), (21037, 21, 5), (21076, 23, 5), (21140, 20, 5), (21198, 85, 11), (21273, 27, 5), (21334, 30, 7), (21382, 21, 5), (21443, 22, 5), (21485, 19, 13), (21525, 25, 5), (21596, 20, 5), (21651, 23, 5), (21690, 27, 13), (21743, 19, 5), (21776, 26, 7), (21830, 101, 5), (21893, 59, 5), (21926, 28, 5), (21982, 30, 5), (22024, 28, 17), (22065, 19, 7), (22110, 24, 5), (22145, 20, 5), (22213, 33, 7), (22281, 30, 13), (22311, 54, 7), (22354, 29, 7), (22387, 34, 5), (22425, 35, 7), (22474, 24, 13), (22542, 24, 7), (22605, 27, 7), (22640, 19, 17), (22685, 25, 5), (22744, 20, 13), (22821, 38, 19), (22850, 27, 7), (22887, 36, 11), (22941, 102, 7), (22971, 20, 5), (23027, 20, 7), (23091, 23, 5), (23129, 19, 7), (23163, 21, 11), (23207, 21, 5), (23269, 23, 19), (23306, 22, 11), (23361, 30, 7), (23389, 27, 7), (23433, 23, 5), (23467, 20, 7), (23512, 32, 7), (23570, 23, 13), (23620, 24, 5), (23661, 19, 5), (23697, 21, 5), (23762, 129, 5), (23801, 31, 5), (23873, 22, 5), (23918, 19, 5), (23962, 50, 5), (23995, 23, 7), (24053, 23, 5), (24108, 21, 11), (24141, 48, 5), (24200, 19, 7), (24267, 22, 5), (24376, 78, 7), (24410, 176, 5), (24455, 20, 5), (24541, 19, 5), (24607, 25, 5), (24670, 43, 13), (24717, 21, 5), (24793, 39, 5), (24866, 36, 5), (24928, 22, 5), (24977, 28, 7), (25017, 21, 5), (25048, 25, 11), (25092, 44, 7), (25127, 68, 7), (25188, 42, 5), (25223, 45, 7), (25279, 36, 7), (25313, 19, 5), (25406, 23, 5), (25463, 33, 11), (25500, 23, 7), (25537, 40, 7), (25597, 34, 5), (25652, 41, 5), (25681, 38, 17), (25712, 101, 5), (25756, 20, 5), (25789, 35, 13), (25845, 20, 5), (25904, 21, 17), (25972, 33, 5), (26022, 30, 5), (26065, 21, 5), (26122, 21, 5), (26167, 20, 11), (26219, 41, 7), (26260, 20, 5), (26313, 19, 5), (26357, 78, 5), (26415, 32, 5), (26450, 32, 5), (26511, 136, 5), (26549, 28, 7), (26616, 40, 5), (26655, 29, 5), (26706, 82, 7), (26756, 22, 13), (26806, 20, 5), (26853, 41, 13), (26898, 21, 11), (26932, 21, 5), (26973, 58, 5), (27040, 25, 5), (27099, 25, 11), (27158, 35, 5), (27190, 31, 11), (27236, 23, 5), (27280, 23, 13), (27301, 178, 7), (27342, 24, 11), (27395, 29, 5), (27448, 29, 13), (27491, 43, 5), (27519, 24, 7), (27582, 21, 5), (27622, 25, 5), (27654, 21, 11), (27683, 27, 5), (27719, 20, 7), (27756, 22, 7), (27800, 19, 19), (27829, 20, 7), (27875, 23, 11), (27906, 24, 5), (27931, 32, 5), (27984, 28, 7), (28024, 30, 7), (28093, 21, 7), (28152, 20, 11), (28180, 24, 5), (28232, 20, 13), (28281, 26, 19), (28317, 30, 5), (28388, 19, 5), (28431, 47, 5), (28471, 31, 5), (28508, 27, 5), (28538, 23, 5), (28596, 31, 5), (28628, 27, 5), (28696, 30, 7), (28772, 33, 5), (28826, 22, 17), (28861, 23, 5), (28925, 25, 5), (28977, 20, 7), (29040, 51, 11), (29089, 20, 7), (29110, 57, 5), (29171, 19, 5), (29227, 48, 7), (29281, 19, 5), (29318, 34, 5), (29367, 22, 5), (29418, 261, 13), (29457, 37, 5), (29498, 49, 17), (29556, 196, 5), (29598, 19, 5), (29645, 19, 11), (29681, 67, 5), (29731, 24, 5), (29807, 101, 5), (29852, 33, 5), (29880, 20, 5), (29938, 25, 7), (29970, 27, 7), (30008, 23, 5), (30060, 61, 5), (30106, 19, 5), (30130, 39, 7), (30168, 55, 5), (30213, 35, 5), (30258, 50, 5), (30306, 22, 11), (30351, 20, 5), (30399, 20, 19), (30441, 22, 7), (30478, 39, 5), (30515, 49, 5), (30570, 20, 5), (30616, 32, 5), (30668, 22, 5), (30722, 21, 5), (30790, 27, 13), (30828, 26, 5), (30871, 56, 5), (30895, 24, 5), (30948, 31, 5), (30986, 32, 5), (31084, 35, 7), (31138, 25, 13), (31201, 19, 5), (31231, 30, 13), (31300, 39, 7), (31348, 21, 7), (31385, 21, 5), (31422, 21, 5), (31470, 36, 5), (31536, 68, 5), (31579, 24, 7), (31641, 19, 5), (31665, 33, 5), (31734, 24, 7), (31789, 21, 7), (31858, 22, 5), (31907, 38, 5), (31943, 21, 7), (32002, 45, 5), (32036, 26, 7), (32082, 46, 5)]

def certs6 : List (ℕ × ℕ × ℕ) := [(48, 19, 5), (87, 20, 7), (132, 22, 5), (179, 39, 29), (267, 50, 5), (324, 30, 7), (422, 22, 5), (498, 31, 5), (539, 26, 23), (620, 56, 5), (690, 20, 5), (733, 19, 5), (784, 22, 17), (848, 22, 5), (905, 19, 13), (962, 34, 5), (981, 22, 7), (1062, 22, 5), (1109, 22, 29), (1183, 25, 11), (1219, 28, 7), (1268, 31, 5), (1347, 26, 5), (1390, 53, 5), (1439, 20, 7), (1466, 23, 5), (1507, 84, 7), (1563, 58, 5), (1606, 22, 11), (1656, 35, 5), (1703, 27, 5), (1741, 19, 5), (1795, 47, 7), (1829, 120, 7), (1873, 69, 13), (1920, 19, 11), (1978, 33, 11), (2031, 35, 5), (2092, 25, 5), (2118, 59, 5), (2188, 21, 19), (2251, 20, 5), (2302, 24, 23), (2370, 21, 5), (2395, 68, 5), (2466, 30, 7), (2511, 19, 5), (2566, 30, 11), (2604, 20, 29), (2661, 74, 11), (2740, 19, 13), (2837, 24, 7), (2895, 33, 5), (2968, 34, 5), (3019, 24, 7), (3062, 26, 5), (3091, 24, 5), (3176, 48, 5), (3215, 49, 5), (3318, 25, 13), (3361, 46, 7), (3398, 57, 7), (3444, 19, 17), (3497, 21, 5), (3562, 37, 5), (3603, 21, 7), (3651, 47, 5), (3706, 24, 5), (3773, 45, 11), (3805, 20, 5), (3868, 146, 5), (3935, 19, 7), (4034, 19, 11), (4085, 21, 5), (4116, 19, 5), (4162, 24, 11), (4236, 34, 7), (4279, 19, 11), (4318, 19, 5), (4407, 20, 7), (4481, 251, 5), (4524, 22, 13), (4561, 35, 5), (4617, 24, 13), (4670, 23, 11), (4694, 21, 11), (4759, 21, 11), (4821, 28, 5), (4873, 46, 5), (4920, 20, 5), (4943, 23, 5), (4994, 22, 11), (5060, 21, 5), (5145, 33, 5), (5185, 20, 5), (5231, 142, 17), (5282, 26, 5), (5351, 19, 5), (5425, 19, 17), (5471, 20, 5), (5519, 46, 11), (5583, 26, 5), (5623, 51, 5), (5653, 39, 5), (5707, 22, 5), (5768, 19, 5), (5840, 27, 7), (5866, 20, 5), (5916, 32, 5), (5975, 27, 13), (6009, 23, 7), (6057, 40, 13), (6101, 27, 5), (6189, 23, 11), (6246, 30, 7), (6294, 22, 7), (6345, 23, 7), (6395, 32, 5), (6442, 30, 5), (6500, 20, 5), (6522, 32, 11), (6588, 49, 7), (6654, 29, 7), (6693, 37, 7), (6763, 25, 7), (6815, 23, 7), (6882, 88, 7), (6939, 21, 7), (6981, 24, 5), (7042, 30, 5), (7132, 34, 5), (7168, 26, 5), (7233, 39, 5), (7281, 28, 5), (7333, 21, 11), (7369, 19, 7), (7432, 24, 7), (7485, 27, 7), (7519, 26, 11), (7627, 21, 5), (7666, 44, 5), (7702, 28, 13), (7772, 30, 5), (7822, 22, 5), (7886, 20, 5), (7932, 73, 5), (7982, 21, 5), (8020, 19, 7), (8070, 19, 7), (8135, 41, 5), (8188, 21, 7), (8247, 20, 29), (8277, 24, 7), (8348, 38, 5), (8385, 19, 7), (8452, 34, 5), (8488, 23, 5), (8537, 30, 5), (8572, 30, 5), (8632, 20, 13), (8685, 19, 7), (8731, 42, 7), (8789, 24, 11), (8857, 37, 5), (8891, 68, 5), (8962, 24, 7), (8997, 30, 5), (9054, 23, 7), (9095, 24, 5), (9138, 35, 5), (9209, 27, 17), (9267, 20, 7), (9312, 48, 7), (9395, 20, 5), (9446, 28, 5), (9537, 32, 7), (9561, 31, 5), (9625, 23, 17), (9668, 34, 5), (9704, 31, 17), (9767, 22, 5), (9802, 28, 13), (9843, 22, 5), (9898, 23, 5), (9958, 35, 5), (10010, 24, 5), (10061, 24, 5), (10099, 22, 7), (10147, 20, 7), (10192, 22, 5), (10264, 19, 17), (10326, 28, 5), (10388, 19, 5), (10467, 40, 23), (10506, 22, 7), (10572, 24, 7), (10641, 34, 7), (10698, 19, 5), (10765, 20, 5), (10805, 32, 5), (10851, 31, 5), (10910, 23, 7), (10949, 29, 11), (10983, 23, 5), (11048, 46, 5), (11106, 20, 5), (11170, 29, 5), (11204, 20, 7), (11257, 20, 11), (11297, 21, 5), (11327, 29, 5), (11388, 43, 5), (11454, 24, 7), (11518, 25, 11), (11566, 27, 5), (11647, 33, 5), (11720, 31, 17), (11762, 24, 7), (11804, 30, 7), (11861, 24, 5), (11896, 19, 5), (11930, 19, 11), (11971, 22, 7), (12017, 20, 11), (12090, 25, 5), (12147, 24, 7), (12219, 23, 7), (12262, 21, 5), (12326, 31, 5), (12364, 31, 11), (12415, 20, 5), (12475, 19, 7), (12558, 21, 11), (12610, 19, 11), (12661, 98, 13), (12697, 34, 5), (12733, 27, 5), (12773, 22, 5), (12827, 50, 5), (12882, 24, 7), (12937, 29, 5), (12996, 30, 11), (13038, 30, 5), (13101, 39, 5), (13143, 35, 5), (13196, 76, 5), (13248, 30, 5), (13306, 23, 5), (13343, 113, 13), (13434, 19, 7), (13477, 30, 5), (13507, 20, 7), (13555, 33, 5), (13617, 52, 11), (13685, 23, 11), (13731, 44, 5), (13781, 32, 5), (13813, 43, 5), (13865, 23, 11), (13896, 20, 5), (13938, 55, 5), (13999, 27, 11), (14086, 36, 5), (14135, 21, 5), (14178, 21, 7), (14216, 26, 7), (14272, 22, 5), (14313, 19, 5), (14354, 77, 7), (14400, 19, 7), (14449, 25, 7), (14521, 24, 5), (14580, 32, 5), (14618, 39, 5), (14678, 26, 5), (14730, 25, 5), (14788, 27, 5), (14828, 43, 5), (14871, 30, 7), (14936, 27, 5), (14980, 20, 5), (15022, 20, 13), (15077, 28, 7), (15110, 23, 7), (15161, 28, 5), (15282, 41, 5), (15324, 43, 7), (15396, 26, 7), (15443, 25, 7), (15471, 31, 5), (15507, 28, 11), (15562, 32, 11), (15605, 19, 13), (15650, 21, 5), (15716, 43, 5), (15753, 22, 5), (15810, 23, 7), (15866, 23, 5), (15929, 20, 7), (15987, 22, 5), (16020, 41, 5), (16074, 22, 17), (16145, 28, 5), (16197, 25, 5), (16247, 26, 5), (16301, 32, 5), (16350, 19, 7), (16380, 20, 5), (16447, 21, 5), (16500, 23, 13), (16534, 19, 13), (16580, 35, 7), (16641, 30, 7), (16741, 26, 7), (16788, 21, 7), (16877, 60, 11), (16921, 30, 7), (16951, 27, 5), (16983, 22, 5), (17063, 23, 5), (17103, 22, 5), (17175, 21, 5), (17213, 35, 5), (17249, 34, 7), (17301, 96, 5), (17355, 28, 5), (17404, 139, 13), (17485, 27, 17), (17543, 37, 7), (17621, 19, 5), (17692, 29, 5), (17713, 30, 5), (17751, 19, 5), (17789, 22, 19), (17843, 19, 5), (17875, 23, 7), (17921, 26, 13), (17959, 23, 7), (18015, 23, 7), (18062, 42, 5), (18105, 25, 5), (18150, 31, 7), (18188, 19, 5), (18247, 24, 7), (18286, 82, 13), (18335, 63, 7), (18391, 24, 5), (18435, 45, 5), (18517, 72, 7), (18559, 19, 13), (18617, 26, 5), (18652, 45, 5), (18692, 21, 5), (18743, 35, 5), (18773, 19, 5), (18841, 50, 7), (18895, 19, 11), (18943, 19, 5), (19000, 28, 5), (19035, 24, 5), (19076, 23, 5), (19107, 21, 5), (19170, 24, 5), (19214, 19, 7), (19254, 59, 7), (19291, 23, 5), (19324, 42, 11), (19358, 30, 5), (19420, 31, 13), (19438, 35, 5), (19476, 28, 5), (19520, 20, 5), (19560, 25, 5), (19601, 59, 5), (19658, 19, 5), (19707, 138, 5), (19749, 24, 7), (19804, 29, 11), (19849, 44, 7), (19888, 23, 5), (19957, 21, 5), (20008, 19, 5), (20036, 24, 5), (20101, 20, 5), (20157, 24, 13), (20203, 34, 5), (20225, 39, 7), (20276, 24, 5), (20327, 22, 5), (20386, 31, 5), (20428, 30, 5), (20482, 22, 5), (20515, 35, 11), (20553, 37, 7), (20605, 23, 7), (20676, 43, 5), (20751, 26, 7), (20792, 30, 5), (20846, 22, 11), (20893, 21, 7), (20946, 27, 5), (21008, 22, 5), (21046, 24, 5), (21092, 20, 11), (21142, 52, 11), (21207, 26, 5), (21278, 22, 5), (21340, 36, 5), (21385, 20, 5), (21445, 21, 5), (21490, 25, 5), (21530, 21, 5), (21620, 21, 5), (21660, 25, 5), (21695, 37, 5), (21745, 31, 11), (21786, 30, 7), (21842, 40, 23), (21895, 32, 5), (21940, 19, 11), (21989, 25, 11), (22027, 29, 5), (22073, 19, 5), (22117, 36, 11), (22147, 29, 5), (22226, 19, 5), (22285, 36, 5), (22320, 20, 5), (22355, 24, 5), (22395, 45, 5), (22426, 19, 5), (22486, 22, 13), (22558, 53, 7), (22612, 33, 5), (22653, 19, 5), (22691, 38, 7), (22745, 64, 5), (22824, 20, 7), (22853, 25, 7), (22892, 25, 5), (22946, 43, 5), (22976, 31, 5), (23037, 20, 11), (23098, 27, 5), (23137, 24, 7), (23164, 25, 7), (23209, 29, 7), (23270, 19, 11), (23312, 21, 5), (23366, 30, 13), (23390, 41, 5), (23440, 41, 5), (23471, 23, 5), (23517, 24, 11), (23573, 26, 5), (23625, 52, 5), (23662, 22, 5), (23706, 30, 11), (23766, 22, 7), (23808, 103, 5), (23883, 23, 5), (23921, 19, 5), (23963, 33, 7), (23998, 31, 5), (24060, 19, 7), (24111, 19, 5), (24150, 19, 11), (24202, 20, 7), (24298, 47, 5), (24385, 21, 5), (24420, 29, 5), (24459, 20, 13), (24543, 29, 23), (24621, 31, 5), (24675, 61, 5), (24731, 24, 5), (24805, 33, 5), (24875, 29, 5), (24932, 25, 5), (24978, 30, 5), (25026, 26, 11), (25062, 36, 7), (25095, 31, 13), (25142, 25, 5), (25189, 19, 13), (25225, 23, 7), (25281, 23, 5), (25321, 96, 5), (25418, 22, 5), (25464, 58, 7), (25505, 21, 5), (25539, 22, 11), (25610, 45, 5), (25653, 39, 5), (25690, 19, 11), (25715, 20, 5), (25767, 36, 17), (25792, 26, 5), (25860, 21, 5), (25920, 20, 5), (25973, 23, 5), (26027, 29, 5), (26074, 23, 7), (26125, 25, 5), (26170, 45, 5), (26222, 25, 5), (26263, 38, 5), (26314, 20, 19), (26364, 21, 7), (26418, 46, 5), (26451, 19, 5), (26520, 60, 5), (26552, 20, 11), (26619, 30, 7), (26672, 24, 7), (26714, 19, 11), (26765, 27, 17), (26807, 26, 5), (26856, 20, 5), (26899, 39, 7), (26934, 21, 7), (26980, 19, 11), (27049, 25, 7), (27106, 19, 5), (27162, 28, 11), (27191, 34, 11), (27238, 22, 5), (27281, 27, 5), (27302, 25, 5), (27344, 34, 11), (27397, 61, 5), (27459, 24, 7), (27493, 27, 5), (27535, 20, 5), (27589, 30, 7), (27628, 30, 5), (27657, 20, 11), (27689, 24, 61), (27720, 27, 17), (27764, 19, 11), (27807, 21, 5), (27834, 30, 7), (27877, 20, 7), (27910, 23, 53), (27939, 19, 23), (27985, 20, 5), (28030, 24, 5), (28098, 22, 5), (28155, 28, 5), (28190, 19, 7), (28233, 30, 5), (28282, 70, 5), (28321, 19, 5), (28396, 30, 11), (28444, 21, 7), (28474, 19, 7), (28510, 20, 5), (28543, 38, 5), (28602, 24, 13), (28636, 40, 5), (28705, 21, 5), (28777, 56, 11), (28828, 31, 5), (28863, 21, 7), (28926, 19, 5), (28990, 19, 11), (29055, 23, 13), (29090, 21, 5), (29122, 76, 19), (29172, 24, 7), (29237, 30, 5), (29285, 29, 5), (29320, 32, 5), (29380, 19, 7), (29422, 20, 17), (29460, 24, 5), (29507, 45, 5), (29557, 22, 5), (29603, 21, 13), (29647, 24, 7), (29689, 24, 7), (29738, 19, 5), (29827, 20, 17), (29853, 21, 7), (29885, 27, 7), (29940, 20, 5), (29971, 35, 5), (30022, 30, 5), (30061, 23, 5), (30108, 46, 5), (30132, 45, 5), (30176, 28, 5), (30225, 35, 7), (30262, 53, 5), (30308, 23, 5), (30355, 28, 5), (30402, 50, 5), (30445, 19, 11), (30482, 33, 5), (30545, 24, 5), (30574, 29, 11), (30625, 43, 11), (30669, 22, 11), (30730, 28, 5), (30797, 20, 7), (30842, 28, 11), (30872, 48, 7), (30898, 35, 5), (30951, 20, 5), (31000, 27, 13), (31086, 35, 5), (31148, 19, 5), (31203, 33, 11), (31235, 25, 5), (31302, 21, 5), (31357, 50, 5), (31389, 19, 7), (31439, 27, 7), (31488, 27, 5), (31551, 19, 5), (31583, 23, 5), (31642, 25, 5), (31672, 32, 7), (31737, 26, 5), (31796, 19, 5), (31861, 20, 5), (31908, 21, 7), (31959, 30, 11), (32008, 45, 13), (32037, 22, 5), (32092, 20, 7)]

def certs7 : List (ℕ × ℕ × ℕ) := [(50, 43, 7), (93, 31, 5), (137, 20, 7), (192, 21, 5), (268, 63, 5), (338, 33, 7), (442, 28, 7), (501, 23, 5), (547, 53, 5), (639, 165, 7), (694, 19, 7), (741, 19, 5), (815, 49, 5), (861, 24, 5), (909, 50, 7), (965, 24, 5), (987, 25, 5), (1065, 31, 7), (1120, 23, 11), (1191, 100, 5), (1222, 24, 17), (1292, 20, 7), (1348, 30, 5), (1401, 19, 5), (1440, 36, 5), (1471, 22, 7), (1511, 20, 5), (1569, 38, 19), (1613, 19, 5), (1659, 42, 23), (1707, 22, 5), (1742, 32, 7), (1797, 36, 7), (1831, 27, 5), (1876, 22, 17), (1922, 29, 5), (1983, 54, 5), (2039, 19, 11), (2094, 19, 7), (2125, 39, 13), (2207, 24, 7), (2258, 21, 11), (2303, 19, 5), (2371, 19, 5), (2396, 27, 5), (2471, 34, 11), (2514, 20, 19), (2578, 34, 5), (2611, 19, 5), (2671, 27, 5), (2765, 21, 5), (2843, 65, 17), (2921, 39, 5), (2976, 26, 11), (3023, 23, 5), (3066, 20, 5), (3098, 23, 5), (3182, 29, 5), (3220, 23, 17), (3321, 20, 5), (3367, 24, 17), (3415, 35, 7), (3447, 36, 7), (3500, 20, 5), (3571, 35, 5), (3623, 23, 5), (3672, 65, 5), (3715, 63, 7), (3775, 19, 13), (3810, 49, 5), (3892, 28, 11), (3945, 27, 11), (4052, 30, 5), (4086, 19, 5), (4120, 20, 5), (4177, 21, 5), (4239, 21, 13), (4285, 20, 5), (4327, 22, 5), (4414, 20, 7), (4488, 22, 5), (4525, 23, 7), (4568, 27, 5), (4625, 24, 5), (4672, 22, 5), (4696, 22, 7), (4762, 60, 7), (4823, 115, 5), (4875, 19, 17), (4925, 21, 5), (4947, 20, 13), (4998, 19, 5), (5065, 53, 5), (5146, 43, 5), (5189, 19, 11), (5240, 57, 5), (5287, 25, 5), (5353, 27, 5), (5430, 20, 5), (5476, 51, 5), (5528, 21, 7), (5589, 26, 7), (5625, 27, 11), (5655, 25, 5), (5713, 31, 5), (5791, 42, 7), (5845, 27, 11), (5868, 21, 7), (5935, 61, 5), (5979, 29, 11), (6022, 34, 5), (6063, 71, 5), (6106, 19, 5), (6197, 24, 7), (6249, 37, 7), (6302, 21, 5), (6346, 27, 5), (6406, 22, 7), (6457, 21, 5), (6501, 22, 7), (6528, 23, 5), (6594, 27, 11), (6657, 24, 17), (6698, 25, 7), (6766, 27, 5), (6821, 19, 5), (6883, 42, 5), (6945, 29, 5), (6989, 20, 7), (7053, 26, 5), (7137, 20, 7), (7169, 19, 7), (7241, 22, 13), (7301, 26, 11), (7339, 19, 17), (7386, 26, 13), (7445, 21, 5), (7487, 29, 5), (7527, 22, 5), (7637, 53, 5), (7671, 22, 7), (7709, 27, 7), (7777, 24, 11), (7831, 30, 7), (7887, 46, 5), (7938, 30, 5), (7985, 27, 7), (8021, 32, 5), (8078, 29, 11), (8136, 31, 5), (8203, 21, 11), (8248, 21, 7), (8289, 26, 11), (8355, 23, 7), (8401, 26, 11), (8458, 25, 11), (8490, 20, 5), (8538, 19, 5), (8583, 47, 5), (8636, 20, 5), (8689, 19, 13), (8737, 50, 5), (8795, 19, 11), (8868, 21, 13), (8902, 28, 7), (8966, 27, 5), (9003, 25, 7), (9055, 53, 5), (9096, 50, 7), (9141, 32, 5), (9221, 27, 5), (9269, 19, 7), (9340, 33, 5), (9403, 21, 7), (9480, 40, 5), (9541, 26, 11), (9577, 29, 5), (9634, 42, 7), (9673, 21, 13), (9709, 28, 23), (9773, 25, 7), (9807, 26, 5), (9851, 19, 5), (9912, 22, 5), (9962, 41, 5), (10011, 20, 5), (10068, 19, 5), (10100, 21, 5), (10148, 19, 5), (10193, 37, 7), (10270, 19, 7), (10327, 94, 5), (10392, 29, 5), (10469, 20, 7), (10514, 25, 13), (10593, 27, 5), (10642, 73, 5), (10705, 27, 7), (10768, 34, 5), (10806, 22, 7), (10858, 37, 7), (10911, 19, 5), (10950, 25, 5), (11000, 32, 5), (11050, 60, 5), (11111, 19, 5), (11171, 26, 7), (11232, 50, 5), (11258, 27, 5), (11298, 25, 11), (11339, 30, 11), (11401, 46, 7), (11461, 19, 5), (11525, 40, 5), (11570, 52, 5), (11656, 20, 5), (11725, 21, 5), (11763, 21, 7), (11811, 19, 5), (11874, 22, 11), (11897, 29, 5), (11932, 30, 5), (11981, 26, 7), (12047, 33, 5), (12100, 35, 7), (12165, 19, 7), (12223, 109, 7), (12275, 35, 7), (12328, 34, 5), (12367, 21, 5), (12423, 51, 5), (12481, 23, 5), (12574, 49, 13), (12613, 30, 5), (12662, 22, 5), (12707, 21, 5), (12735, 109, 5), (12780, 31, 7), (12830, 20, 5), (12891, 51, 5), (12938, 30, 5), (13010, 41, 5), (13047, 32, 7), (13113, 19, 5), (13146, 23, 5), (13197, 84, 7), (13255, 29, 5), (13312, 20, 13), (13346, 60, 5), (13435, 27, 7), (13479, 23, 7), (13509, 22, 7), (13572, 20, 7), (13626, 99, 5), (13689, 39, 11), (13753, 25, 7), (13786, 20, 5), (13815, 21, 5), (13868, 22, 5), (13897, 33, 5), (13947, 22, 5), (14017, 37, 5), (14095, 20, 5), (14137, 42, 5), (14186, 66, 11), (14220, 24, 5), (14273, 25, 11), (14316, 22, 7), (14363, 22, 5), (14410, 23, 7), (14484, 23, 13), (14534, 22, 13), (14582, 41, 5), (14622, 25, 5), (14682, 21, 5), (14736, 28, 5), (14792, 25, 5), (14835, 61, 5), (14873, 22, 5), (14942, 21, 5), (14990, 21, 5), (15039, 22, 13), (15078, 19, 5), (15113, 167, 5), (15173, 63, 5), (15296, 19, 5), (15325, 19, 13), (15401, 20, 5), (15448, 23, 5), (15472, 33, 5), (15509, 27, 11), (15572, 48, 17), (15608, 21, 7), (15656, 24, 5), (15719, 26, 7), (15758, 22, 5), (15821, 34, 7), (15887, 21, 5), (15933, 22, 5), (15990, 27, 7), (16031, 19, 5), (16075, 20, 5), (16146, 24, 5), (16207, 22, 5), (16248, 19, 5), (16305, 45, 5), (16352, 36, 11), (16381, 26, 13), (16455, 19, 7), (16507, 409, 5), (16536, 39, 5), (16584, 61, 7), (16648, 31, 5), (16743, 25, 7), (16790, 24, 5), (16881, 27, 5), (16928, 27, 5), (16965, 20, 5), (16998, 49, 13), (17070, 20, 5), (17105, 41, 5), (17183, 22, 5), (17217, 24, 13), (17250, 85, 5), (17305, 116, 5), (17357, 29, 5), (17410, 73, 5), (17494, 29, 11), (17546, 26, 7), (17623, 30, 5), (17695, 19, 7), (17720, 25, 5), (17754, 25, 11), (17793, 21, 13), (17850, 19, 11), (17878, 34, 5), (17922, 24, 7), (17960, 19, 7), (18034, 21, 7), (18063, 26, 5), (18113, 21, 11), (18151, 20, 5), (18197, 41, 5), (18249, 25, 11), (18294, 27, 7), (18357, 32, 7), (18396, 23, 5), (18447, 25, 5), (18518, 25, 19), (18562, 41, 5), (18621, 22, 7), (18657, 45, 5), (18698, 31, 5), (18748, 22, 5), (18796, 23, 5), (18851, 34, 17), (18898, 22, 5), (18950, 101, 5), (19005, 45, 5), (19040, 21, 5), (19078, 26, 5), (19112, 21, 5), (19171, 23, 5), (19216, 22, 7), (19260, 28, 5), (19292, 20, 11), (19328, 26, 5), (19371, 46, 17), (19421, 27, 5), (19446, 22, 13), (19477, 21, 5), (19531, 22, 7), (19570, 23, 11), (19604, 20, 7), (19664, 44, 11), (19715, 37, 5), (19760, 20, 5), (19817, 36, 11), (19853, 25, 7), (19892, 34, 5), (19960, 23, 7), (20010, 24, 5), (20040, 28, 5), (20113, 19, 5), (20167, 24, 11), (20206, 24, 5), (20228, 47, 5), (20281, 19, 5), (20335, 25, 5), (20398, 19, 5), (20433, 21, 17), (20484, 19, 13), (20519, 24, 7), (20554, 21, 7), (20615, 23, 11), (20683, 21, 7), (20753, 27, 5), (20799, 27, 7), (20850, 35, 7), (20897, 21, 5), (20947, 22, 5), (21009, 24, 7), (21053, 21, 17), (21099, 37, 7), (21144, 20, 7), (21216, 24, 5), (21281, 46, 7), (21352, 40, 11), (21401, 39, 5), (21455, 29, 5), (21492, 28, 11), (21550, 53, 5), (21622, 25, 5), (21661, 22, 13), (21697, 20, 7), (21751, 24, 5), (21787, 29, 5), (21849, 21, 7), (21896, 40, 5), (21947, 28, 17), (21991, 48, 5), (22036, 19, 5), (22075, 21, 5), (22122, 25, 5), (22155, 20, 5), (22233, 77, 17), (22295, 21, 5), (22325, 33, 5), (22357, 29, 5), (22400, 28, 5), (22427, 20, 7), (22491, 19, 5), (22559, 24, 7), (22621, 24, 5), (22654, 19, 11), (22722, 28, 17), (22747, 50, 5), (22825, 24, 5), (22862, 26, 5), (22893, 21, 7), (22947, 20, 11), (22980, 19, 7), (23040, 20, 5), (23108, 23, 5), (23139, 26, 7), (23171, 23, 5), (23214, 19, 11), (23272, 20, 7), (23315, 41, 5), (23370, 51, 13), (23396, 24, 5), (23449, 26, 7), (23473, 30, 5), (23538, 21, 11), (23580, 20, 5), (23632, 20, 11), (23669, 21, 7), (23728, 25, 7), (23771, 19, 5), (23818, 21, 11), (23885, 28, 5), (23928, 27, 5), (23972, 21, 5), (24021, 23, 5), (24072, 21, 5), (24117, 21, 5), (24151, 38, 11), (24208, 39, 5), (24320, 31, 13), (24386, 24, 5), (24429, 31, 7), (24468, 51, 5), (24558, 21, 7), (24630, 24, 5), (24692, 30, 5), (24735, 45, 5), (24821, 22, 7), (24885, 21, 5), (24933, 23, 5), (24980, 29, 5), (25027, 22, 5), (25064, 57, 13), (25096, 19, 5), (25143, 23, 5), (25204, 23, 7), (25236, 32, 5), (25286, 19, 5), (25347, 40, 11), (25420, 20, 5), (25470, 20, 5), (25511, 23, 5), (25568, 21, 17), (25621, 22, 7), (25661, 24, 5), (25692, 24, 7), (25725, 20, 5), (25770, 28, 5), (25797, 30, 5), (25866, 55, 5), (25928, 45, 11), (25986, 84, 5), (26029, 21, 7), (26079, 30, 11), (26126, 24, 5), (26185, 47, 11), (26223, 26, 5), (26266, 28, 5), (26315, 33, 5), (26366, 48, 5), (26422, 21, 5), (26453, 33, 11), (26523, 39, 5), (26555, 20, 5), (26625, 21, 5), (26683, 50, 5), (26716, 20, 5), (26766, 23, 5), (26812, 33, 5), (26861, 27, 5), (26902, 26, 5), (26952, 45, 5), (27003, 21, 11), (27056, 26, 11), (27108, 587, 5), (27165, 33, 5), (27203, 19, 5), (27246, 30, 7), (27282, 26, 5), (27325, 27, 13), (27351, 31, 5), (27402, 56, 7), (27466, 36, 5), (27495, 19, 7), (27547, 21, 5), (27591, 24, 5), (27630, 43, 7), (27659, 51, 7), (27691, 22, 7), (27722, 106, 5), (27769, 21, 13), (27811, 42, 17), (27845, 29, 5), (27880, 32, 5), (27911, 28, 5), (27946, 39, 5), (27991, 19, 5), (28044, 21, 7), (28100, 36, 5), (28163, 33, 7), (28191, 46, 19), (28235, 27, 13), (28289, 21, 7), (28335, 19, 7), (28402, 24, 7), (28445, 65, 5), (28483, 21, 13), (28511, 22, 11), (28561, 47, 5), (28606, 27, 5), (28645, 20, 5), (28710, 21, 5), (28783, 19, 5), (28835, 21, 5), (28867, 25, 5), (28930, 28, 5), (29010, 19, 19), (29063, 26, 5), (29091, 39, 5), (29129, 19, 13), (29180, 21, 5), (29245, 29, 5), (29290, 40, 5), (29321, 20, 5), (29381, 19, 5), (29425, 33, 5), (29461, 44, 5), (29520, 41, 5), (29563, 21, 7), (29607, 29, 5), (29652, 24, 11), (29690, 29, 5), (29740, 23, 7), (29831, 32, 5), (29857, 24, 7), (29892, 22, 5), (29943, 77, 7), (29973, 27, 5), (30025, 19, 11), (30063, 26, 5), (30115, 55, 7), (30134, 19, 7), (30178, 26, 5), (30238, 21, 7), (30276, 208, 5), (30311, 20, 5), (30356, 20, 5), (30403, 19, 5), (30451, 19, 5), (30486, 23, 5), (30546, 19, 5), (30591, 34, 7), (30626, 19, 5), (30678, 42, 5), (30732, 37, 5), (30800, 25, 5), (30851, 19, 5), (30878, 26, 5), (30900, 36, 5), (30957, 20, 7), (31012, 22, 5), (31091, 20, 5), (31159, 30, 7), (31210, 131, 7), (31249, 38, 11), (31308, 41, 7), (31365, 29, 5), (31390, 43, 11), (31441, 54, 17), (31495, 21, 5), (31552, 44, 7), (31595, 35, 7), (31644, 50, 7), (31673, 19, 5), (31742, 26, 5), (31803, 34, 5), (31862, 21, 5), (31910, 21, 5), (31976, 30, 23), (32013, 30, 5), (32047, 22, 5)]

def allCerts : List (ℕ × ℕ × ℕ) := certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7

/-- Evaluates `allSieve` strictly ONCE via pattern match and `(surv ||| cm) == cm`. -/
def checkSieveCover : Bool :=
  match allSieve with
  | (false, _) => false
  | (true, surv) =>
    let cm := certMask allCerts
    (surv ||| cm) == cm

private theorem sieve_cover_ok : checkSieveCover = true := by decide +kernel
private theorem certs0_ok : certs0.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs1_ok : certs1.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs2_ok : certs2.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs3_ok : certs3.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs4_ok : certs4.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs5_ok : certs5.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs6_ok : certs6.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel
private theorem certs7_ok : certs7.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by decide +kernel

private theorem allCerts_ok : allCerts.all (fun t => decide (19 ≤ t.2.1 ∧ t.2.1 ≤ 1200) && prothCheck (78561 + 6 * t.1) t.2.1 t.2.2) = true := by
  simp only [allCerts, List.all_append, certs0_ok, certs1_ok, certs2_ok, certs3_ok, certs4_ok, certs5_ok, certs6_ok, certs7_ok, Bool.and_self]

private theorem testBit_pow2_sub_one {m i : ℕ} (hi : i < m) :
    ((1 <<< m) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem exists_prime_le_1200 (i : ℕ) (hi : i < 32095) :
    ∃ n ≤ 1200, ((78561 + 6 * i) * 2 ^ n + 1).Prime := by
  have hcov := sieve_cover_ok
  unfold checkSieveCover at hcov
  cases hall : allSieve with
  | mk ok surv =>
    rw [hall] at hcov
    cases ok with
    | false => simp at hcov
    | true =>
      dsimp only at hcov
      have hor : (surv ||| certMask allCerts) = certMask allCerts := beq_iff_eq.mp hcov
      by_cases hsurv : surv.testBit i = true
      · have hcm_bit : (certMask allCerts).testBit i = true := by
          have h := congrArg (fun x => x.testBit i) hor
          rw [Nat.testBit_or, hsurv] at h
          simpa using h.symm
        obtain ⟨n, a, hmem⟩ := certMask_mem hcm_bit
        have hallc := List.all_eq_true.mp allCerts_ok (i, n, a) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hallc
        exact ⟨n, hallc.1.2, prothCheck_prime (by omega) (by omega) hallc.1.1 hallc.2⟩
      · have hfalse : surv.testBit i = false := Bool.eq_false_iff.mpr hsurv
        have hgo : allSieveGo compMask sieveSpecs ((1 <<< 32095) - 1) = (true, surv) := hall
        obtain ⟨n, B, hit, hmem, hloop, hbit⟩ :=
          allSieveGo_sound hgo (testBit_pow2_sub_one hi) hfalse
        have hv := List.all_eq_true.mp sieveSpecs_valid (n, B) hmem
        simp only [decide_eq_true_eq] at hv
        exact ⟨n, hv.2.1, sieve_cert_prime hv.1 hi hv.2.2.2 hv.2.2.1 hloop hbit⟩

end OMA.P_SierpH3

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H3_R1.H3 := by
  intro k hlo hhi hmod6
  dsimp only
  intro _ hcomp
  let i := (k - 78561) / 6
  have hi : i < 32095 := by dsimp [i]; omega
  have hk_eq : 78561 + 6 * i = k := by dsimp [i]; omega
  obtain ⟨n, hn, hprime⟩ := OMA.P_SierpH3.exists_prime_le_1200 i hi
  rw [hk_eq] at hprime
  exact absurd hprime (hcomp n hn).2
