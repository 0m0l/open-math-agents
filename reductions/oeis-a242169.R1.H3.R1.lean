import OMAReductions.R_oeis_a242169_R1

/-!
# Two prime-factor estimates for primitive divisors of Franel numbers

Write `F_n` for the sum of the cubes of the entries in Pascal row `n`.
Split its prime powers into three groups according as their prime is at most
`2*n`, is larger and appeared in an earlier Franel number, or is new and large.
The first two groups have separate quantitative hypotheses. If their products
are each at most `2^n`, the lower bound `4^n < F_n` leaves a new large prime.
The finite range through 64 is certified without the quantitative hypotheses.

The recurrence certificate and backward transfer use @julianibarz's accepted
H1 proof and parent reduction `oeis-a242169.R1`.
-/
-- Credit: @nixhound

namespace OMA.R_oeis_a242169_R1_H3_R1

open OMA.S_oeis_a242169 Finset

/-- The full prime-power contribution of primes at most `2*n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 64 < n →
    let F := franel n
    (∏ p ∈ F.primeFactors.filter (fun p => p ≤ 2 * n), p ^ F.factorization p) ≤ 2 ^ n

/-- The full contribution of large primes dividing an earlier Franel number. -/
def H2 : Prop :=
  ∀ n : ℕ, 64 < n →
    let F := franel n
    (∏ p ∈ F.primeFactors.filter (fun p => 2 * n < p ∧ p ∣ ∏ j ∈ range n, franel j),
      p ^ F.factorization p) ≤ 2 ^ n

theorem new_factor_of_mass_bounds {F B L : ℕ} (hsize : L * L < F)
    (P : ℕ → Prop) [DecidablePred P]
    (hsmall : (∏ p ∈ F.primeFactors.filter (fun p => p ≤ B), p ^ F.factorization p) ≤ L)
    (hold : (∏ p ∈ F.primeFactors.filter (fun p => B < p ∧ P p), p ^ F.factorization p) ≤ L) :
    ∃ p, p.Prime ∧ B < p ∧ p ∣ F ∧ ¬ P p := by
  by_contra! h
  have same : F.primeFactors.filter (fun p => B < p ∧ P p) =
      F.primeFactors.filter (fun p => ¬ p ≤ B) := by
    ext p
    simp only [mem_filter, not_le]
    constructor
    · rintro ⟨hp, hbig, _⟩
      exact ⟨hp, hbig⟩
    · rintro ⟨hp, hbig⟩
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨hp, hbig, h p hprime hbig hdvd⟩
  rw [same] at hold
  have hf := Nat.mul_le_mul hsmall hold
  rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization (by omega : F ≠ 0)] at hf
  omega

theorem franel_central_lower (n : ℕ) : 8 ^ n ≤ (n + 1) ^ 3 * franel n := by
  have avg : 2 ^ n ≤ (n + 1) * (n.choose (n/2)) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _i ∈ range (n+1), n.choose (n/2) := Finset.sum_le_sum fun i _ => Nat.choose_le_middle i n
      _ = _ := by simp
  have central : n.choose (n/2) ^ 3 ≤ franel n :=
    Finset.single_le_sum (f := fun i => n.choose i ^ 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : n/2 < n+1))
  calc
    (8 : ℕ)^n = (2^n)^3 := by rw [← pow_mul, Nat.mul_comm n 3, pow_mul]; norm_num
    _ ≤ ((n + 1) * n.choose (n/2))^3 := Nat.pow_le_pow_left avg 3
    _ ≤ (n + 1)^3 * franel n := by rw [mul_pow]; exact Nat.mul_le_mul_left _ central

theorem franel_growth_four {n : ℕ} (hn : 16 ≤ n) : 4^n < franel n := by
  have poly (j : ℕ) (hj : 16 ≤ j) : (j + 1)^3 < 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
      calc
        (16 + t + 1 + 1)^3 ≤ 2 * (16 + t + 1)^3 := by nlinarith [Nat.zero_le (t^3), Nat.zero_le (t^2)]
        _ < 2^(16+t) * 2 := by omega
  have h8 : (8 : ℕ)^n = 2^n * 4^n := (Nat.mul_pow 2 4 n)
  have big := franel_central_lower n
  rw [h8] at big
  by_contra! hsmall
  have hlow := Nat.mul_le_mul_left ((n + 1)^3) hsmall
  have hbad := Nat.mul_lt_mul_of_pos_right (poly n hn) (show 0 < 4^n by positivity)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem franel_small_continuant {n : ℕ} (hn : 1 < n) (hs : n ≤ 64) (c : ℕ → ℕ)
    (h0 : c 0 = 0) (h1 : c 1 = 1)
    (hrec : ∀ d, d + 2 ≤ n → c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d) :
    ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p ∣ (∑ k ∈ range (n+1), (n.choose k)^3) ∧
      ¬ p ∣ ∏ d ∈ Ico 2 n, c d := by
  let scan (m : ℕ) : ℕ → ℕ × ℕ := Nat.rec (0, 1) fun d s =>
    (s.2, (7 * (m - (d + 2)) ^ 2 + 21 * (m - (d + 2)) + 16) * s.2 + 8 * (m-d)^4 * s.1)
  let C (m d : ℕ) := (scan m d).1
  have hC (d : ℕ) (hd : d ≤ n) : c d = C n d := by
    induction d using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more d ih ih' =>
      rw [hrec d hd, ih (by omega), ih' (by omega)]
  have hprod : (∏ d ∈ Ico 2 n, c d) = ∏ d ∈ Ico 2 n, C n d :=
    prod_congr rfl fun d hd => hC d (mem_Ico.mp hd).2.le
  let F (m : ℕ) := ∑ k ∈ range (m+1), (Nat.fast_choose m k)^3
  let B (m : ℕ) := (2*m).factorial * ∏ d ∈ Ico 2 m, C m d
  let survivor (m : ℕ) := F m / (F m).gcd (B m)
  let test (m : ℕ) := let a := survivor m; decide (1 < a ∧ a ∣ F m ∧ a.Coprime (B m))
  have cert : (List.range 65).all (fun m => decide (m < 2) || test m) = true := by
    dsimp only [test,survivor,F,B,C,scan]
    decide +kernel
  have hm : n ∈ List.range 65 := List.mem_range.mpr (by omega)
  have wt := List.all_eq_true.mp cert n hm
  simp only [show ¬ n < 2 by omega, decide_false, Bool.false_or] at wt
  let a := survivor n
  have good : 1 < a ∧ a ∣ F n ∧ a.Coprime (B n) := of_decide_eq_true wt
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : a ≠ 1)
  have hpa : p ∣ a := Nat.minFac_dvd a
  have hcop := good.2.2.coprime_dvd_left hpa
  change p.Coprime ((2*n).factorial * ∏ d ∈ Ico 2 n, C n d) at hcop
  rcases Nat.coprime_mul_iff_right.mp hcop with ⟨hl,hr⟩
  refine ⟨p,hp,?_,?_,?_⟩
  · have := hp.coprime_iff_not_dvd.mp hl
    by_contra! hle
    exact this (hp.dvd_factorial.mpr hle)
  · simpa only [F, Nat.choose_eq_fast_choose] using hpa.trans good.2.1
  · rw [hprod]
    exact hp.coprime_iff_not_dvd.mp hr

-- Telescoping certificate and recurrence adapted from the accepted H1 proof by @julianibarz.
private lemma c1 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma c0 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [c1 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma cs (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
  induction e with
  | zero => unfold franel; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
    (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3
  have term (k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    dsimp only [H]
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    dsimp only [Pc]
    push_cast
    field_simp
    ring
  have htel := Finset.sum_range_sub (H n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
      + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => term k (by simp at hk; omega))
  have h0 : H n 0 = 0 := by simp [H, Pc]
  have h3 : H n (n + 3) = 0 := by simp [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith

theorem franel_recurrence : OMA.R_oeis_a242169_R1.H1 := by
  intro n
  exact_mod_cast frec n

-- Backwards transport adapted from @julianibarz, reductions/oeis-a242169.R1.lean.
private lemma cast_ne_zero {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hap) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp hz))

private lemma eight_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : (8 : ZMod p) ≠ 0 := by
  rw [show (8 : ZMod p) = 2 ^ 3 by ring]
  exact pow_ne_zero _ (cast_ne_zero (a := 2) (by omega) hp2)

private lemma franel_zero : franel 0 = 1 := by norm_num [franel]
private lemma franel_one : franel 1 = 2 := by norm_num [franel, Finset.sum_range_succ]

private lemma recurrence_mod (h : OMA.R_oeis_a242169_R1.H1) (p j : ℕ) :
    ((j + 2 : ℕ) : ZMod p) ^ 2 * (franel (j + 2) : ZMod p) =
      ((7 * j ^ 2 + 21 * j + 16 : ℕ) : ZMod p) * (franel (j + 1) : ZMod p) +
        8 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (franel j : ZMod p) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) (h j)
  push_cast at hcast ⊢
  exact hcast

/-- Below a prime greater than two, two adjacent Franel values cannot both vanish. -/
private lemma prev_ne_zero (h : OMA.R_oeis_a242169_R1.H1) {p j : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hj : j + 1 < p) (hs : (franel (j + 1) : ZMod p) = 0) :
    (franel j : ZMod p) ≠ 0 := by
  induction j with
  | zero => simp [franel_zero]
  | succ j ih =>
    intro hz
    have hstep := recurrence_mod h p j
    have hn := cast_ne_zero (p := p) (a := j + 1) (by omega) (by omega)
    have hprod : 8 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (franel j : ZMod p) = 0 := by
      simpa [Nat.succ_eq_add_one, add_assoc, hs, hz] using hstep.symm
    have hjz := (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (eight_ne_zero hp2) (pow_ne_zero _ hn))
    exact ih (by omega) hz hjz

/-- For large prime factors of the endpoint, the backward continuants
detect exactly the zero terms in the interval. -/
private lemma continuant_dvd_iff (h : OMA.R_oeis_a242169_R1.H1) {n p : ℕ} (hp : p.Prime)
    (hn : 1 < n) (hpbig : 2 * n < p) (hpn : p ∣ franel n) (c : ℕ → ℕ)
    (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cs : ∀ d, d + 2 ≤ n → c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d)
    (r : ℕ) (hr : r ≤ n) : p ∣ c r ↔ p ∣ franel (n - r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let scale : ℕ → ZMod p :=
    Nat.rec 1 fun d s => (-8) * ((n - d : ℕ) : ZMod p) ^ 2 * s
  have scale_succ (d : ℕ) :
      scale (d + 1) = (-8) * ((n - d : ℕ) : ZMod p) ^ 2 * scale d := rfl
  have scale_ne_zero (d : ℕ) (hd : d ≤ n) : scale d ≠ 0 := by
    induction d with
    | zero => exact one_ne_zero
    | succ d ih =>
      rw [scale_succ]
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (eight_ne_zero (by omega)))
          (pow_ne_zero _ (cast_ne_zero (by omega) (by omega))))
        (ih (by omega))
  have hz : (franel n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
  have hprev : (franel (n - 1) : ZMod p) ≠ 0 :=
    prev_ne_zero h (by omega) (by omega) (by simpa [show n - 1 + 1 = n by omega] using hz)
  let base := scale 1 * (franel (n - 1) : ZMod p)
  have formula (d : ℕ) (hd : d ≤ n) :
      (c d : ZMod p) * base = scale d * (franel (n - d) : ZMod p) := by
    induction d using Nat.twoStepInduction with
    | zero => simp [c0, hz]
    | one => simp [c1, base]
    | more d ih ih1 =>
      let j := n - (d + 2)
      have hj1 : n - (d + 1) = j + 1 := by dsimp [j]; omega
      have hj2 : n - d = j + 2 := by dsimp [j]; omega
      have h0 := ih (by omega)
      have h1 := ih1 (by omega)
      rw [hj2] at h0
      rw [hj1] at h1
      have hscale1 := scale_succ d
      rw [hj2] at hscale1
      have hscale2 := scale_succ (d + 1)
      rw [hj1] at hscale2
      change (c (d + 2) : ZMod p) * base =
        scale (d + 2) * (franel j : ZMod p)
      rw [cs d hd, show n - (d + 2) = j from rfl, hj2, hscale2]
      have hrec := recurrence_mod h p j
      push_cast at hscale1 hrec ⊢
      rw [hscale1] at h1 ⊢
      linear_combination
        (7 * (j : ZMod p) ^ 2 + 21 * j + 16) * h1 +
        (8 * ((j : ZMod p) + 2) ^ 4) * h0 +
        (8 * ((j : ZMod p) + 2) ^ 2 * scale d) * hrec
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hformula := formula r hr
  have hb : base ≠ 0 := mul_ne_zero (scale_ne_zero 1 (by omega)) hprev
  constructor
  · intro hc
    rw [hc, zero_mul] at hformula
    exact (mul_eq_zero.mp hformula.symm).resolve_left (scale_ne_zero r hr)
  · intro hf
    rw [hf, mul_zero] at hformula
    exact (mul_eq_zero.mp hformula).resolve_right hb


theorem continuant_product_iff {n p : ℕ} (hp : p.Prime) (hn : 1 < n) (hpbig : 2 * n < p)
    (hpn : p ∣ franel n) (c : ℕ → ℕ) (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cs : ∀ d, d + 2 ≤ n → c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d) :
    (¬ p ∣ ∏ d ∈ Finset.Ico 2 n, c d) ↔ ∀ k < n, ¬ p ∣ franel k := by
  have atIdx := continuant_dvd_iff franel_recurrence hp hn hpbig hpn c c0 c1 cs
  constructor
  · intro havoid k hk hkd
    by_cases hz : k = 0
    · exact hp.not_dvd_one (by simpa only [hz, franel_zero] using hkd)
    have hc : p ∣ c (n-k) := (atIdx (n-k) (by omega)).mpr (by simpa [show n-(n-k)=k by omega] using hkd)
    by_cases ha : n-k = 1
    · exact hp.not_dvd_one (by simpa only [ha, c1] using hc)
    exact havoid (hc.trans (Finset.dvd_prod_of_mem c (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
  · intro hold hprod
    obtain ⟨d,hd,hdiv⟩ := (hp.prime.dvd_finsetProd_iff c).mp hprod
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hd
    exact hold (n-d) (by omega) ((atIdx d hhi.le).mp hdiv)

theorem main : H1 → H2 → OMA.R_oeis_a242169_R1.H3 := by
  intro smallFactors recurringFactors n c hn c0 c1 cs _
  by_cases small : n ≤ 64
  · exact franel_small_continuant hn small c c0 c1 cs
  have large : 64 < n := by omega
  have size : 2^n * 2^n < franel n := by
    rw [← mul_pow]
    exact franel_growth_four (by omega)
  obtain ⟨p, hp, hbig, hdiv, fresh⟩ := new_factor_of_mass_bounds size
    (fun p => p ∣ ∏ j ∈ range n, franel j) (smallFactors n large) (recurringFactors n large)
  refine ⟨p, hp, hbig, hdiv, (continuant_product_iff hp hn hbig hdiv c c0 c1 cs).mpr ?_⟩
  intro j hj hhit
  exact fresh (hhit.trans (Finset.dvd_prod_of_mem franel (Finset.mem_range.mpr hj)))

end OMA.R_oeis_a242169_R1_H3_R1
