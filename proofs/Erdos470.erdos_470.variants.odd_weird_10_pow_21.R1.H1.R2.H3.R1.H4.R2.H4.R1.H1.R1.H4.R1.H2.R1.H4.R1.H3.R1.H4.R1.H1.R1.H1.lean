import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R1
-- Credit: @para1lel

/-!
For n = 9·5^e·m with seven distinct prime divisors of m, the six exceptional
excesses force either a witness 13 or 31 or a contradiction. This does not
require the hypothesis about deficient proper divisors.

Use w = twice a prime-power prefix and a = its divisor sum. If t is the
remaining cofactor and y = σ(t), then ay = wt+x with 0 < x ≤ 31. In
particular gcd(w,a) divides x. A negative Euclidean remainder r ≡ −ba
modulo w makes ry+bx a positive multiple of w. Its upper bound
r⌊(2·10²¹+31)/a⌋ + 31b cuts off entire branches of the prime search.
The five computations below use the same bounds and distribute the
prefixes by a residue after the third prime larger than 5.
-/

namespace OddWeirdNine
open ArithmeticFunction Finset

private lemma sigma_bound {q : ℕ} (hp : q.Prime) (e : ℕ) :
    sigma 1 (q ^ e) * (q - 1) + 1 = q ^ e * q := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [Nat.sub_add_cancel hp.pos]
  | succ e ih =>
    rw [sum_range_succ, add_mul, add_assoc, add_comm (_ * (q - 1)) 1, ← add_assoc,
      ih, ← pow_succ, ← mul_one (q ^ (e + 1)), mul_assoc, one_mul, ← mul_add,
      show 1 + (q - 1) = q by have := hp.pos; omega, mul_one]

private lemma sigma_prime {q : ℕ} (hq : q.Prime) : sigma 1 (q ^ 1) = q + 1 := by
  rw [sigma_one_apply_prime_pow hq]
  simp [sum_range_succ, add_comm]

private lemma sigma_next {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sigma 1 (q ^ (e + 1)) = sigma 1 (q ^ e) * q + 1 := by
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
    sum_range_succ', sum_mul, pow_zero]
  simp only [pow_succ]

private lemma sigma_tail {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sigma 1 (q ^ (e + 1)) = sigma 1 (q ^ e) + q ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq, sum_range_succ]

/-- Consecutive signed remainders. The first has negative sign, the second
positive. Test only the negative residues, whose associated expression is
strictly positive. -/
private def small (w Y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | j+1, u, v, d, c =>
    let r := u % v
    let b := d + u / v * c
    if 31 * b ≥ w then false else
    if b > 0 ∧ r * Y + b * 31 < w then true else
    small w Y j r (v % r) b (c + v / r * b)

private def reject (w a : ℕ) : Bool :=
  decide (8 * 10 ^ 21 ≤ w * a) && small w ((2 * 10 ^ 21 + 31) / a) 28 w a 0 1

private def skip : ℕ → ℕ → ℕ
  | 0, p => p
  | j + 1, p => if Nat.gcd p 210 = 1 ∧ (p ≤ 47 ∨ Nat.gcd p 2928046583754721 = 1) then p else skip j (p + 1)

private def powers (next : ℕ → ℕ → Bool) (p tail a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, w, _ => decide (2 * 10 ^ 21 ≤ w * tail)
  | k + 1, w, b =>
    if 2 * 10 ^ 21 ≤ w * tail then true else
    let g := Nat.gcd w b
    (154 % g != 0 || reject w b || next w b) && powers next p tail a k (w * p) (b * p + a)

private def rule (p k w a : ℕ) : Bool :=
  decide (2 * 10 ^ 21 ≤ w * p ^ k ∨ a * p ^ k ≤ w * (p - 1) ^ k)

/-- Balance by the product after the first three primes larger than 5. -/
private def block (w : ℕ) : ℕ := w / (450 * 11) % 5

private def scan (i : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, k, w, a => rule p k w a
  | j + 1, p, k, w, a =>
    if k = 4 ∧ block w ≠ i then true else
    if rule p k w a then true else
    if w ≤ a ∧ 31 < a then true else
    if k ≤ 2 then false else
    if p ≤ a / (w - a) ∧ 31 < a then scan i j (skip 24 (a / (w - a) + 1)) k w a else
    let q := skip 24 (p + 1)
    powers (scan i j q (k - 1)) p (p ^ (k - 1)) a 16 (w * p) (a * (p + 1)) &&
      scan i j q k w a

private def run (i : ℕ) : Bool :=
  powers (scan i 420 11 7) 5 (11 ^ 7) 13 20 90 78

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked0 : run 0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked1 : run 1 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked2 : run 2 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked3 : run 3 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked4 : run 4 = true := by decide +kernel

private lemma checked : ∀ i < 5, run i = true := by
  intro i hi
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4

private def gaps : List ℕ := [2,7,11,22,31]

/-- A negative Euclidean remainder r has w ∣ r·y+b·x, where y is
the remaining divisor sum. If 0 < b and r·Y+31b < w, this is impossible. -/
private lemma small_sound {w Y x y : ℕ} (hx : 0 < x) (hx' : x ≤ 31) (hy : y ≤ Y)
    {j u v d c : ℕ} (hu : u*y + d*x ≡ 0 [MOD w]) (hv : v*y ≡ c*x [MOD w]) :
    small w Y j u v d c ≠ true := by
  induction j generalizing u v d c with
  | zero => simp [small]
  | succ j ih =>
    let r := u % v
    let b := d + u / v * c
    have er : r + v * (u / v) = u := Nat.mod_add_div _ _
    have hr : r*y + b*x ≡ 0 [MOD w] := by
      calc
        _ = r*y + d*x + (u/v)*(c*x) := by unfold b; ring
        _ ≡ r*y + d*x + (u/v)*(v*y) [MOD w] := (hv.symm.mul_left _).add_left _
        _ = (r + v * (u/v))*y + d*x := by ring
        _ = u*y + d*x := by rw [er]
        _ ≡ 0 [MOD w] := hu
    intro h
    rw [small] at h
    by_cases hstop : 31 * b ≥ w
    · rw [if_pos hstop] at h; contradiction
    rw [if_neg hstop] at h
    by_cases hcut : b > 0 ∧ r * Y + b * 31 < w
    · have hd : w ∣ r*y + b*x := Nat.modEq_zero_iff_dvd.mp hr
      have hl := Nat.le_of_dvd (Nat.add_pos_right (r*y) (Nat.mul_pos hcut.1 hx)) hd
      exact hcut.2.not_ge (hl.trans (Nat.add_le_add (Nat.mul_le_mul_left r hy)
        (Nat.mul_le_mul_left b hx')))
    rw [if_neg hcut] at h
    have hs : v%r*y ≡ (c + v/r*b)*x [MOD w] := by
      calc
        _ = v%r*y + (v/r)*0 := by simp
        _ ≡ v%r*y + (v/r)*(r*y+b*x) [MOD w] := (hr.symm.mul_left _).add_left _
        _ = (v%r + r * (v/r))*y + (v/r)*(b*x) := by ring
        _ = v*y + (v/r)*(b*x) := by rw [Nat.mod_add_div]
        _ ≡ c*x + (v/r)*(b*x) [MOD w] := hv.add_right _
        _ = (c + v/r*b)*x := by ring
    exact ih hr hs h

private lemma powers_sound {next : ℕ → ℕ → Bool} {p w a t e : ℕ} (hp : p.Prime)
    (hb : w * p^e * t < 2 * 10^21)
    (hg : Nat.gcd (w * p^e) (a * sigma 1 (p^e)) ∣ 154)
    (hr : reject (w * p^e) (a * sigma 1 (p^e)) ≠ true) (k j : ℕ) (hj : j ≤ e)
    (hc : powers next p t a k (w * p^j) (a * sigma 1 (p^j)) = true) :
    next (w * p^e) (a * sigma 1 (p^e)) = true := by
  induction k generalizing j with
  | zero =>
    have := Nat.mul_le_mul_right t (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hj))
    rw [powers, decide_eq_true_eq] at hc
    omega
  | succ k ih =>
    have hs := Nat.mul_le_mul_right t (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hj))
    rw [powers, if_neg (hs.trans_lt hb).not_ge, Bool.and_eq_true] at hc
    rcases hj.eq_or_lt with h | h
    · subst j
      simp only [Bool.or_eq_true, bne_iff_ne] at hc
      apply hc.1.resolve_left
      exact fun h => (h.resolve_right hr) (Nat.mod_eq_zero_of_dvd hg)
    apply ih (j + 1) h
    rw [sigma_next hp, pow_succ, mul_add a, mul_one, ← mul_assoc, ← mul_assoc]
    exact hc.2

private lemma skip_bounds {p q : ℕ} (hp : 11 ≤ p) (hq : Nat.Prime q) (hle : p ≤ q)
    (j : ℕ) : p ≤ skip j p ∧ skip j p ≤ q := by
  induction j generalizing p with
  | zero => exact ⟨le_rfl, hle⟩
  | succ j ih =>
    rw [skip]
    split
    · exact ⟨le_rfl, hle⟩
    rename_i h
    have hpq : p ≠ q := by
      rintro rfl
      apply h
      constructor
      · apply (hq.coprime_iff_not_dvd.mpr ?_).gcd_eq_one
        rw [show 210 = 2 * 3 * 5 * 7 by decide]
        simp only [hq.dvd_mul]
        have hn : ∀ i : ℕ, 0 < i → i < 11 → ¬ p ∣ i := by
          intro i hi hi' hd
          exact (Nat.le_of_dvd hi hd).not_gt (by omega)
        simp [hn 2, hn 3, hn 5, hn 7]
      by_cases h47 : p ≤ 47
      · exact Or.inl h47
      right
      apply (hq.coprime_iff_not_dvd.mpr ?_).gcd_eq_one
      rw [show 2928046583754721 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 by decide]
      simp only [hq.dvd_mul]
      have hn : ∀ i : ℕ, 0 < i → i ≤ 47 → ¬ p ∣ i := by
        intro i hi hi' hd
        exact (Nat.le_of_dvd hi hd).not_gt (by omega)
      simp [hn 11, hn 13, hn 17, hn 19, hn 23, hn 29, hn 31, hn 37, hn 41, hn 43, hn 47]
    obtain ⟨h1,h2⟩ := ih (p := p + 1) (by omega) (by omega)
    exact ⟨by omega,h2⟩

variable {n p k w a x : ℕ} {T : Finset ℕ}

private structure State (n : ℕ) (T : Finset ℕ) (w a x : ℕ) : Prop where
  prime : ∀ q ∈ T, Nat.Prime q
  pos : ∀ q ∈ T, 0 < n.factorization q
  size : w * (∏ q ∈ T, q ^ n.factorization q) < 2 * 10 ^ 21
  allowed : ∀ d, d ∣ w * (∏ q ∈ T, q ^ n.factorization q) → d ∣ x → d ∣ 154
  exactSum : a * (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) =
    w * (∏ q ∈ T, q ^ n.factorization q) + x

private lemma State.cost (S : State n T w a x) (hl : ∀ q ∈ T, p ≤ q) :
    w * p ^ T.card < 2 * 10 ^ 21 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) S.size
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq =>
    (hl q hq).trans (Nat.le_self_pow (S.pos q hq).ne' q)

private lemma State.euler (S : State n T w a x) (hx : 0 < x) :
    w * (∏ q ∈ T, (q - 1)) < a * (∏ q ∈ T, q) := by
  have hp : 0 < ∏ q ∈ T, (q - 1) := prod_pos fun q hq =>
    Nat.sub_pos_of_lt (S.prime q hq).one_lt
  have h : (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) * (∏ q ∈ T, (q - 1)) ≤
      (∏ q ∈ T, q ^ n.factorization q) * (∏ q ∈ T, q) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := sigma_bound (S.prime q hq) (n.factorization q)
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ T, q ^ n.factorization q)
  calc
    _ = (w * (∏ q ∈ T, q ^ n.factorization q)) * (∏ q ∈ T, (q - 1)) := by ac_rfl
    _ < (a * (∏ q ∈ T, sigma 1 (q ^ n.factorization q))) * (∏ q ∈ T, (q - 1)) := by
      rw [S.exactSum]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hx) hp
    _ ≤ a * ((∏ q ∈ T, q ^ n.factorization q) * (∏ q ∈ T, q)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private lemma envelope (hp : 2 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (he : w * (∏ q ∈ T, (q - 1)) < a * (∏ q ∈ T, q)) :
    w * (p - 1) ^ T.card < a * p ^ T.card := by
  have h : (∏ q ∈ T, q) * (p - 1) ^ T.card ≤ (∏ q ∈ T, (q - 1)) * p ^ T.card := by
    rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := hl q hq
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]; omega
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ T, (q - 1))
  calc
    _ = w * (∏ q ∈ T, (q - 1)) * (p - 1) ^ T.card := by ac_rfl
    _ < a * (∏ q ∈ T, q) * (p - 1) ^ T.card :=
      Nat.mul_lt_mul_of_pos_right he (pow_pos (by omega) _)
    _ ≤ a * ((∏ q ∈ T, (q - 1)) * p ^ T.card) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private lemma State.peel (S : State n T w a x) (h : p ∈ T) :
    State n (T.erase p) (w * p ^ n.factorization p) (a * sigma 1 (p ^ n.factorization p)) x := by
  refine ⟨fun q hq => S.prime q (mem_of_mem_erase hq), fun q hq => S.pos q (mem_of_mem_erase hq), ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_prod_erase _ (fun q => q ^ n.factorization q) h]; exact S.size
  · rw [mul_assoc, mul_prod_erase _ (fun q => q ^ n.factorization q) h]; exact S.allowed
  rw [mul_assoc a, mul_assoc w, mul_prod_erase _ (fun q => q ^ n.factorization q) h,
    mul_prod_erase _ (fun q => sigma 1 (q ^ n.factorization q)) h]
  exact S.exactSum

private lemma State.common (S : State n T w a x) : Nat.gcd w a ∣ x := by
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left w a)
    (∏ q ∈ T, q ^ n.factorization q))).mpr
  rw [← S.exactSum]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

private lemma raise_min (hl : ∀ q ∈ T, p ≤ q) (h : p ∉ T) : ∀ q ∈ T, p + 1 ≤ q :=
  fun q hq => Nat.succ_le_of_lt (lt_of_le_of_ne (hl q hq) (fun e => h (e.symm ▸ hq)))

private lemma State.deficient (S : State n T w a x) (ht : 0 < T.card) (ha : x < a) : a < w := by
  by_contra! h
  obtain ⟨p,hp⟩ := card_pos.mp ht
  have hl : (∏ q ∈ T, q ^ n.factorization q) < (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) := by
    have hq : ∀ q ∈ T, q ^ n.factorization q < sigma 1 (q ^ n.factorization q) := by
      intro q hq
      rw [sigma_one_apply_prime_pow (S.prime q hq), sum_range_succ]
      have h1 : 0 < ∑ i ∈ range (n.factorization q), q ^ i := by
        exact sum_pos (fun i _ => pow_pos (S.prime q hq).pos _) (nonempty_range_iff.mpr (S.pos q hq).ne')
      omega
    exact prod_lt_prod (fun q hq' => pow_pos (S.prime q hq').pos _) (fun q hq' => (hq q hq').le)
      ⟨p,hp,hq p hp⟩
  have hh := Nat.mul_le_mul_left a hl
  rw [Nat.mul_succ, S.exactSum] at hh
  have := Nat.mul_le_mul_right (∏ q ∈ T, q ^ n.factorization q) h
  omega

private lemma State.next_prime (S : State n T w a x) (ht : 1 < T.card) (ha : x < a)
    {q : ℕ} (hq : q ∈ T) : a / (w - a) < q := by
  have hwa := S.deficient (by omega) ha
  have hpos := S.pos q hq
  have hp := (S.prime q hq).pos
  have hs := S.peel hq
  have hh : 0 < (T.erase q).card := by rw [card_erase_of_mem hq]; omega
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have h1 : q ^ e ≤ sigma 1 (q ^ e) := by
    rw [sigma_one_apply_prime_pow (S.prime q hq), sum_range_succ]
    exact Nat.le_add_left _ _
  have hs' : a * sigma 1 (q ^ n.factorization q) < w * q ^ n.factorization q := by
    apply hs.deficient hh
    refine ha.trans_le (Nat.le_mul_of_pos_right _ ?_)
    rw [he, sigma_next (S.prime q hq)]
    omega
  rw [he, sigma_tail (S.prime q hq) e, mul_add, pow_succ', ← mul_assoc, ← mul_assoc] at hs'
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w - a)).mpr
  rw [mul_comm q, Nat.sub_mul]
  have h2 := Nat.mul_le_mul_left a h1
  have h3 : (a * q + a) * q ^ e < w * q * q ^ e := by rw [add_mul]; omega
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  omega

/-- At the last pair, if the size bound excludes cubes of the smaller
prime, both exponents are one. The new deficiency must divide b-x. -/
private lemma State.good (S : State n T w a x) : Nat.gcd w a ∣ 154 :=
  S.allowed _ (dvd_mul_of_dvd_left (Nat.gcd_dvd_left w a) _) S.common

private lemma State.pass (S : State n T w a x) (hx : x ∈ gaps) : reject w a ≠ true := by
  have vb : ∀ t ∈ gaps, 0 < t ∧ t ≤ 31 := by decide
  obtain ⟨hx1,hx2⟩ := vb x hx
  intro h
  rw [reject, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [S.exactSum]; omega : 0 < a *
    (∏ q ∈ T, sigma 1 (q ^ n.factorization q)))
  let y := ∏ q ∈ T, sigma 1 (q ^ n.factorization q)
  have hy : y ≤ (2*10^21 + 31)/a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    unfold y
    rw [mul_comm, S.exactSum]
    exact Nat.add_le_add S.size.le hx2
  refine small_sound hx1 hx2 hy ?_ ?_ h.2
  · simp [Nat.ModEq]
  · unfold y
    rw [S.exactSum]
    simp [Nat.ModEq]

private noncomputable def owner (n : ℕ) : ℕ → Finset ℕ → ℕ → ℕ
  | 0, _, w => block w
  | j+1, T, w => if h : T.Nonempty then
      let q := T.min' h
      owner n j (T.erase q) (w * q ^ n.factorization q)
    else 0

private lemma owner_lt (n j : ℕ) : ∀ T w, owner n j T w < 5 := by
  induction j with
  | zero => exact fun _ _ => Nat.mod_lt _ (by decide)
  | succ j ih =>
    intro T w
    rw [owner]
    split
    · exact ih _ _
    · decide

private lemma scan_sound {j i : ℕ} (hc : scan i j p k w a = true) (S : State n T w a x)
    (hk : T.card = k) (hk' : 0 < k) (hp : 11 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (hx : x ∈ gaps) (hi : 4 ≤ T.card → owner n (T.card - 4) T w = i) : False := by
  have vb : ∀ v ∈ gaps, 0 < v ∧ v ≤ 31 := by decide
  obtain ⟨xpos,xle⟩ := vb x hx
  induction j generalizing T p k w a with
  | zero =>
    subst k
    rw [scan, rule, decide_eq_true_eq] at hc
    exact hc.elim (S.cost hl).not_ge (envelope (by omega) hl (S.euler (by omega))).not_ge
  | succ j ih =>
    subst k
    have hh : ¬ (T.card = 4 ∧ block w ≠ i) := by
      rintro ⟨h4,hb⟩
      have h := hi h4.ge
      rw [h4] at h
      exact hb h
    rw [scan, if_neg hh] at hc
    have hr : rule p T.card w a ≠ true := by
      rw [ne_eq, rule, decide_eq_true_eq]
      exact fun h => h.elim (S.cost hl).not_ge (envelope (by omega) hl (S.euler (by omega))).not_ge
    have hd : ¬ (w ≤ a ∧ 31 < a) := fun h => (S.deficient hk' (by omega)).not_ge h.1
    rw [if_neg hr, if_neg hd] at hc
    by_cases ht : T.card ≤ 2
    · rw [if_pos ht] at hc; contradiction
    rw [if_neg ht] at hc
    by_cases hj : p ≤ a / (w - a) ∧ 31 < a
    · rw [if_pos hj] at hc
      have hj' : ∀ q ∈ T, a / (w - a) + 1 ≤ q :=
        fun q hq => S.next_prime (by omega) (by omega) hq
      obtain ⟨q,hq⟩ := card_pos.mp hk'
      have hh' := skip_bounds (by omega) (S.prime q hq) (hj' q hq) 24
      exact ih hc S rfl hk' (by omega)
        (fun r hr => (skip_bounds (by omega) (S.prime r hr) (hj' r hr) 24).2) hi
    rw [if_neg hj] at hc
    rw [Bool.and_eq_true] at hc
    have skips : ∀ q ∈ T, p + 1 ≤ q → 11 ≤ skip 24 (p+1) ∧ skip 24 (p+1) ≤ q := by
      intro q hq hle
      obtain ⟨h1,h2⟩ := skip_bounds (by omega) (S.prime q hq) hle 24
      exact ⟨by omega,h2⟩
    have hslo : 11 ≤ skip 24 (p+1) := by
      obtain ⟨q,hq⟩ := card_pos.mp hk'
      by_cases h : p ∈ T
      · have hn' : (T.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem h]; omega
        obtain ⟨r,hr⟩ := hn'
        obtain ⟨hrp,hr⟩ := mem_erase.mp hr
        exact (skips r hr (by have := hl r hr; omega)).1
      exact (skips q hq (raise_min hl h q hq)).1
    by_cases h : p ∈ T
    · have hpow := hc.1
      have hs := S.peel h
      have hle : ∀ q ∈ T.erase p, p ≤ q := fun q hq => hl q (mem_of_mem_erase hq)
      have hb := hs.cost hle
      rw [card_erase_of_mem h] at hb
      refine ih (powers_sound (S.prime p h) hb hs.good (hs.pass hx) 16 1 (S.pos p h) ?_) hs
        (card_erase_of_mem h) (by omega) hslo (fun q hq => (skips q (mem_of_mem_erase hq)
          (raise_min hle (notMem_erase _ _) q hq)).2) ?_
      · rw [sigma_prime (S.prime p h), pow_one]
        exact hpow
      intro h4
      rw [card_erase_of_mem h] at h4 ⊢
      have hh' := hi (by omega)
      rw [show T.card - 4 = T.card - 1 - 4 + 1 by omega, owner, dif_pos ⟨p,h⟩] at hh'
      have heq : T.min' ⟨p,h⟩ = p := le_antisymm (min'_le _ _ h) (hl _ (min'_mem _ _))
      simpa only [heq] using hh'
    exact ih hc.2 S rfl hk' hslo (fun q hq => (skips q hq (raise_min hl h q hq)).2) hi

private structure Support (n : ℕ) (T : Finset ℕ) (e : ℕ) : Prop where
  size : n < 10 ^ 21
  abundant : 2 * n < sigma 1 n
  card : T.card = 7
  elow : 1 ≤ e
  prime : ∀ q ∈ T, Nat.Prime q
  lo : ∀ q ∈ T, 11 ≤ q
  pos : ∀ q ∈ T, 0 < n.factorization q
  parts : n = 9 * 5 ^ e * ∏ q ∈ T, q ^ n.factorization q
  sigma_parts : sigma 1 n = 13 * sigma 1 (5 ^ e) * ∏ q ∈ T, sigma 1 (q ^ n.factorization q)

variable {e : ℕ}

private lemma get_support (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (h3v : n.factorization 3 = 2) :
    Support n ((n.primeFactors.erase 3).erase 5) (n.factorization 5) := by
  have hn0 := ho.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3' := Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have h5' : 5 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩⟩
  refine ⟨hn, ?_, ?_, hp5.factorization_pos_of_dvd hn0 h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  · rw [card_erase_of_mem h5', card_erase_of_mem h3', hc]
  · exact fun q hq => (Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))).1
  · intro q hq
    obtain ⟨hne5, hq⟩ := mem_erase.mp hq
    obtain ⟨hne3, hq⟩ := mem_erase.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hl
    have small : ∀ i : Fin 11, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 := by decide
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 :=
      small ⟨q, hl⟩ hp
    rcases hq' with rfl | rfl | rfl | rfl
    · exact ho.not_two_dvd_nat hd
    · exact hne3 rfl
    · exact hne5 rfl
    · exact h7 hd
  · intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))
    exact hp.factorization_pos_of_dvd hn0 hd
  · have he := Nat.prod_primeFactors_pow_factorization hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v, show (3:ℕ)^2 = 9 by decide, ← mul_assoc] at he
    exact he
  · have he : sigma 1 n = ∏ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q) :=
      isMultiplicative_sigma.multiplicative_factorization _ hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v,
      show sigma 1 (3 ^ 2) = 13 by rw [sigma_next hp3 1, sigma_prime hp3],
      ← mul_assoc] at he
    exact he

private lemma Support.no_gap (H : Support n T e) (cert : ∀ i < 5, run i = true)
    (hg : ∀ d, d ∣ 2 * n → d ∣ sigma 1 n - 2 * n → d ∣ 154) :
    sigma 1 n - 2 * n ∉ gaps := by
  intro hx
  have eq : 18 * 5 ^ e * (∏ q ∈ T, q ^ n.factorization q) = 2 * n := by
    conv_rhs => rw [H.parts]
    rw [show 18 = 2 * 9 by decide]; ac_rfl
  have hT : State n T (18 * 5 ^ e) (13 * sigma 1 (5 ^ e)) (sigma 1 n - 2 * n) := by
    refine ⟨H.prime, H.pos, ?_, ?_, ?_⟩
    · rw [eq]
      exact Nat.mul_lt_mul_of_pos_left H.size (by decide)
    · rw [eq]; exact hg
    rw [eq, ← H.sigma_parts]
    exact (Nat.add_sub_of_le H.abundant.le).symm
  have hc := hT.cost H.lo
  rw [H.card] at hc
  let i := owner n 3 T (18 * 5 ^ e)
  refine scan_sound (j := 420) (i := i) ?_ hT H.card (by decide) (by decide) H.lo hx
    (by rw [H.card]; exact fun _ => rfl)
  refine powers_sound (w := 18) (a := 13) (by decide : Nat.Prime 5) hc hT.good (hT.pass hx) 20 1 H.elow ?_
  rw [sigma_prime (by decide : Nat.Prime 5), pow_one]
  exact cert i (owner_lt _ _ _ _)

private def missing : Finset ℕ := {2, 7, 11, 22, 26, 31}

private lemma cover (cert : ∀ i < 5, run i = true) (H : Support n T e)
    (hx : sigma 1 n - 2 * n ∈ missing) :
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ n ∧ p ≤ sigma 1 n - 2 * n ∧
      sigma 1 n - 2 * n - p ∉ missing := by
  let x := sigma 1 n - 2 * n
  change x ∈ missing at hx
  have hid : 2 * n + x = sigma 1 n := Nat.add_sub_of_le H.abundant.le
  by_cases h26 : x = 26
  · have he : 13 ∣ sigma 1 n := by
      rw [H.sigma_parts]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [← hid, h26] at he
    have hd : 13 ∣ n := by omega
    refine ⟨13, by decide, by decide, hd, ?_, ?_⟩
    · change 13 ≤ x; omega
    · change x - 13 ∉ missing; rw [h26]; decide
  by_cases h31 : x = 31 ∧ 31 ∣ n
  · refine ⟨31, by decide, by decide, h31.2, h31.1.ge, ?_⟩
    change x - 31 ∉ missing; rw [h31.1]; decide
  have hx' : x ∈ gaps := by
    simp only [missing, mem_insert, mem_singleton] at hx
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false]
    exact by omega
  exfalso
  refine H.no_gap cert ?_ hx'
  intro d hd hd'
  change d ∣ x at hd'
  by_cases hx31 : x = 31
  · rw [hx31] at hd'
    rcases (by decide : Nat.Prime 31).eq_one_or_self_of_dvd d hd' with rfl | rfl
    · exact one_dvd _
    exact (h31 ⟨hx31, by omega⟩).elim
  exact hd'.trans ((by decide : ∀ y ∈ gaps, y ≠ 31 → y ∣ 154) x hx' hx31)

end OddWeirdNine

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro n hn ho ha _ h3 hc h5 h7 h3v
  have H := OddWeirdNine.get_support hn ho ha h3 hc h5 h7 h3v
  have h := OddWeirdNine.cover OddWeirdNine.checked H
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    show (∑ i ∈ n.properDivisors, i) + n - 2*n = (∑ i ∈ n.properDivisors, i) - n by omega] at h
  exact h
