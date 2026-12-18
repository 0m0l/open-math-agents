-- Credit: @MBimrose
import OMAReductions.R_oeis_a384955_R1_H1_R1

/-!
# A384955, step `oeis-a384955.R1.H1.R1.H1`: digit-sum reduction

This self-contained file proves `OMA.R_oeis_a384955_R1_H1_R1.H1` from two
explicit digit-list hypotheses `H1` and `H2`:

* `H1` is `DigitSumCore`: for digit lists of sum `S ≥ 54` with `9 ∣ S`, at `t = v₅(N)`
  with `N = S! / ∏ d!`, either `10^t ∤ N` or the decimal digit sum of `N / 10^t`
  is not `S`.
* `H2` is the finite statement `DigitCoreSmall` for `25 ≤ S < 54`.

The file includes the 3-adic constraint `9 ∣ S` for `S ≥ 54` and Kummer's formula at
`p = 5`, together with the automatic positivity of `v₅(N)` for `S ≥ 25`.  There are
no extra assumptions or unproved declarations; `H2` is retained as an explicit finite child Prop.
-/

namespace OMA.R_oeis_a384955_R1_H1_R1_H1_R1

open OMA.S_oeis_a384955

/-- Base-3 digit sum. -/
private def s3 (n : ℕ) : ℕ := (Nat.digits 3 n).sum

lemma s3_small {n : ℕ} (hn : n < 3) : s3 n = n := by
  interval_cases n <;> decide

/-- Shifting by two base-3 digits is additive for the base-3 digit sum. -/
lemma s3_nine_mul_add (q r : ℕ) (hr : r < 9) :
    s3 (9 * q + r) = s3 q + s3 r := by
  by_cases hq : q = 0
  · subst q
    simp [s3]
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  let r0 := r % 3
  let r1 := r / 3
  have hr0 : r0 < 3 := Nat.mod_lt r (by decide)
  have hr1 : r1 < 3 := by
    dsimp [r1]
    exact Nat.div_lt_of_lt_mul (by omega : r < 3 * 3)
  have hr_eq : r = r0 + 3 * r1 := by
    dsimp [r0, r1]
    simpa using (Nat.mod_add_div r 3).symm
  have hs3r : s3 r = r0 + r1 := by
    rcases Nat.eq_zero_or_pos r with hr0eq | hrpos
    · dsimp [r0, r1]
      rw [hr0eq]
      simp [s3]
    · have hxy : r0 ≠ 0 ∨ r1 ≠ 0 := by
        rcases Nat.eq_zero_or_pos r0 with h0 | h0
        · right
          intro h1
          apply hrpos.ne'
          rw [hr_eq, h0, h1]
        · exact Or.inl (Nat.pos_iff_ne_zero.mp h0)
      have hdigits : Nat.digits 3 r = r0 :: Nat.digits 3 r1 := by
        conv_lhs => rw [hr_eq]
        exact Nat.digits_add 3 (by decide) r0 r1 hr0 hxy
      calc
        s3 r = (r0 :: Nat.digits 3 r1).sum := by rw [s3, hdigits]
        _ = r0 + s3 r1 := by simp [s3]
        _ = r0 + r1 := by rw [s3_small hr1]
  have hS : 9 * q + r = r0 + 3 * (r1 + 3 * q) := by
    rw [hr_eq]
    ring
  have hxy1 : r0 ≠ 0 ∨ r1 + 3 * q ≠ 0 := Or.inr (by omega)
  have hxy2 : r1 ≠ 0 ∨ q ≠ 0 := Or.inr hq
  calc
    s3 (9 * q + r)
        = (r0 :: Nat.digits 3 (r1 + 3 * q)).sum := by
          rw [s3, hS, Nat.digits_add 3 (by decide) r0 (r1 + 3 * q) hr0 hxy1]
    _ = (r0 :: r1 :: Nat.digits 3 q).sum := by
          rw [Nat.digits_add 3 (by decide) r1 q hr1 hxy2]
    _ = r0 + r1 + s3 q := by simp [s3]; omega
    _ = s3 q + s3 r := by rw [hs3r]; omega

/-- For `q ≥ 6`, `s₃(q) ≤ q - 4`. This is the small arithmetic input to the
3-adic bound `v₃(a m) ≥ 2` for decimal digit sum at least `54`. -/
lemma s3_le_sub_four : ∀ q : ℕ, 6 ≤ q → s3 q ≤ q - 4 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases h18 : q < 18
    · interval_cases q <;> decide
    · have hq18 : 18 ≤ q := Nat.le_of_not_gt h18
      have hqpos : 0 < q := by omega
      have hdigits := Nat.digits_of_two_le_of_pos (b := 3) (by decide) hqpos
      have hstep : s3 q = q % 3 + s3 (q / 3) := by
        rw [s3, hdigits, List.sum_cons, ← s3]
      have ha : 6 ≤ q / 3 := by omega
      have hlt : q / 3 < q := Nat.div_lt_self (by omega) (by decide)
      have hIH := ih (q / 3) hlt ha
      have hmod : q % 3 ≤ 2 := by
        have := Nat.mod_lt q (by decide : 0 < 3)
        omega
      have hqeq : q = 3 * (q / 3) + q % 3 := by
        simpa using (Nat.div_add_mod q 3).symm
      rw [hstep]
      omega

/-- The excess `9 s₃(d) - d`, nonnegative for all decimal digits `d < 10`. -/
private def exc (d : ℕ) : ℕ := 9 * s3 d - d

lemma exc_add_mod (a b : ℕ) (ha : a < 9) (hb : b < 10) :
    exc ((a + b) % 9) ≤ exc a + exc b := by
  interval_cases a <;> interval_cases b <;> decide

lemma s3_le_mul_nine {d : ℕ} (hd : d < 10) : d ≤ 9 * s3 d := by
  interval_cases d <;> decide

lemma exc_mod_le_sum (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    exc (ds.sum % 9) ≤ (ds.map exc).sum := by
  induction ds with
  | nil => simp [exc, s3]
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have ha : ds.sum % 9 < 9 := Nat.mod_lt _ (by decide)
    have hsup := exc_add_mod (ds.sum % 9) d ha hd
    have hmod : (ds.sum % 9 + d) % 9 = (d + ds.sum) % 9 := by
      omega
    rw [hmod] at hsup
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Key digit lower bound: for a decimal digit list `ds`, writing `S = ds.sum`,
`S / 9 + s₃(S % 9) ≤ Σ_{d ∈ ds} s₃(d)`. -/
lemma exc_sum_add (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    (ds.map exc).sum + ds.sum = 9 * (ds.map s3).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have hle := s3_le_mul_nine hd
    have hterm : exc d + d = 9 * s3 d := by
      dsimp [exc]
      omega
    calc
      (List.map exc (d :: ds)).sum + (d :: ds).sum
          = (exc d + d) + ((List.map exc ds).sum + ds.sum) := by
            simp only [List.map_cons, List.sum_cons]
            omega
      _ = 9 * s3 d + 9 * (List.map s3 ds).sum := by
            rw [hterm, ih']
      _ = 9 * (List.map s3 (d :: ds)).sum := by
            simp only [List.map_cons, List.sum_cons]
            ring

lemma digit_s3_bound (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    ds.sum / 9 + s3 (ds.sum % 9) ≤ (ds.map s3).sum := by
  have hexc := exc_mod_le_sum ds hds
  have hsum_add := exc_sum_add ds hds
  let r := ds.sum % 9
  have hle_r : r ≤ 9 * s3 r := s3_le_mul_nine (by dsimp [r]; omega)
  have hterm_r : exc r + r = 9 * s3 r := by
    dsimp [exc]
    omega
  have hSdecomp : 9 * (ds.sum / 9) + r = ds.sum := by
    dsimp [r]
    omega
  have hexc' : exc r ≤ (ds.map exc).sum := by
    simpa [r] using hexc
  have h2 : 9 * (ds.sum / 9) + 9 * s3 r ≤ 9 * (ds.map s3).sum := by
    calc
      9 * (ds.sum / 9) + 9 * s3 r
          = 9 * (ds.sum / 9) + (exc r + r) := by rw [hterm_r]
      _ = exc r + (9 * (ds.sum / 9) + r) := by omega
      _ = exc r + ds.sum := by rw [hSdecomp]
      _ ≤ (ds.map exc).sum + ds.sum := by omega
      _ = 9 * (ds.map s3).sum := hsum_add
  have h3 : 9 * (ds.sum / 9 + s3 r) ≤ 9 * (ds.map s3).sum := by
    rw [Nat.mul_add]
    exact h2
  exact Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 9)

lemma legendre_three (n : ℕ) :
    2 * (n.factorial).factorization 3 + s3 n = n := by
  have hp : Nat.Prime 3 := by norm_num
  have := Fact.mk hp
  rw [s3, Nat.factorization_def _ hp]
  change (3 - 1) * padicValNat 3 n.factorial + (Nat.digits 3 n).sum = n
  rw [sub_one_mul_padicValNat_factorial]
  have h := Nat.digit_sum_le 3 n
  omega

lemma fact_prod_ne_zero (ds : List ℕ) :
    (ds.map Nat.factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_ne_zero (Nat.factorial_ne_zero d) ih

lemma fact_prod_dvd (ds : List ℕ) :
    (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_dvd_mul_left (Nat.factorial d) ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

lemma prod_legendre_three (ds : List ℕ) :
    2 * ((ds.map Nat.factorial).prod).factorization 3
        + (ds.map s3).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (fact_prod_ne_zero ds),
      Finsupp.add_apply, mul_add]
    have h := legendre_three d
    omega

/-- Kummer's digit-sum identity at `p = 3` for the decimal multinomial `a m`. -/
lemma kummer_three_list (ds : List ℕ) :
    2 * (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 3
        + s3 ds.sum = (ds.map s3).sum := by
  have hP := fact_prod_ne_zero ds
  have hdvd := fact_prod_dvd ds
  have hQ : ds.sum.factorial / (ds.map Nat.factorial).prod ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
      (Nat.pos_of_ne_zero hP)).ne'
  have hmul : ds.sum.factorial
      = ds.sum.factorial / (ds.map Nat.factorial).prod
          * (ds.map Nat.factorial).prod :=
    (Nat.div_mul_cancel hdvd).symm
  have h1 := legendre_three ds.sum
  have h2 := prod_legendre_three ds
  rw [hmul, Nat.factorization_mul hQ hP, Finsupp.add_apply, mul_add] at h1
  omega

lemma kummer_three (m : ℕ) :
    2 * (a m).factorization 3 + s3 (Nat.digits 10 m).sum
        = ((Nat.digits 10 m).map s3).sum := by
  simpa [a] using kummer_three_list (Nat.digits 10 m)

lemma a_ne_zero (m : ℕ) : a m ≠ 0 := by
  dsimp [a]
  exact (Nat.div_pos
    (Nat.le_of_dvd (Nat.factorial_pos _)
      (fact_prod_dvd (Nat.digits 10 m)))
    (Nat.pos_of_ne_zero (fact_prod_ne_zero (Nat.digits 10 m)))).ne'

/-- If the decimal digit sum of `m` is at least `54`, then `9 ∣ a m`. -/
lemma nine_dvd_a_of_digit_sum_ge_54 (m : ℕ)
    (hS : 54 ≤ (Nat.digits 10 m).sum) : 9 ∣ a m := by
  let ds := Nat.digits 10 m
  let S := ds.sum
  have hSle : 54 ≤ S := by simpa [S, ds] using hS
  have hds : ∀ d ∈ ds, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide) hd
  have hlow : S / 9 + s3 (S % 9) ≤ (ds.map s3).sum :=
    digit_s3_bound ds hds
  have hsplit : s3 S = s3 (S / 9) + s3 (S % 9) := by
    have h := s3_nine_mul_add (S / 9) (S % 9) (Nat.mod_lt S (by decide))
    have hdecomp : 9 * (S / 9) + S % 9 = S := by omega
    rwa [hdecomp] at h
  have hq : 6 ≤ S / 9 := by omega
  have hqb := s3_le_sub_four (S / 9) hq
  have hdiff : s3 S + 4 ≤ (ds.map s3).sum := by omega
  have hk := kummer_three m
  have hk' : 2 * (a m).factorization 3 + s3 S = (ds.map s3).sum := by
    simpa [ds, S] using hk
  have hv : 2 ≤ (a m).factorization 3 := by omega
  exact (Nat.prime_three.pow_dvd_iff_le_factorization
    (n := a m) (k := 2) (a_ne_zero m)).mpr hv

/-- The full digit-list core for `54 ≤ S`, `9 ∣ S`. -/
private def DigitCoreMul9 : Prop :=
  ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) → 54 ≤ ds.sum → 9 ∣ ds.sum →
    let N := ds.sum.factorial / (ds.map Nat.factorial).prod
    N ≠ 10 ^ N.factorization 5 * Nat.ofDigits 10 ds

/-! ## New reductions and the automatic positivity of `v_5(N)`

The following lemmas (i) prove Kummer's identity at `p = 5` for the multinomial
`N = S! / ∏ d!`, (ii) prove that `0 < v_5(N)` automatically when `S ≥ 25`,
(iii) identify the decimal digit sum of `ofDigits 10 ds`, and (iv) isolate a stronger digit-sum core `DigitSumCore` (only the digit *sum* of `N / 10^t` is tested,
not its full digit multiset) which implies `DigitCoreMul9`. -/

/-- Base-5 digit sum. -/
private def s5 (n : ℕ) : ℕ := (Nat.digits 5 n).sum

lemma s5_small {n : ℕ} (hn : n < 5) : s5 n = n := by
  interval_cases n <;> decide

lemma s5_five_mul_add (q r : ℕ) (hr : r < 5) :
    s5 (5 * q + r) = s5 q + r := by
  by_cases hn : 5 * q + r = 0
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst q
    subst r
    simp [s5]
  · have hxy : r ≠ 0 ∨ q ≠ 0 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · right
        intro hq
        apply hn
        rw [hr0, hq]
      · left
        omega
    have h := Nat.digits_add 5 (by decide) r q hr hxy
    have heq : 5 * q + r = r + 5 * q := by omega
    rw [heq, s5, h, List.sum_cons, s5]
    omega

lemma s5_digit_eq {d : ℕ} (hd : d < 10) :
    s5 d + (if 5 ≤ d then 4 else 0) = d := by
  interval_cases d <;> decide

lemma s5_lt_self (n : ℕ) (hn : 5 ≤ n) : s5 n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n / 5
    let r := n % 5
    have hr : r < 5 := Nat.mod_lt n (by decide)
    have hqr : 5 * q + r = n := by
      dsimp [q, r]
      exact Nat.div_add_mod n 5
    have hqpos : 0 < q := Nat.div_pos hn (by decide)
    have hqlt : q < n := Nat.div_lt_self (by omega) (by decide)
    rw [← hqr, s5_five_mul_add q r hr]
    by_cases hq5 : 5 ≤ q
    · have := ih q hqlt hq5
      omega
    · have hqeq : s5 q = q := s5_small (by omega)
      omega

lemma legendre_five (n : ℕ) :
    4 * (n.factorial).factorization 5 + s5 n = n := by
  have hp : Nat.Prime 5 := by norm_num
  have := Fact.mk hp
  rw [s5, Nat.factorization_def _ hp]
  change (5 - 1) * padicValNat 5 n.factorial + (Nat.digits 5 n).sum = n
  rw [sub_one_mul_padicValNat_factorial]
  have h := Nat.digit_sum_le 5 n
  omega

lemma prod_legendre_five (ds : List ℕ) :
    4 * ((ds.map Nat.factorial).prod).factorization 5
        + (ds.map s5).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (fact_prod_ne_zero ds),
      Finsupp.add_apply, mul_add]
    have h := legendre_five d
    omega

/-- Kummer's digit-sum identity at `p = 5` for the decimal multinomial. -/
lemma kummer_five_list (ds : List ℕ) :
    4 * (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 5
        + s5 ds.sum = (ds.map s5).sum := by
  have hP := fact_prod_ne_zero ds
  have hdvd := fact_prod_dvd ds
  have hQ : ds.sum.factorial / (ds.map Nat.factorial).prod ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
      (Nat.pos_of_ne_zero hP)).ne'
  have hmul : ds.sum.factorial
      = ds.sum.factorial / (ds.map Nat.factorial).prod
          * (ds.map Nat.factorial).prod :=
    (Nat.div_mul_cancel hdvd).symm
  have h1 := legendre_five ds.sum
  have h2 := prod_legendre_five ds
  rw [hmul, Nat.factorization_mul hQ hP, Finsupp.add_apply, mul_add] at h1
  omega

lemma sum_s5_add_filter (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    (ds.map s5).sum + 4 * (ds.filter (fun d => 5 ≤ d)).length = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have hp := s5_digit_eq hd
    by_cases h5 : 5 ≤ d
    · have hpd : s5 d + 4 = d := by simpa [h5] using hp
      have hf : (d :: ds).filter (fun d => 5 ≤ d)
          = d :: ds.filter (fun d => 5 ≤ d) := by
        simp [h5]
      rw [List.map_cons, List.sum_cons, hf, List.length_cons, List.sum_cons]
      omega
    · have hpd : s5 d = d := by simpa [h5] using hp
      have hf : (d :: ds).filter (fun d => 5 ≤ d)
          = ds.filter (fun d => 5 ≤ d) := by
        simp [h5]
      rw [List.map_cons, List.sum_cons, hf, List.sum_cons]
      omega

lemma five_mul_filter_len_le_sum (ds : List ℕ) :
    5 * (ds.filter (fun d => 5 ≤ d)).length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases h5 : 5 ≤ d
    · have hf : (d :: ds).filter (fun d => 5 ≤ d)
          = d :: ds.filter (fun d => 5 ≤ d) := by
        simp [h5]
      rw [hf, List.length_cons, List.sum_cons]
      omega
    · have hf : (d :: ds).filter (fun d => 5 ≤ d)
          = ds.filter (fun d => 5 ≤ d) := by
        simp [h5]
      rw [hf, List.sum_cons]
      omega

/-- For any digit list with `S ≥ 25`, `v_5(S! / ∏ d!)` is automatically positive. -/
lemma v5_pos_of_digit_sum (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10)
    (hS : 25 ≤ ds.sum) :
    0 < (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 5 := by
  set C := (ds.filter (fun d => 5 ≤ d)).length
  have hr : ds.sum % 5 < 5 := Nat.mod_lt ds.sum (by decide)
  have hSqr : 5 * (ds.sum / 5) + ds.sum % 5 = ds.sum :=
    Nat.div_add_mod ds.sum 5
  have hsum := sum_s5_add_filter ds hds
  have hC := five_mul_filter_len_le_sum ds
  have hCq : C ≤ ds.sum / 5 := by omega
  have hq5 : 5 ≤ ds.sum / 5 := by omega
  have hs5S : s5 ds.sum = s5 (ds.sum / 5) + ds.sum % 5 := by
    conv_lhs => rw [← hSqr]
    exact s5_five_mul_add _ _ hr
  have hlt : s5 ds.sum < (ds.map s5).sum := by
    have := s5_lt_self (ds.sum / 5) hq5
    omega
  have hk := kummer_five_list ds
  omega

/-- The decimal digit sum of `ofDigits 10 ds` equals `ds.sum` when all entries
are valid digits.  Trailing (most-significant) zeros are harmless. -/
lemma sum_digits_ofDigits (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 ds)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have hof : Nat.ofDigits 10 (d :: ds) = d + 10 * Nat.ofDigits 10 ds := rfl
    rw [hof]
    by_cases hn : d + 10 * Nat.ofDigits 10 ds = 0
    · have hd0 : d = 0 := by omega
      have hX0 : Nat.ofDigits 10 ds = 0 := by omega
      have hds0 : ds.sum = 0 := by
        rw [← ih', hX0, Nat.digits_zero]
        simp
      rw [hn, hd0]
      simp [hds0]
    · have hxy : d ≠ 0 ∨ Nat.ofDigits 10 ds ≠ 0 := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · right
          intro hX0
          apply hn
          rw [hd0, hX0]
        · left
          omega
      have hdig := Nat.digits_add 10 (by decide) d (Nat.ofDigits 10 ds) hd hxy
      rw [hdig, List.sum_cons, ih', List.sum_cons]

/-- H1: the infinite digit-sum core for `54 ≤ S` and `9 ∣ S`. -/
def H1 : Prop :=
  ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) → 54 ≤ ds.sum → 9 ∣ ds.sum →
    let N := ds.sum.factorial / (ds.map Nat.factorial).prod
    let t := N.factorization 5
    ¬ (10 ^ t ∣ N ∧ (Nat.digits 10 (N / 10 ^ t)).sum = ds.sum)

/-- H2: the finite digit-list core for `25 ≤ S < 54`. -/
def H2 : Prop :=
  ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) → 25 ≤ ds.sum → ds.sum < 54 →
    let N := ds.sum.factorial / (ds.map Nat.factorial).prod
    N ≠ 10 ^ N.factorization 5 * Nat.ofDigits 10 ds

/-- `H1` implies the full nonzero-digit core `DigitCoreMul9`. -/
lemma digit_core_mul9_of_digit_sum_core (h : H1) : DigitCoreMul9 := by
  intro ds hd hge h9
  dsimp only
  intro heq
  let N := ds.sum.factorial / (ds.map Nat.factorial).prod
  let t := N.factorization 5
  have heq' : N = 10 ^ t * Nat.ofDigits 10 ds := by
    dsimp [N, t]
    exact heq
  have hdvd : 10 ^ t ∣ N := by
    rw [heq']
    exact ⟨Nat.ofDigits 10 ds, rfl⟩
  have hdiv : N / 10 ^ t = Nat.ofDigits 10 ds := by
    rw [heq']
    exact Nat.mul_div_right (Nat.ofDigits 10 ds) (m := 10 ^ t) (by positivity)
  have hsum : (Nat.digits 10 (N / 10 ^ t)).sum = ds.sum := by
    rw [hdiv, sum_digits_ofDigits ds hd]
  exact h ds hd hge h9 ⟨hdvd, hsum⟩


/-- Reduction of `H1` to the two digit-list cores, using the proved 3-adic
divisibility `9 ∣ S` in the large range. -/
theorem h1_of_digit_cores
    (hsmall : H2) (hmul9 : DigitCoreMul9) :
    OMA.R_oeis_a384955_R1_H1_R1.H1 := by
  intro m hm _hQ _h5 hS hp hineq heq
  let ds := Nat.digits 10 m
  let N := (ds.sum).factorial / (ds.map Nat.factorial).prod
  have hd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide) hd
  have hN : N = a m := by
    simp [N, ds, a]
  have hof : Nat.ofDigits 10 ds = m := by
    simpa [ds] using Nat.ofDigits_digits 10 m
  have heq' : N = 10 ^ N.factorization 5 * Nat.ofDigits 10 ds := by
    rw [hN, hof]
    exact heq
  by_cases hlt : ds.sum < 54
  · exact hsmall ds hd hS hlt heq'
  · have hge : 54 ≤ ds.sum := Nat.le_of_not_gt hlt
    have h9a : 9 ∣ a m := nine_dvd_a_of_digit_sum_ge_54 m (by simpa [ds] using hge)
    have h9N : 9 ∣ N := by simpa [hN] using h9a
    have hcop : Nat.Coprime 9 (10 ^ N.factorization 5) := by
      have h10 : Nat.Coprime 9 10 := by decide
      exact h10.pow_right (N.factorization 5)
    have h9m : 9 ∣ m := by
      rw [heq'] at h9N
      rw [hof] at h9N
      rw [mul_comm] at h9N
      exact hcop.dvd_of_dvd_mul_right h9N
    have hmod : m ≡ ds.sum [MOD 9] := by
      simpa [ds] using Nat.modEq_nine_digits_sum m
    have h9S : 9 ∣ ds.sum := by
      have hm0 : m % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h9m
      have hzero : ds.sum % 9 = 0 := by
        have h : m % 9 = ds.sum % 9 := hmod
        rw [hm0] at h
        exact h.symm
      exact Nat.dvd_iff_mod_eq_zero.mpr hzero
    exact hmul9 ds hd hge h9S heq'

theorem main : H1 → H2 → OMA.R_oeis_a384955_R1_H1_R1.H1 := by
  intro hsum hsmall
  exact h1_of_digit_cores hsmall (digit_core_mul9_of_digit_sum_core hsum)

end OMA.R_oeis_a384955_R1_H1_R1_H1_R1
