import OMAReductions.R_oeis_a384955_R1_H1_R1_H1_R1

/-!
# A384955, finite digit core for `25 ≤ ds.sum < 54`

The proof separates the digit-list sum `S = ds.sum` into multiples of nine and
nonmultiples of nine.  For nonmultiples of nine, Kummer's identity at three
forces the total three-adic digit excess to be a tiny prescribed number, so a
short exact enumeration leaves only a handful of candidate digit multisets.
For the multiples `27, 36, 45`, a kernel-checked enumeration of digit counts
uses a cheap last-eighteen-digit filter for the trailing zeros and decimal
digit sum, together with the square digit sum, to rule out every partition.
-/

namespace OMA.R_oeis_a384955_R1_H1_R1_H1_R1

open OMA.S_oeis_a384955

private def t3 (n : ℕ) : ℕ := (Nat.digits 3 n).sum

private def exc3 (d : ℕ) : ℕ := 9 * t3 d - d

private lemma legendre3 (n : ℕ) :
    2 * (n.factorial).factorization 3 + t3 n = n := by
  have hp : Nat.Prime 3 := by norm_num
  have := Fact.mk hp
  rw [t3, Nat.factorization_def _ hp]
  change (3 - 1) * padicValNat 3 n.factorial + (Nat.digits 3 n).sum = n
  rw [sub_one_mul_padicValNat_factorial]
  have h := Nat.digit_sum_le 3 n
  omega

private lemma prod_legendre3 (ds : List ℕ) :
    2 * ((ds.map Nat.factorial).prod).factorization 3
        + (ds.map t3).sum = ds.sum := by
  induction ds with
  | nil => simp [t3]
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (fact_prod_ne_zero ds),
      Finsupp.add_apply, mul_add]
    have h := legendre3 d
    omega

private lemma kummer3 (ds : List ℕ) :
    2 * (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 3
        + t3 ds.sum = (ds.map t3).sum := by
  have hP := fact_prod_ne_zero ds
  have hdvd := fact_prod_dvd ds
  have hQ : ds.sum.factorial / (ds.map Nat.factorial).prod ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
      (Nat.pos_of_ne_zero hP)).ne'
  have hmul : ds.sum.factorial
      = ds.sum.factorial / (ds.map Nat.factorial).prod
          * (ds.map Nat.factorial).prod :=
    (Nat.div_mul_cancel hdvd).symm
  have h1 := legendre3 ds.sum
  have h2 := prod_legendre3 ds
  rw [hmul, Nat.factorization_mul hQ hP, Finsupp.add_apply, mul_add] at h1
  omega

private lemma t3_digit_le_nine (d : ℕ) (hd : d < 10) : d ≤ 9 * t3 d := by
  interval_cases d <;> decide

private lemma exc3_digit (d : ℕ) (hd : d < 10) : exc3 d + d = 9 * t3 d := by
  have h := t3_digit_le_nine d hd
  dsimp [exc3]
  omega

private lemma exc3_sum (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    (ds.map exc3).sum + ds.sum = 9 * (ds.map t3).sum := by
  induction ds with
  | nil => simp [t3]
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have hdigit := exc3_digit d hd
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma exc3_pos_le8 {x : ℕ} (h1 : 1 ≤ x) (h8 : x ≤ 8) : 0 < exc3 x := by
  interval_cases x <;> decide

private lemma digits_ten_pow_mul_sum (m t : ℕ) :
    (Nat.digits 10 (10 ^ t * m)).sum = (Nat.digits 10 m).sum := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]
    simp
  · rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hm]
    simp

private lemma digits_ten_pow_mul_sq (m t : ℕ) :
    ((Nat.digits 10 (10 ^ t * m)).map (fun x => x * x)).sum
      = ((Nat.digits 10 m).map (fun x => x * x)).sum := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]
    simp
  · rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hm]
    simp

private lemma sum_sq_digits_ofDigits (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    ((Nat.digits 10 (Nat.ofDigits 10 ds)).map (fun x => x * x)).sum
      = (ds.map (fun x => x * x)).sum := by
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
      have hsq0 : (ds.map (fun x => x * x)).sum = 0 := by
        rw [← ih', hX0]
        simp
      rw [hn, hd0]
      simp [hsq0]
    · have hxy : d ≠ 0 ∨ Nat.ofDigits 10 ds ≠ 0 := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · right
          intro hX0
          apply hn
          rw [hd0, hX0]
        · left
          omega
      have hdig := Nat.digits_add 10 (by decide) d (Nat.ofDigits 10 ds) hd hxy
      rw [hdig]
      simp [ih']

private def vGuess (S : ℕ) : ℕ := if S % 3 = 0 then 1 else 0

private def targetE (S : ℕ) : ℕ := 9 * t3 S + 18 * vGuess S - S

private lemma targetE_le_30 {S : ℕ} (h25 : 25 ≤ S) (h53 : S ≤ 53) :
    targetE S ≤ 30 := by
  interval_cases S <;> decide

private lemma v3_eq_guess (N S : ℕ) (hN : N ≠ 0)
    (hmod : N ≡ S [MOD 9]) (h9 : ¬ 9 ∣ S) :
    N.factorization 3 = vGuess S := by
  dsimp [vGuess]
  by_cases h3 : S % 3 = 0
  · have hS3 : 3 ∣ S := Nat.dvd_iff_mod_eq_zero.mpr h3
    have hm3 : N ≡ S [MOD 3] := hmod.of_dvd (by norm_num : 3 ∣ 9)
    have hS0 : S ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hS3
    have hN3 : 3 ∣ N := Nat.modEq_zero_iff_dvd.mp (hm3.trans hS0)
    have hle : 1 ≤ N.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (n := N) (k := 1) hN).mp
        (by simpa using hN3)
    have h9N : ¬ 9 ∣ N := by
      intro hd9
      have hN0 : N ≡ 0 [MOD 9] := Nat.modEq_zero_iff_dvd.mpr hd9
      have hS0' : S ≡ 0 [MOD 9] := hmod.symm.trans hN0
      exact h9 (Nat.modEq_zero_iff_dvd.mp hS0')
    have hlt : ¬ 2 ≤ N.factorization 3 := by
      intro hge
      apply h9N
      have hd :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (n := N) (k := 2) hN).mpr hge
      simpa using hd
    rw [if_pos h3]
    omega
  · have hm3 : N ≡ S [MOD 3] := hmod.of_dvd (by norm_num : 3 ∣ 9)
    have hN3 : ¬ 3 ∣ N := by
      intro hd3
      have hN0 : N ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hd3
      have hS0 : S ≡ 0 [MOD 3] := hm3.symm.trans hN0
      exact h3 (Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hS0))
    rw [if_neg h3]
    exact Nat.factorization_eq_zero_of_not_dvd hN3

private def M : ℕ := 10 ^ 18

private def v2F : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 7
  | 9 => 7
  | _ => 0

private def v5F : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | _ => 0

private def invF : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 666666666666666667
  | 4 => 666666666666666667
  | 5 => 666666666666666667
  | 6 => 888888888888888889
  | 7 => 984126984126984127
  | 8 => 984126984126984127
  | 9 => 998236331569664903
  | _ => 1

private def unit10 (n : ℕ) : ℕ := ordCompl[5] (ordCompl[2] n)

private lemma unit10_mul (a b : ℕ) :
    unit10 (a * b) = unit10 a * unit10 b := by
  dsimp only [unit10]
  rw [Nat.ordCompl_mul a b 2]
  rw [Nat.ordCompl_mul (ordCompl[2] a) (ordCompl[2] b) 5]

private lemma unit10_prod_fact (ds : List ℕ) :
    unit10 ((ds.map Nat.factorial).prod)
      = (ds.map (fun d => unit10 d.factorial)).prod := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    decide +kernel
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [unit10_mul, ih]

private lemma vp_prod_fact (p : ℕ) (ds : List ℕ) :
    ((ds.map Nat.factorial).prod).factorization p =
      (ds.map (fun d => (Nat.factorial d).factorization p)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (fact_prod_ne_zero ds),
      Finsupp.add_apply, ih]

private lemma eq_pow_mul_unit10 (n : ℕ) :
    n = 2 ^ n.factorization 2 * 5 ^ n.factorization 5 * unit10 n := by
  have h2 := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h5fac : (ordCompl[2] n).factorization 5 = n.factorization 5 := by
    rw [Nat.factorization_ordCompl n 2]
    simp
  have h5 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] n) 5
  have h5' : ordProj[5] (ordCompl[2] n) * unit10 n = ordCompl[2] n := by
    simpa only [unit10] using h5
  have h5proj : ordProj[5] (ordCompl[2] n) = 5 ^ n.factorization 5 := by
    change 5 ^ (ordCompl[2] n).factorization 5 = 5 ^ n.factorization 5
    rw [h5fac]
  calc
    n = ordProj[2] n * ordCompl[2] n := h2.symm
    _ = ordProj[2] n * (ordProj[5] (ordCompl[2] n) * unit10 n) := by
          rw [h5']
    _ = 2 ^ n.factorization 2 * (5 ^ n.factorization 5 * unit10 n) := by
          rw [h5proj]
    _ = 2 ^ n.factorization 2 * 5 ^ n.factorization 5 * unit10 n := by ring

private def modPow (a : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => (modPow a k * a) % M

private lemma modPow_eq (a k : ℕ) : modPow a k = a ^ k % M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [modPow]
    rw [ih, Nat.pow_succ]
    exact Nat.mod_mul_mod (a ^ k) a M

private lemma digit_consts (d : ℕ) (hd : d < 10) :
    v2F d = (Nat.factorial d).factorization 2 ∧
    v5F d = (Nat.factorial d).factorization 5 ∧
    (unit10 (Nat.factorial d) * invF d) % M = 1 := by
  interval_cases d <;> decide +kernel

private lemma sum_take_le (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons]
      have := ih k
      omega

private lemma digits_mod_M_sum_le (n : ℕ) :
    (Nat.digits 10 (n % M)).sum ≤ (Nat.digits 10 n).sum := by
  dsimp only [M]
  have hmod : n % 10 ^ 18 = Nat.ofDigits 10 ((Nat.digits 10 n).take 18) :=
    Nat.self_mod_pow_eq_ofDigits_take (p := 10) 18 n (by decide)
  rw [hmod, sum_digits_ofDigits ((Nat.digits 10 n).take 18)]
  · exact sum_take_le (Nat.digits 10 n) 18
  · intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hd)

private lemma prod_unit_inv_mod (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ((ds.map (fun d => unit10 d.factorial)).prod * (ds.map invF).prod) % M = 1 := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    decide +kernel
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have hd1 : (unit10 d.factorial * invF d) % M = 1 :=
      (digit_consts d hd0).2.2
    have ih' : ((ds.map (fun x => unit10 x.factorial)).prod * (ds.map invF).prod) % M = 1 :=
      ih (fun x hx => hd x (by simp [hx]))
    simp only [List.map_cons, List.prod_cons]
    calc
      (unit10 d.factorial * (ds.map (fun x => unit10 x.factorial)).prod
          * (invF d * (ds.map invF).prod)) % M
          = ((unit10 d.factorial * invF d)
              * ((ds.map (fun x => unit10 x.factorial)).prod
                  * (ds.map invF).prod)) % M := by
            congr 1
            ring
      _ = (((unit10 d.factorial * invF d) % M)
              * (((ds.map (fun x => unit10 x.factorial)).prod
                  * (ds.map invF).prod) % M)) % M :=
            Nat.mul_mod _ _ M
      _ = 1 := by
            rw [hd1, ih']
            decide

private lemma mul_mod_factor (a b c : ℕ) :
    (a * ((b % M) * c)) % M = (a * (b * c)) % M := by
  calc
    (a * ((b % M) * c)) % M = ((a * c) * (b % M)) % M := by
      congr 1
      ring
    _ = ((a * c) * b) % M := by rw [Nat.mul_mod_mod]
    _ = (a * (b * c)) % M := by
      congr 1
      ring

private lemma mod_inv_step (a p c low : ℕ) :
    (((a * modPow p c) % M) * low) % M = (a * (low * p ^ c)) % M := by
  rw [Nat.mod_mul_mod]
  rw [modPow_eq]
  have hre : (a * (p ^ c % M)) * low = a * ((p ^ c % M) * low) := by ring
  rw [hre, mul_mod_factor]
  congr 1
  ring

private lemma zero_list_stats (ds : List ℕ) (h : ∀ x ∈ ds, x = 0) :
    ds.sum = 0 ∧ (ds.map Nat.factorial).prod = 1 ∧
      (ds.map (fun x => x * x)).sum = 0 ∧
      (ds.map exc3).sum = 0 ∧
      (ds.map v2F).sum = 0 ∧ (ds.map v5F).sum = 0 ∧
      (ds.map invF).prod = 1 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha : a = 0 := h a (by simp)
    have hds := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hds
    have h0e : exc3 0 = 0 := by decide
    have h0v2 : v2F 0 = 0 := by decide
    have h0v5 : v5F 0 = 0 := by decide
    have h0inv : invF 0 = 1 := by decide
    rw [ha]
    simp [h1, h2, h3, h4, h5, h6, h7, h0e, h0v2, h0v5, h0inv]

private theorem separateMul (ds : List ℕ) (d : ℕ)
    (h : ∀ a ∈ ds, a ≤ d + 1) :
    ∃ low : List ℕ, ∃ c : ℕ, (∀ a ∈ low, a ≤ d) ∧
      ds.sum = low.sum + c * (d + 1) ∧
      (ds.map Nat.factorial).prod
        = (low.map Nat.factorial).prod * (d + 1).factorial ^ c ∧
      (ds.map (fun x => x * x)).sum
        = (low.map (fun x => x * x)).sum + c * ((d + 1) * (d + 1)) ∧
      (ds.map v2F).sum = (low.map v2F).sum + c * v2F (d + 1) ∧
      (ds.map v5F).sum = (low.map v5F).sum + c * v5F (d + 1) ∧
      (ds.map invF).prod = (low.map invF).prod * (invF (d + 1)) ^ c := by
  induction ds with
  | nil =>
    exact ⟨[], 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons a ds ih =>
    obtain ⟨low, c, hl, hs, hp, hq, hv2, hv5, hi⟩ := ih fun i hi => h i (by simp [hi])
    by_cases he : a = d + 1
    · subst a
      refine ⟨low, c + 1, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hs]
        ring
      · simp only [List.map_cons, List.prod_cons, hp, pow_succ]
        ring
      · simp only [List.map_cons, List.sum_cons, hq]
        ring
      · simp only [List.map_cons, List.sum_cons, hv2]
        ring
      · simp only [List.map_cons, List.sum_cons, hv5]
        ring
      · simp only [List.map_cons, List.prod_cons, hi, pow_succ]
        ring
    · refine ⟨a :: low, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi'
        rcases List.mem_cons.mp hi' with rfl | hh
        · have := h i (by simp)
          omega
        · exact hl i hh
      · simp only [List.sum_cons, hs]
        ring
      · simp only [List.map_cons, List.prod_cons, hp]
        ring
      · simp only [List.map_cons, List.sum_cons, hq]
        ring
      · simp only [List.map_cons, List.sum_cons, hv2]
        ring
      · simp only [List.map_cons, List.sum_cons, hv5]
        ring
      · simp only [List.map_cons, List.prod_cons, hi]
        ring

private theorem separate8 (ds : List ℕ) (d : ℕ)
    (h : ∀ a ∈ ds, a ≤ d + 1) :
    ∃ low : List ℕ, ∃ c : ℕ, (∀ a ∈ low, a ≤ d) ∧
      ds.sum = low.sum + c * (d + 1) ∧
      (ds.map Nat.factorial).prod
        = (low.map Nat.factorial).prod * (d + 1).factorial ^ c ∧
      (ds.map exc3).sum = (low.map exc3).sum + c * exc3 (d + 1) := by
  induction ds with
  | nil => exact ⟨[], 0, by simp, by simp, by simp, by simp⟩
  | cons a ds ih =>
    obtain ⟨low, c, hl, hs, hp, he⟩ := ih fun i hi => h i (by simp [hi])
    by_cases hsame : a = d + 1
    · subst a
      refine ⟨low, c + 1, hl, ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hs]
        ring
      · simp only [List.map_cons, List.prod_cons, hp, pow_succ]
        ring
      · simp only [List.map_cons, List.sum_cons, he]
        ring
    · refine ⟨a :: low, c, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hh
        · have := h i (by simp)
          omega
        · exact hl i hh
      · simp only [List.sum_cons, hs]
        ring
      · simp only [List.map_cons, List.prod_cons, hp]
        ring
      · simp only [List.map_cons, List.sum_cons, he]
        ring

private def checkMulF (P : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (d rem D Q e2 e5 invD : ℕ) : Bool :=
  match d with
  | 0 => if rem = 0 then P D Q e2 e5 invD else true
  | d + 1 =>
      (List.range (rem / (d + 1) + 1)).all fun c =>
        checkMulF P d (rem - c * (d + 1))
          (D * (d + 1).factorial ^ c)
          (Q + c * (d + 1) * (d + 1))
          (e2 + c * v2F (d + 1))
          (e5 + c * v5F (d + 1))
          ((invD * modPow (invF (d + 1)) c) % M)

private lemma checkMulF_spec (P : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (d rem D Q e2 e5 invD : ℕ) (ds : List ℕ),
      (∀ x ∈ ds, x ≤ d) →
      ds.sum = rem →
      invD < M →
      checkMulF P d rem D Q e2 e5 invD = true →
      P (D * (ds.map Nat.factorial).prod)
        (Q + (ds.map (fun x => x * x)).sum)
        (e2 + (ds.map v2F).sum)
        (e5 + (ds.map v5F).sum)
        ((invD * (ds.map invF).prod) % M) = true := by
  intro d
  induction d with
  | zero =>
    intro rem D Q e2 e5 invD ds hle hsum hInvLt hchk
    have hzero : ∀ x ∈ ds, x = 0 := fun x hx => Nat.eq_zero_of_le_zero (hle x hx)
    obtain ⟨hz, hp, hq, hx, hv2, hv5, hinv⟩ := zero_list_stats ds hzero
    have hrem : rem = 0 := by rw [← hsum]; exact hz
    change (if rem = 0 then P D Q e2 e5 invD else true) = true at hchk
    have hPD : P D Q e2 e5 invD = true := by simpa [hrem] using hchk
    have hinvmod : (invD * (ds.map invF).prod) % M = invD := by
      rw [hinv, Nat.mul_one, Nat.mod_eq_of_lt hInvLt]
    rw [hinvmod]
    simpa [hp, hq, hv2, hv5] using hPD
  | succ d ih =>
    intro rem D Q e2 e5 invD ds hle hsum hInvLt hchk
    obtain ⟨low, c, hl, hs, hp, hq, hv2, hv5, hi⟩ := separateMul ds d hle
    have hcB : c * (d + 1) ≤ rem := by
      have h := hsum
      rw [hs] at h
      omega
    have hc : c ≤ rem / (d + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr hcB
    have hmem : c ∈ List.range (rem / (d + 1) + 1) :=
      List.mem_range.mpr (by omega)
    change ((List.range (rem / (d + 1) + 1)).all fun c =>
        checkMulF P d (rem - c * (d + 1))
          (D * (d + 1).factorial ^ c)
          (Q + c * (d + 1) * (d + 1))
          (e2 + c * v2F (d + 1))
          (e5 + c * v5F (d + 1))
          ((invD * modPow (invF (d + 1)) c) % M)) = true at hchk
    have hcall := List.all_eq_true.mp hchk c hmem
    have hlowrem : low.sum = rem - c * (d + 1) := by omega
    let D1 : ℕ := D * (d + 1).factorial ^ c
    let Q1 : ℕ := Q + c * (d + 1) * (d + 1)
    let E21 : ℕ := e2 + c * v2F (d + 1)
    let E51 : ℕ := e5 + c * v5F (d + 1)
    let I1 : ℕ := (invD * modPow (invF (d + 1)) c) % M
    have hI1lt : I1 < M := by
      dsimp only [I1]
      exact Nat.mod_lt _ (by decide : 0 < M)
    have hcall' : checkMulF P d (rem - c * (d + 1)) D1 Q1 E21 E51 I1 = true := by
      dsimp only [D1, Q1, E21, E51, I1]
      exact hcall
    have hres := ih (rem - c * (d + 1)) D1 Q1 E21 E51 I1 low hl hlowrem hI1lt hcall'
    have hDarg : D * (ds.map Nat.factorial).prod
        = D1 * (low.map Nat.factorial).prod := by
      dsimp only [D1]
      rw [hp]
      ring
    have hQarg : Q + (ds.map (fun x => x * x)).sum
        = Q1 + (low.map (fun x => x * x)).sum := by
      dsimp only [Q1]
      rw [hq]
      ring
    have hE2arg : e2 + (ds.map v2F).sum
        = E21 + (low.map v2F).sum := by
      dsimp only [E21]
      rw [hv2]
      ring
    have hE5arg : e5 + (ds.map v5F).sum
        = E51 + (low.map v5F).sum := by
      dsimp only [E51]
      rw [hv5]
      ring
    have hInvarg : (I1 * (low.map invF).prod) % M
        = (invD * (ds.map invF).prod) % M := by
      dsimp only [I1]
      rw [mod_inv_step invD (invF (d + 1)) c (low.map invF).prod, ← hi]
    rw [hDarg, hQarg, hE2arg, hE5arg, hInvarg.symm]
    exact hres

private def pairs8 : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => [(0, 1, 0)]
  | d + 1, B, E =>
      (List.range (min (B / (d + 1)) (E / exc3 (d + 1)) + 1)).flatMap fun c =>
        (pairs8 d (B - c * (d + 1)) (E - c * exc3 (d + 1))).map fun z =>
          (z.1 + c * (d + 1),
           z.2.1 * (d + 1).factorial ^ c,
           z.2.2 + c * exc3 (d + 1))

private lemma in_pairs8_aux (d : ℕ) (hd8 : d ≤ 8) :
    ∀ (ds : List ℕ) (B E : ℕ),
      (∀ a ∈ ds, a ≤ d) → ds.sum ≤ B → (ds.map exc3).sum ≤ E →
      (ds.sum, (ds.map Nat.factorial).prod, (ds.map exc3).sum)
        ∈ pairs8 d B E := by
  induction d with
  | zero =>
    intro ds B E hd hB hE
    have hzero : ∀ x ∈ ds, x = 0 := fun x hx => Nat.eq_zero_of_le_zero (hd x hx)
    obtain ⟨hsum0, hprod0, hsq0, hexc0, hv20, hv50, hinv0⟩ := zero_list_stats ds hzero
    rw [hsum0, hprod0, hexc0]
    simp [pairs8]
  | succ d ih =>
    intro ds B E hd hB hE
    have hd8' : d ≤ 8 := by omega
    obtain ⟨low, c, hl, hs, hp, he⟩ := separate8 ds d hd
    have hBc : c * (d + 1) ≤ B := by
      have h := hB
      rw [hs] at h
      omega
    have hEc : c * exc3 (d + 1) ≤ E := by
      have h := hE
      rw [he] at h
      omega
    have hpos : 0 < exc3 (d + 1) :=
      exc3_pos_le8 (by omega) (by omega)
    have hcB : c ≤ B / (d + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr hBc
    have hcE : c ≤ E / exc3 (d + 1) :=
      (Nat.le_div_iff_mul_le hpos).mpr hEc
    have hcLe : c ≤ min (B / (d + 1)) (E / exc3 (d + 1)) :=
      le_min hcB hcE
    have hcMem : c ∈ List.range (min (B / (d + 1)) (E / exc3 (d + 1)) + 1) :=
      List.mem_range.mpr (by omega)
    have hlowB : low.sum ≤ B - c * (d + 1) := by omega
    have hlowE : (low.map exc3).sum ≤ E - c * exc3 (d + 1) := by omega
    have hmemLow := ih hd8' low (B - c * (d + 1)) (E - c * exc3 (d + 1))
      hl hlowB hlowE
    apply List.mem_flatMap.mpr
    refine ⟨c, hcMem, ?_⟩
    apply List.mem_map.mpr
    refine ⟨(low.sum, (low.map Nat.factorial).prod, (low.map exc3).sum), hmemLow, ?_⟩
    rw [← hs, ← hp, ← he]

private lemma in_pairs8 (ds : List ℕ) (B E : ℕ)
    (hd : ∀ a ∈ ds, a ≤ 8) (hB : ds.sum ≤ B) (hE : (ds.map exc3).sum ≤ E) :
    (ds.sum, (ds.map Nat.factorial).prod, (ds.map exc3).sum)
      ∈ pairs8 8 B E :=
  in_pairs8_aux 8 (by decide) ds B E hd hB hE

private def passF (S v2S v5S uS D Q e2 e5 invD : ℕ) : Bool :=
  if v2S - e2 < v5S - e5 then true
  else if (Nat.digits 10
      ((modPow 2 (v2S - e2 - (v5S - e5)) * ((uS * invD) % M)) % M)).sum > S then true
  else if (Nat.digits 10 (Nat.factorial S / D)).sum = S then
    if ((Nat.digits 10 (Nat.factorial S / D)).map (fun x => x * x)).sum = Q then false
    else true
  else true

private lemma vfacts_27 :
    (Nat.factorial 27).factorization 2 = 23 ∧
    (Nat.factorial 27).factorization 5 = 6 := by
  constructor
  · have h := Nat.sub_one_mul_factorization_factorial (n := 27) (p := 2) Nat.prime_two
    have hd : (Nat.digits 2 27).sum = 4 := by decide
    rw [hd] at h
    omega
  · have h := Nat.sub_one_mul_factorization_factorial (n := 27) (p := 5) Nat.prime_five
    have hd : (Nat.digits 5 27).sum = 3 := by decide
    rw [hd] at h
    omega

private lemma vfacts_36 :
    (Nat.factorial 36).factorization 2 = 34 ∧
    (Nat.factorial 36).factorization 5 = 8 := by
  constructor
  · have h := Nat.sub_one_mul_factorization_factorial (n := 36) (p := 2) Nat.prime_two
    have hd : (Nat.digits 2 36).sum = 2 := by decide
    rw [hd] at h
    omega
  · have h := Nat.sub_one_mul_factorization_factorial (n := 36) (p := 5) Nat.prime_five
    have hd : (Nat.digits 5 36).sum = 4 := by decide
    rw [hd] at h
    omega

private lemma vfacts_45 :
    (Nat.factorial 45).factorization 2 = 41 ∧
    (Nat.factorial 45).factorization 5 = 10 := by
  constructor
  · have h := Nat.sub_one_mul_factorization_factorial (n := 45) (p := 2) Nat.prime_two
    have hd : (Nat.digits 2 45).sum = 4 := by decide
    rw [hd] at h
    omega
  · have h := Nat.sub_one_mul_factorization_factorial (n := 45) (p := 5) Nat.prime_five
    have hd : (Nat.digits 5 45).sum = 5 := by decide
    rw [hd] at h
    omega

private lemma unit_fact_27 :
    unit10 (Nat.factorial 27) = 83075481036516969 := by
  have h := eq_pow_mul_unit10 (Nat.factorial 27)
  rw [vfacts_27.1, vfacts_27.2] at h
  have hlit : Nat.factorial 27 = 2 ^ 23 * 5 ^ 6 * (83075481036516969 : ℕ) := by
    decide +kernel
  apply Nat.mul_left_cancel (show 0 < 2 ^ 23 * 5 ^ 6 by positivity)
  exact h.symm.trans hlit

private lemma unit_fact_36 :
    unit10 (Nat.factorial 36) = 55431325255319657544493593 := by
  have h := eq_pow_mul_unit10 (Nat.factorial 36)
  rw [vfacts_36.1, vfacts_36.2] at h
  have hlit : Nat.factorial 36 = 2 ^ 34 * 5 ^ 8 * (55431325255319657544493593 : ℕ) := by
    decide +kernel
  apply Nat.mul_left_cancel (show 0 < 2 ^ 34 * 5 ^ 8 by positivity)
  exact h.symm.trans hlit

private lemma unit_fact_45 :
    unit10 (Nat.factorial 45) = 5570343735883021473975999350457345837 := by
  have h := eq_pow_mul_unit10 (Nat.factorial 45)
  rw [vfacts_45.1, vfacts_45.2] at h
  have hlit : Nat.factorial 45 =
      2 ^ 41 * 5 ^ 10 * (5570343735883021473975999350457345837 : ℕ) := by
    decide +kernel
  apply Nat.mul_left_cancel (show 0 < 2 ^ 41 * 5 ^ 10 by positivity)
  exact h.symm.trans hlit

private lemma unit_mod_27 : unit10 (Nat.factorial 27) % M = 83075481036516969 := by
  rw [unit_fact_27]
  decide +kernel

private lemma unit_mod_36 : unit10 (Nat.factorial 36) % M = 255319657544493593 := by
  rw [unit_fact_36]
  decide +kernel

private lemma unit_mod_45 : unit10 (Nat.factorial 45) % M = 975999350457345837 := by
  rw [unit_fact_45]
  decide +kernel

private theorem const_27 :
    (23 : ℕ) = (Nat.factorial 27).factorization 2 ∧
    (6 : ℕ) = (Nat.factorial 27).factorization 5 ∧
    (83075481036516969 : ℕ) = unit10 (Nat.factorial 27) % M :=
  ⟨vfacts_27.1.symm, vfacts_27.2.symm, unit_mod_27.symm⟩

private theorem const_36 :
    (34 : ℕ) = (Nat.factorial 36).factorization 2 ∧
    (8 : ℕ) = (Nat.factorial 36).factorization 5 ∧
    (255319657544493593 : ℕ) = unit10 (Nat.factorial 36) % M :=
  ⟨vfacts_36.1.symm, vfacts_36.2.symm, unit_mod_36.symm⟩

private theorem const_45 :
    (41 : ℕ) = (Nat.factorial 45).factorization 2 ∧
    (10 : ℕ) = (Nat.factorial 45).factorization 5 ∧
    (975999350457345837 : ℕ) = unit10 (Nat.factorial 45) % M :=
  ⟨vfacts_45.1.symm, vfacts_45.2.symm, unit_mod_45.symm⟩

private lemma passF_false (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10)
    (S v2c v5c uc : ℕ) (hS : ds.sum = S)
    (hc2 : v2c = (Nat.factorial S).factorization 2)
    (hc5 : v5c = (Nat.factorial S).factorization 5)
    (hcU : uc = unit10 (Nat.factorial S) % M)
    (hN : ds.sum.factorial / (ds.map Nat.factorial).prod
        = 10 ^ (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 5
            * Nat.ofDigits 10 ds) :
    passF S v2c v5c uc
      ((ds.map Nat.factorial).prod)
      ((ds.map (fun x => x * x)).sum)
      ((ds.map v2F).sum) ((ds.map v5F).sum)
      (((ds.map invF).prod) % M) = false := by
  let D : ℕ := (ds.map Nat.factorial).prod
  let N : ℕ := ds.sum.factorial / D
  let Q : ℕ := (ds.map (fun x => x * x)).sum
  let e2 : ℕ := (ds.map v2F).sum
  let e5 : ℕ := (ds.map v5F).sum
  let invD : ℕ := (ds.map invF).prod % M
  have hN_eq : N = 10 ^ N.factorization 5 * Nat.ofDigits 10 ds := by
    dsimp only [N, D]
    exact hN
  have hNpos : 0 < N := by
    dsimp only [N, D]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (fact_prod_dvd ds))
      (Nat.pos_of_ne_zero (fact_prod_ne_zero ds))
  have hNne : N ≠ 0 := hNpos.ne'
  have hsumN : (Nat.digits 10 N).sum = ds.sum := by
    have h1 : (Nat.digits 10 N).sum
        = (Nat.digits 10 (Nat.ofDigits 10 ds)).sum := by
      rw [hN_eq]
      exact digits_ten_pow_mul_sum (Nat.ofDigits 10 ds) (N.factorization 5)
    rw [sum_digits_ofDigits ds hd] at h1
    exact h1
  have hsqN : ((Nat.digits 10 N).map (fun x => x * x)).sum = Q := by
    have h1 : ((Nat.digits 10 N).map (fun x => x * x)).sum
        = ((Nat.digits 10 (Nat.ofDigits 10 ds)).map (fun x => x * x)).sum := by
      rw [hN_eq]
      exact digits_ten_pow_mul_sq (Nat.ofDigits 10 ds) (N.factorization 5)
    rw [sum_sq_digits_ofDigits ds hd] at h1
    dsimp only [Q]
    exact h1
  have hD2 : e2 = D.factorization 2 := by
    dsimp only [e2, D]
    symm
    rw [vp_prod_fact 2 ds]
    congr 1
    apply List.map_congr_left
    intro d hdmem
    exact (digit_consts d (hd d hdmem)).1.symm
  have hD5 : e5 = D.factorization 5 := by
    dsimp only [e5, D]
    symm
    rw [vp_prod_fact 5 ds]
    congr 1
    apply List.map_congr_left
    intro d hdmem
    exact (digit_consts d (hd d hdmem)).2.1.symm
  have ha2 : v2c - e2 = N.factorization 2 := by
    have hc2' : v2c = ds.sum.factorial.factorization 2 := by
      simpa [hS] using hc2
    have hNfac : N.factorization 2 =
        ds.sum.factorial.factorization 2 - D.factorization 2 := by
      dsimp only [N, D]
      rw [Nat.factorization_div (fact_prod_dvd ds)]
      simp
    rw [hNfac, hc2', hD2]
  have ha5 : v5c - e5 = N.factorization 5 := by
    have hc5' : v5c = ds.sum.factorial.factorization 5 := by
      simpa [hS] using hc5
    have hNfac : N.factorization 5 =
        ds.sum.factorial.factorization 5 - D.factorization 5 := by
      dsimp only [N, D]
      rw [Nat.factorization_div (fact_prod_dvd ds)]
      simp
    rw [hNfac, hc5', hD5]
  have h10dvdN : 10 ^ N.factorization 5 ∣ N := ⟨Nat.ofDigits 10 ds, hN_eq⟩
  have h2dvd10 : 2 ^ N.factorization 5 ∣ 10 ^ N.factorization 5 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    exact dvd_mul_right _ _
  have h2dvdN : 2 ^ N.factorization 5 ∣ N := dvd_trans h2dvd10 h10dvdN
  have hle : N.factorization 5 ≤ N.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (n := N)
      (k := N.factorization 5) hNne).mp h2dvdN
  have hnotlt : ¬ (v2c - e2 < v5c - e5) := by omega
  have hInv : (unit10 D * invD) % M = 1 := by
    dsimp only [D, invD]
    rw [unit10_prod_fact ds]
    rw [Nat.mul_mod_mod]
    exact prod_unit_inv_mod ds hd
  have hDN : D * N = Nat.factorial S := by
    dsimp only [D, N]
    rw [Nat.mul_div_cancel' (fact_prod_dvd ds)]
    rw [hS]
  have hUFac : unit10 (Nat.factorial S) = unit10 D * unit10 N := by
    rw [← hDN]
    exact unit10_mul D N
  have hUN : unit10 N % M = (uc * invD) % M := by
    have hstep : ((unit10 D * invD) * unit10 N) % M = unit10 N % M := by
      rw [Nat.mul_mod, hInv, Nat.one_mul, Nat.mod_mod]
    have hre : (unit10 D * invD) * unit10 N
        = (unit10 D * unit10 N) * invD := by ring
    calc
      unit10 N % M = ((unit10 D * invD) * unit10 N) % M := hstep.symm
      _ = ((unit10 D * unit10 N) * invD) % M := by rw [hre]
      _ = (unit10 (Nat.factorial S) * invD) % M := by rw [hUFac]
      _ = ((unit10 (Nat.factorial S) % M) * invD) % M := by
            rw [Nat.mod_mul_mod]
      _ = (uc * invD) % M := by rw [← hcU]
  have hNdec : N = 2 ^ N.factorization 2 * 5 ^ N.factorization 5 * unit10 N :=
    eq_pow_mul_unit10 N
  have hp2 : 2 ^ N.factorization 2
      = 2 ^ N.factorization 5 * 2 ^ (N.factorization 2 - N.factorization 5) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hp10 : (10 : ℕ) ^ N.factorization 5
      = 2 ^ N.factorization 5 * 5 ^ N.factorization 5 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  have hm_eq : Nat.ofDigits 10 ds
      = 2 ^ (N.factorization 2 - N.factorization 5) * unit10 N := by
    apply Nat.mul_left_cancel
      (show 0 < 2 ^ N.factorization 5 * 5 ^ N.factorization 5 by positivity)
    calc
      (2 ^ N.factorization 5 * 5 ^ N.factorization 5) * Nat.ofDigits 10 ds
          = 10 ^ N.factorization 5 * Nat.ofDigits 10 ds := by rw [hp10]
      _ = N := hN_eq.symm
      _ = 2 ^ N.factorization 2 * 5 ^ N.factorization 5 * unit10 N := hNdec
      _ = (2 ^ N.factorization 5 * 2 ^ (N.factorization 2 - N.factorization 5))
            * 5 ^ N.factorization 5 * unit10 N := by rw [hp2]
      _ = (2 ^ N.factorization 5 * 5 ^ N.factorization 5)
            * (2 ^ (N.factorization 2 - N.factorization 5) * unit10 N) := by ring
  have hr_eq : ((modPow 2 (N.factorization 2 - N.factorization 5) *
        ((uc * invD) % M)) % M) = Nat.ofDigits 10 ds % M := by
    calc
      ((modPow 2 (N.factorization 2 - N.factorization 5) *
          ((uc * invD) % M)) % M)
          = (((2 ^ (N.factorization 2 - N.factorization 5)) % M)
              * ((uc * invD) % M)) % M := by rw [modPow_eq]
      _ = (2 ^ (N.factorization 2 - N.factorization 5)
              * ((uc * invD) % M)) % M := by rw [Nat.mod_mul_mod]
      _ = (2 ^ (N.factorization 2 - N.factorization 5)
              * (unit10 N % M)) % M := by rw [← hUN]
      _ = (2 ^ (N.factorization 2 - N.factorization 5) * unit10 N) % M := by
            rw [Nat.mul_mod_mod]
      _ = Nat.ofDigits 10 ds % M := by rw [← hm_eq]
  have hfilter_sum : (Nat.digits 10
        ((modPow 2 (v2c - e2 - (v5c - e5)) * ((uc * invD) % M)) % M)).sum ≤ S := by
    rw [ha2, ha5, hr_eq]
    calc
      (Nat.digits 10 (Nat.ofDigits 10 ds % M)).sum
          ≤ (Nat.digits 10 (Nat.ofDigits 10 ds)).sum := digits_mod_M_sum_le _
      _ = ds.sum := sum_digits_ofDigits ds hd
      _ = S := hS
  have hnotgt : ¬ ((Nat.digits 10
        ((modPow 2 (v2c - e2 - (v5c - e5)) * ((uc * invD) % M)) % M)).sum > S) := by
    omega
  have hN_S : N = Nat.factorial S / D := by
    dsimp only [N]
    rw [hS]
  have hsum_dg : (Nat.digits 10 (Nat.factorial S / D)).sum = S := by
    rw [← hN_S, hsumN, hS]
  have hsq_dg : ((Nat.digits 10 (Nat.factorial S / D)).map (fun x => x * x)).sum = Q := by
    rw [← hN_S]
    exact hsqN
  change passF S v2c v5c uc D Q e2 e5 invD = false
  simp only [passF, if_neg hnotlt, if_neg hnotgt, if_pos hsum_dg, if_pos hsq_dg]

private def passNonMul (S s D E : ℕ) : Bool :=
  if E = targetE S ∧ s ≤ S ∧ (S - s) % 9 = 0 then
    if (Nat.digits 10 (Nat.factorial S /
        (D * (Nat.factorial 9) ^ ((S - s) / 9)))).sum = S then false else true
  else true

private lemma passNonMul_eq_false {S s D E : ℕ}
    (hE : E = targetE S) (hs : s ≤ S) (hdiv : (S - s) % 9 = 0)
    (hsum : (Nat.digits 10 (Nat.factorial S /
        (D * (Nat.factorial 9) ^ ((S - s) / 9)))).sum = S) :
    passNonMul S s D E = false := by
  have hcond : E = targetE S ∧ s ≤ S ∧ (S - s) % 9 = 0 := ⟨hE, hs, hdiv⟩
  dsimp only [passNonMul]
  rw [if_pos hcond]
  exact if_pos hsum

private def nonMulAt (i : ℕ) : Bool :=
  let S := i + 25
  if S % 9 = 0 then true
  else (pairs8 8 53 30).all fun z =>
    passNonMul S z.1 z.2.1 z.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem checked_nonmul : (List.range 29).all nonMulAt = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked27 :
    checkMulF (passF 27 23 6 83075481036516969) 9 27 1 0 0 0 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked36 :
    checkMulF (passF 36 34 8 255319657544493593) 9 36 1 0 0 0 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem checked45 :
    checkMulF (passF 45 41 10 975999350457345837) 9 45 1 0 0 0 1 = true := by
  decide +kernel

end OMA.R_oeis_a384955_R1_H1_R1_H1_R1

open OMA.R_oeis_a384955_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1_H1_R1.H2 := by
  intro ds hd h25 h54
  dsimp only
  intro heq
  let D : ℕ := (ds.map Nat.factorial).prod
  let N : ℕ := ds.sum.factorial / D
  have hN_eq : N = 10 ^ N.factorization 5 * Nat.ofDigits 10 ds := by
    dsimp [N, D]
    exact heq
  have hN_raw : ds.sum.factorial / (ds.map Nat.factorial).prod
      = 10 ^ (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 5
          * Nat.ofDigits 10 ds := by
    simpa [N, D] using hN_eq
  have hsumN : (Nat.digits 10 N).sum = ds.sum := by
    have h1 : (Nat.digits 10 N).sum
        = (Nat.digits 10 (Nat.ofDigits 10 ds)).sum := by
      rw [hN_eq]
      exact digits_ten_pow_mul_sum (Nat.ofDigits 10 ds) (N.factorization 5)
    rw [sum_digits_ofDigits ds hd] at h1
    exact h1
  have hsqN : ((Nat.digits 10 N).map (fun x => x * x)).sum
      = (ds.map (fun x => x * x)).sum := by
    have h1 : ((Nat.digits 10 N).map (fun x => x * x)).sum
        = ((Nat.digits 10 (Nat.ofDigits 10 ds)).map (fun x => x * x)).sum := by
      rw [hN_eq]
      exact digits_ten_pow_mul_sq (Nat.ofDigits 10 ds) (N.factorization 5)
    rw [sum_sq_digits_ofDigits ds hd] at h1
    exact h1
  have hmod : N ≡ ds.sum [MOD 9] := by
    have h := Nat.modEq_nine_digits_sum N
    simpa [hsumN] using h
  have hNpos : 0 < N := by
    dsimp [N, D]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (fact_prod_dvd ds))
      (Nat.pos_of_ne_zero (fact_prod_ne_zero ds))
  have hNne : N ≠ 0 := hNpos.ne'
  by_cases h9 : 9 ∣ ds.sum
  · obtain ⟨k, hk⟩ := h9
    have hS_cases : ds.sum = 27 ∨ ds.sum = 36 ∨ ds.sum = 45 := by omega
    rcases hS_cases with h27 | h36 | h45
    · have hle9 : ∀ x ∈ ds, x ≤ 9 := by
        intro x hx
        have hx10 := hd x hx
        omega
      have hchk := checkMulF_spec (passF 27 23 6 83075481036516969)
        9 27 1 0 0 0 1 ds hle9 h27 (by decide : 1 < M) checked27
      have hpass : passF 27 23 6 83075481036516969
          ((ds.map Nat.factorial).prod) ((ds.map (fun x => x * x)).sum)
          ((ds.map v2F).sum) ((ds.map v5F).sum)
          (((ds.map invF).prod) % M) = true := by
        simpa [Nat.mul_one, Nat.zero_add, Nat.one_mul] using hchk
      have hfalse := passF_false ds hd 27 23 6 83075481036516969 h27
        const_27.1 const_27.2.1 const_27.2.2 hN_raw
      rw [hfalse] at hpass
      cases hpass
    · have hle9 : ∀ x ∈ ds, x ≤ 9 := by
        intro x hx
        have hx10 := hd x hx
        omega
      have hchk := checkMulF_spec (passF 36 34 8 255319657544493593)
        9 36 1 0 0 0 1 ds hle9 h36 (by decide : 1 < M) checked36
      have hpass : passF 36 34 8 255319657544493593
          ((ds.map Nat.factorial).prod) ((ds.map (fun x => x * x)).sum)
          ((ds.map v2F).sum) ((ds.map v5F).sum)
          (((ds.map invF).prod) % M) = true := by
        simpa [Nat.mul_one, Nat.zero_add, Nat.one_mul] using hchk
      have hfalse := passF_false ds hd 36 34 8 255319657544493593 h36
        const_36.1 const_36.2.1 const_36.2.2 hN_raw
      rw [hfalse] at hpass
      cases hpass
    · have hle9 : ∀ x ∈ ds, x ≤ 9 := by
        intro x hx
        have hx10 := hd x hx
        omega
      have hchk := checkMulF_spec (passF 45 41 10 975999350457345837)
        9 45 1 0 0 0 1 ds hle9 h45 (by decide : 1 < M) checked45
      have hpass : passF 45 41 10 975999350457345837
          ((ds.map Nat.factorial).prod) ((ds.map (fun x => x * x)).sum)
          ((ds.map v2F).sum) ((ds.map v5F).sum)
          (((ds.map invF).prod) % M) = true := by
        simpa [Nat.mul_one, Nat.zero_add, Nat.one_mul] using hchk
      have hfalse := passF_false ds hd 45 41 10 975999350457345837 h45
        const_45.1 const_45.2.1 const_45.2.2 hN_raw
      rw [hfalse] at hpass
      cases hpass
  · have hSmod9 : ds.sum % 9 ≠ 0 := by
      intro h
      exact h9 (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hv : N.factorization 3 = vGuess ds.sum :=
      v3_eq_guess N ds.sum hNne hmod h9
    have hEeq : (ds.map exc3).sum = targetE ds.sum := by
      have hk := kummer3 ds
      change 2 * N.factorization 3 + t3 ds.sum = (ds.map t3).sum at hk
      rw [hv] at hk
      have he := exc3_sum ds hd
      dsimp only [targetE]
      omega
    obtain ⟨low, c, hl, hs, hp, he⟩ := separate8 ds 8 (fun x hx => by
      have hx10 := hd x hx
      omega)
    have h9exc : exc3 9 = 0 := by decide
    have hElow : (low.map exc3).sum = targetE ds.sum := by
      have he' : (ds.map exc3).sum = (low.map exc3).sum := by
        rw [he, h9exc, Nat.mul_zero, Nat.add_zero]
      rw [← he']
      exact hEeq
    have hlowS : low.sum ≤ 53 := by omega
    have hS53 : ds.sum ≤ 53 := by omega
    have hE30 : (low.map exc3).sum ≤ 30 := by
      rw [hElow]
      exact targetE_le_30 h25 hS53
    have hmemLow := in_pairs8 low 53 30 hl hlowS hE30
    have hrange : ds.sum - 25 ∈ List.range 29 :=
      List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp checked_nonmul (ds.sum - 25) hrange
    have hsub25 : ds.sum - 25 + 25 = ds.sum := by omega
    unfold nonMulAt at hall
    rw [hsub25] at hall
    rw [if_neg hSmod9] at hall
    have hpass := List.all_eq_true.mp hall
      (low.sum, (low.map Nat.factorial).prod, (low.map exc3).sum) hmemLow
    have hlow_le : low.sum ≤ ds.sum := by omega
    have hdiff : ds.sum - low.sum = c * 9 := by omega
    have hdiv : (ds.sum - low.sum) % 9 = 0 := by
      rw [hdiff, Nat.mul_comm c 9]
      exact Nat.mul_mod_right 9 c
    have hcdiv : (ds.sum - low.sum) / 9 = c := by
      rw [hdiff, Nat.mul_comm c 9]
      exact Nat.mul_div_right c (by decide : 0 < 9)
    have hsumPass : (Nat.digits 10 (Nat.factorial ds.sum /
        ((low.map Nat.factorial).prod * (Nat.factorial 9) ^
          ((ds.sum - low.sum) / 9)))).sum = ds.sum := by
      rw [hcdiv]
      have hNeq : ds.sum.factorial /
          ((low.map Nat.factorial).prod * (Nat.factorial 9) ^ c) = N := by
        dsimp [N, D]
        rw [hp]
      rw [hNeq]
      exact hsumN
    have hfalse : passNonMul ds.sum low.sum (low.map Nat.factorial).prod
        (low.map exc3).sum = false :=
      passNonMul_eq_false hElow hlow_le hdiv hsumPass
    rw [hfalse] at hpass
    cases hpass
