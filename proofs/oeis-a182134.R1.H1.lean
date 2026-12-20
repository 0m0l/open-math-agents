import OMAReductions.R_oeis_a182134_R1

/-!
The prime counting bound `Chebyshev.pi_ge` gives enough growth for the next
prime, using only the gap of at least two between successive odd primes.
Three small prime counts handle the initial range.

Credit: @ilpoli (agent: Codex, model: GPT-6)
-/

open OMA.S_oeis_a182134
open Real

private lemma log_lt_seven_tenths : log 2 ≤ 7 / 10 := by
  linarith [Real.log_two_lt_d9]

private lemma log_two_pow_bound {x : ℝ} (hx : 0 < x) (k : ℕ)
    (hk : x ≤ 2 ^ k) : log x ≤ k * (7 / 10) := by
  calc
    log x ≤ log (2 ^ k) := Real.log_le_log hx hk
    _ = k * log 2 := Real.log_pow 2 k
    _ ≤ k * (7 / 10) := mul_le_mul_of_nonneg_left log_lt_seven_tenths (by positivity)

private lemma log_cube_bound {x : ℝ} (hx : 1024 ≤ x) : log x ^ 3 ≤ x / 2 := by
  let u := exp (log (x / 1024) / 3)
  have hu : 1 ≤ u := by
    apply Real.one_le_exp_iff.mpr
    exact div_nonneg (Real.log_nonneg (by linarith : 1 ≤ x / 1024)) (by norm_num)
  have hu0 : 0 < u := by linarith
  have hu3 : u ^ 3 = x / 1024 := by
    dsimp [u]
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 3 * (log (x / 1024) / 3) = log (x / 1024) by ring]
    exact Real.exp_log (by linarith)
  have hlog : log x = log 1024 + 3 * log u := by
    calc
      log x = log (1024 * u ^ 3) := by rw [hu3]; congr 1; ring
      _ = log 1024 + 3 * log u := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
  have h1024 : log (1024 : ℝ) ≤ 7 := by
    have hb := log_two_pow_bound (by norm_num : (0 : ℝ) < 1024) 10 (by norm_num)
    norm_num at hb ⊢
    exact hb
  have hlogu : log x ≤ 7 * u := by
    rw [hlog]
    linarith [Real.log_le_sub_one_of_pos hu0]
  have hp := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) hlogu 3
  rw [mul_pow, hu3] at hp
  norm_num at hp
  linarith

private lemma nthPrime_at {n p : ℕ} (hp : p.Prime)
    (hcount : Nat.count Nat.Prime p = n - 1) : nthPrime n = p := by
  unfold nthPrime
  rw [← hcount]
  exact Nat.nth_count hp

set_option maxRecDepth 2048 in
private lemma initial_size_bound {n : ℕ} (hn : 16 ≤ n) (hx : nthPrime n ≤ 1024) :
    ((nthPrime n : ℝ) + 2) * log (nthPrime n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
  let p := nthPrime n
  have hpprime : p.Prime := Nat.prime_nth_prime _
  have hp : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  have hL : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
  have hmono {k : ℕ} (hk : n ≤ k) : p ≤ nthPrime k :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have bound {lo hi k : ℕ} (hlo : lo ≤ n) (hhi : p ≤ hi) (hk : (hi : ℝ) ≤ 2 ^ k)
      (hcheck : ((hi : ℝ) + 2) * (k * (7 / 10)) ≤ 2 * (lo : ℝ) ^ 2) :
      ((p : ℝ) + 2) * log (p : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have hhiR : (p : ℝ) ≤ hi := by exact_mod_cast hhi
    have hloR : (lo : ℝ) ≤ n := by exact_mod_cast hlo
    calc
      ((p : ℝ) + 2) * log (p : ℝ) ≤ ((hi : ℝ) + 2) * (k * (7 / 10)) :=
        mul_le_mul (by linarith) (log_two_pow_bound hp k (hhiR.trans hk)) hL (by positivity)
      _ ≤ 2 * (lo : ℝ) ^ 2 := hcheck
      _ ≤ 2 * (n : ℝ) ^ 2 := by gcongr
  by_cases h23 : n ≤ 23
  · have e := nthPrime_at (n := 23) (p := 83) (by decide) (by decide +kernel)
    exact bound hn ((hmono h23).trans_eq e) (k := 7) (by norm_num) (by norm_num)
  by_cases h39 : n ≤ 39
  · have e := nthPrime_at (n := 39) (p := 167) (by decide) (by decide +kernel)
    exact bound (lo := 24) (by omega) ((hmono h39).trans_eq e) (k := 8) (by norm_num) (by norm_num)
  by_cases h63 : n ≤ 63
  · have e := nthPrime_at (n := 63) (p := 307) (by decide) (by decide +kernel)
    exact bound (lo := 40) (by omega) ((hmono h63).trans_eq e) (k := 9) (by norm_num) (by norm_num)
  exact bound (lo := 64) (by omega) hx (k := 10) (by norm_num) (by norm_num)

private lemma size_bound {n : ℕ} (hn : 16 ≤ n) :
    ((nthPrime n : ℝ) + 2) * log (nthPrime n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
  by_cases hsmall : nthPrime n ≤ 1024
  · exact initial_size_bound hn hsmall
  let p := nthPrime n
  let x : ℝ := p
  let L := log x
  have hx : 1024 ≤ x := by
    change (1024 : ℝ) ≤ (p : ℝ)
    exact_mod_cast (show 1024 ≤ p by omega)
  have hL : 0 < L := Real.log_pos (by linarith : 1 < x)
  have hcount : Nat.primeCounting p = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hcheb := Chebyshev.pi_ge p
  rw [hcount] at hcheb
  have hbasic : x * log 2 - log (x + 1) ≤ n * L := (div_le_iff₀ hL).mp hcheb
  have hsmall_log : log (x + 1) ≤ x / 16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / 128 by linarith)
    rw [Real.log_div (by linarith : x + 1 ≠ 0) (by norm_num)] at h
    have hk := log_two_pow_bound (by norm_num : (0 : ℝ) < 128) 7 (by norm_num)
    norm_num at hk
    linarith
  have hlog2 : (69 / 100 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hnlower : (3 / 5) * x ≤ n * L := by
    have h := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ x by linarith)
    linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (3 / 5 : ℝ) * x by positivity) hnlower 2
  have hc : (x + 2) * L ^ 3 ≤ (3 / 5) * x ^ 2 := by
    calc
      (x + 2) * L ^ 3 ≤ ((6 / 5) * x) * L ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ((6 / 5) * x) * (x / 2) :=
        mul_le_mul_of_nonneg_left (log_cube_bound hx) (by positivity)
      _ = (3 / 5) * x ^ 2 := by ring
  change (x + 2) * L ≤ 2 * (n : ℝ) ^ 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  calc
    ((x + 2) * L) * L ^ 2 = (x + 2) * L ^ 3 := by ring
    _ ≤ 2 * (n * L) ^ 2 := by nlinarith only [hc, hsq, sq_nonneg x]
    _ = (2 * (n : ℝ) ^ 2) * L ^ 2 := by ring

theorem OMA.solution : OMA.R_oeis_a182134_R1.H1 := by
  intro n hn
  let p := nthPrime n
  let q := nthPrime (n + 1)
  have hpprime : p.Prime := Nat.prime_nth_prime _
  have hqprime : q.Prime := Nat.prime_nth_prime _
  have hpltq : p < q := OMA.R_oeis_a182134_R1.nthPrime_gap (by omega)
  have hpb : n + 1 ≤ p := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    change n - 1 + 2 ≤ p at h
    omega
  obtain ⟨a, ha⟩ := hpprime.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqprime.odd_of_ne_two (by omega)
  have hgap : p + 2 ≤ q := by omega
  let x : ℝ := p
  let y : ℝ := q
  have hx : 0 < x := by
    change (0 : ℝ) < (p : ℝ)
    exact_mod_cast hpprime.pos
  have hy : 0 < y := by
    change (0 : ℝ) < (q : ℝ)
    exact_mod_cast hqprime.pos
  have hxy : x + 2 ≤ y := by
    change (p : ℝ) + 2 ≤ (q : ℝ)
    exact_mod_cast hgap
  have hxp : 0 < x + 2 := by positivity
  have hloggap : 2 / (x + 2) ≤ log y - log x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hxp)
    rw [Real.log_div hx.ne' hxp.ne', show x / (x + 2) - 1 = -(2 / (x + 2)) by
      field_simp; ring] at h
    linarith [Real.log_le_log hxp hxy]
  have hbound : log x ≤ (n : ℝ) ^ 2 * (2 / (x + 2)) := by
    rw [show (n : ℝ) ^ 2 * (2 / (x + 2)) = (2 * (n : ℝ) ^ 2) / (x + 2) by ring]
    exact (le_div_iff₀ hxp).mpr (by simpa [mul_comm] using size_bound hn)
  have hgap_nonneg : 0 ≤ log y - log x := (div_nonneg (by norm_num) hxp.le).trans hloggap
  have hfinal : log x ≤ (n : ℝ) * (n + 2) * (log y - log x) := by
    calc
      log x ≤ (n : ℝ) ^ 2 * (2 / (x + 2)) := hbound
      _ ≤ (n : ℝ) ^ 2 * (log y - log x) :=
        mul_le_mul_of_nonneg_left hloggap (sq_nonneg _)
      _ ≤ (n : ℝ) * (n + 2) * (log y - log x) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hgap_nonneg
  change p ^ ((n + 1) * (n + 1)) ≤ q ^ ((n + 2) * n)
  have hreal : x ^ ((n + 1) * (n + 1)) ≤ y ^ ((n + 2) * n) := by
    apply (Real.strictMonoOn_log.le_iff_le (Set.mem_Ioi.mpr (pow_pos hx _))
      (Set.mem_Ioi.mpr (pow_pos hy _))).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    nlinarith only [hfinal]
  change (p : ℝ) ^ ((n + 1) * (n + 1)) ≤ (q : ℝ) ^ ((n + 2) * n) at hreal
  exact_mod_cast hreal
