import OMAReductions.R_Erdos647_erdos_647_R5

/-!
# Proof of Step H1 for `Erdos647.erdos_647.R5`

We prove `(σ 0 m) ^ 4 ≤ 9 ^ 4 * m` (`6561 * m`) for every `m : ℕ` by multiplicative
prime-power factorization:
- For every prime `p ≥ 17` and every `e : ℕ`, `(e + 1) ^ 4 ≤ p ^ e` (`(e + 1) ^ 4 ≤ 16 ^ e ≤ p ^ e`).
- On the six primes `{2, 3, 5, 7, 11, 13}`, exact integer bounds hold for all `e : ℕ`:
  * `2 * (e + 1) ^ 4 ≤ 81 * 2 ^ e`
  * `27 * (e + 1) ^ 4 ≤ 256 * 3 ^ e`
  * `25 * (e + 1) ^ 4 ≤ 81 * 5 ^ e`
  * `7 * (e + 1) ^ 4 ≤ 16 * 7 ^ e`
  * `11 * (e + 1) ^ 4 ≤ 16 * 11 ^ e`
  * `13 * (e + 1) ^ 4 ≤ 16 * 13 ^ e`
Multiplying over `m.primeFactors` gives
`1351350 * (σ 0 m) ^ 4 ≤ 6879707136 * m ≤ 8866207350 * m = 1351350 * (9 ^ 4 * m)`.
-/

namespace OMA.Erdos647R5H1

open ArithmeticFunction.sigma

def capNum (p : ℕ) : ℕ :=
  if p = 2 then 81
  else if p = 3 then 256
  else if p = 5 then 81
  else if p = 7 then 16
  else if p = 11 then 16
  else if p = 13 then 16
  else 1

def capDen (p : ℕ) : ℕ :=
  if p = 2 then 2
  else if p = 3 then 27
  else if p = 5 then 25
  else if p = 7 then 7
  else if p = 11 then 11
  else if p = 13 then 13
  else 1

private lemma succ_pow_four_le_sixteen_pow (e : ℕ) : (e + 1) ^ 4 ≤ 16 ^ e := by
  have h2 : e + 1 ≤ 2 ^ e := e.lt_two_pow_self
  calc
    (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left h2 4
    _ = (2 ^ 4) ^ e := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 16 ^ e := by norm_num

private lemma poly_step_2 (k : ℕ) : (k + 8 + 1) ^ 4 ≤ 2 * (k + 8) ^ 4 := by
  have h1 : (k + 8 + 1) ^ 4 + (k ^ 4 + 28 * k ^ 3 + 282 * k ^ 2 + 1180 * k + 1631) =
      2 * (k + 8) ^ 4 := by ring
  omega

private lemma poly_step_3 (k : ℕ) : (k + 4 + 1) ^ 4 ≤ 3 * (k + 4) ^ 4 := by
  have h1 : (k + 4 + 1) ^ 4 + (2 * k ^ 4 + 28 * k ^ 3 + 138 * k ^ 2 + 268 * k + 143) =
      3 * (k + 4) ^ 4 := by ring
  omega

private lemma poly_step_5 (k : ℕ) : (k + 3 + 1) ^ 4 ≤ 5 * (k + 3) ^ 4 := by
  have h1 : (k + 3 + 1) ^ 4 + (4 * k ^ 4 + 44 * k ^ 3 + 174 * k ^ 2 + 284 * k + 149) =
      5 * (k + 3) ^ 4 := by ring
  omega

private lemma poly_step_7 (k : ℕ) : (k + 2 + 1) ^ 4 ≤ 7 * (k + 2) ^ 4 := by
  have h1 : (k + 2 + 1) ^ 4 + (6 * k ^ 4 + 44 * k ^ 3 + 114 * k ^ 2 + 116 * k + 31) =
      7 * (k + 2) ^ 4 := by ring
  omega

private lemma poly_step_11 (k : ℕ) : (k + 2 + 1) ^ 4 ≤ 11 * (k + 2) ^ 4 := by
  exact le_trans (poly_step_7 k) (Nat.mul_le_mul_right _ (by decide))

private lemma poly_step_13 (k : ℕ) : (k + 2 + 1) ^ 4 ≤ 13 * (k + 2) ^ 4 := by
  exact le_trans (poly_step_7 k) (Nat.mul_le_mul_right _ (by decide))

private lemma bound_p2 (e : ℕ) : 2 * (e + 1) ^ 4 ≤ 81 * 2 ^ e := by
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have ih : 2 * (k + 8) ^ 4 ≤ 81 * 2 ^ (k + 7) := bound_p2 (k + 7)
    calc
      2 * (k + 8 + 1) ^ 4 ≤ 2 * (2 * (k + 8) ^ 4) := Nat.mul_le_mul_left 2 (poly_step_2 k)
      _ ≤ 2 * (81 * 2 ^ (k + 7)) := Nat.mul_le_mul_left 2 ih
      _ = 81 * 2 ^ (k + 8) := by ring

private lemma bound_p3 (e : ℕ) : 27 * (e + 1) ^ 4 ≤ 256 * 3 ^ e := by
  match e with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    have ih : 27 * (k + 4) ^ 4 ≤ 256 * 3 ^ (k + 3) := bound_p3 (k + 3)
    calc
      27 * (k + 4 + 1) ^ 4 ≤ 27 * (3 * (k + 4) ^ 4) := Nat.mul_le_mul_left 27 (poly_step_3 k)
      _ = 3 * (27 * (k + 4) ^ 4) := by ring
      _ ≤ 3 * (256 * 3 ^ (k + 3)) := Nat.mul_le_mul_left 3 ih
      _ = 256 * 3 ^ (k + 4) := by ring

private lemma bound_p5 (e : ℕ) : 25 * (e + 1) ^ 4 ≤ 81 * 5 ^ e := by
  match e with
  | 0 | 1 | 2 => decide
  | k + 3 =>
    have ih : 25 * (k + 3) ^ 4 ≤ 81 * 5 ^ (k + 2) := bound_p5 (k + 2)
    calc
      25 * (k + 3 + 1) ^ 4 ≤ 25 * (5 * (k + 3) ^ 4) := Nat.mul_le_mul_left 25 (poly_step_5 k)
      _ = 5 * (25 * (k + 3) ^ 4) := by ring
      _ ≤ 5 * (81 * 5 ^ (k + 2)) := Nat.mul_le_mul_left 5 ih
      _ = 81 * 5 ^ (k + 3) := by ring

private lemma bound_p7 (e : ℕ) : 7 * (e + 1) ^ 4 ≤ 16 * 7 ^ e := by
  match e with
  | 0 | 1 => decide
  | k + 2 =>
    have ih : 7 * (k + 2) ^ 4 ≤ 16 * 7 ^ (k + 1) := bound_p7 (k + 1)
    calc
      7 * (k + 2 + 1) ^ 4 ≤ 7 * (7 * (k + 2) ^ 4) := Nat.mul_le_mul_left 7 (poly_step_7 k)
      _ ≤ 7 * (16 * 7 ^ (k + 1)) := Nat.mul_le_mul_left 7 ih
      _ = 16 * 7 ^ (k + 2) := by ring

private lemma bound_p11 (e : ℕ) : 11 * (e + 1) ^ 4 ≤ 16 * 11 ^ e := by
  match e with
  | 0 | 1 => decide
  | k + 2 =>
    have ih : 11 * (k + 2) ^ 4 ≤ 16 * 11 ^ (k + 1) := bound_p11 (k + 1)
    calc
      11 * (k + 2 + 1) ^ 4 ≤ 11 * (11 * (k + 2) ^ 4) := Nat.mul_le_mul_left 11 (poly_step_11 k)
      _ ≤ 11 * (16 * 11 ^ (k + 1)) := Nat.mul_le_mul_left 11 ih
      _ = 16 * 11 ^ (k + 2) := by ring

private lemma bound_p13 (e : ℕ) : 13 * (e + 1) ^ 4 ≤ 16 * 13 ^ e := by
  match e with
  | 0 | 1 => decide
  | k + 2 =>
    have ih : 13 * (k + 2) ^ 4 ≤ 16 * 13 ^ (k + 1) := bound_p13 (k + 1)
    calc
      13 * (k + 2 + 1) ^ 4 ≤ 13 * (13 * (k + 2) ^ 4) := Nat.mul_le_mul_left 13 (poly_step_13 k)
      _ ≤ 13 * (16 * 13 ^ (k + 1)) := Nat.mul_le_mul_left 13 ih
      _ = 16 * 13 ^ (k + 2) := by ring

private lemma prime_pow_cap {p : ℕ} (hp : p.Prime) (e : ℕ) :
    capDen p * (e + 1) ^ 4 ≤ capNum p * p ^ e := by
  by_cases h2 : p = 2
  · subst h2; simpa [capDen, capNum] using bound_p2 e
  by_cases h3 : p = 3
  · subst h3; simpa [capDen, capNum] using bound_p3 e
  by_cases h5 : p = 5
  · subst h5; simpa [capDen, capNum] using bound_p5 e
  by_cases h7 : p = 7
  · subst h7; simpa [capDen, capNum] using bound_p7 e
  by_cases h11 : p = 11
  · subst h11; simpa [capDen, capNum] using bound_p11 e
  by_cases h13 : p = 13
  · subst h13; simpa [capDen, capNum] using bound_p13 e
  have hp17 : 17 ≤ p := by
    by_contra! hlt
    interval_cases p <;> simp_all
    all_goals revert hp; decide
  have hden : capDen p = 1 := by simp [capDen, h2, h3, h5, h7, h11, h13]
  have hnum : capNum p = 1 := by simp [capNum, h2, h3, h5, h7, h11, h13]
  rw [hden, hnum, one_mul, one_mul]
  exact (succ_pow_four_le_sixteen_pow e).trans (Nat.pow_le_pow_left (by omega) e)

private def smallSix : Finset ℕ := {2, 3, 5, 7, 11, 13}

private lemma capDen_eq_one_of_notMem {p : ℕ} (h : p ∉ smallSix) : capDen p = 1 := by
  simp only [smallSix, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rcases h with ⟨h2, h3, h5, h7, h11, h13⟩
  simp [capDen, h2, h3, h5, h7, h11, h13]

private lemma capNum_eq_one_of_notMem {p : ℕ} (h : p ∉ smallSix) : capNum p = 1 := by
  simp only [smallSix, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rcases h with ⟨h2, h3, h5, h7, h11, h13⟩
  simp [capNum, h2, h3, h5, h7, h11, h13]

private lemma capDen_pos (p : ℕ) : 0 < capDen p := by
  unfold capDen
  split_ifs <;> decide

private lemma prod_cap_bound (S : Finset ℕ) :
    (∏ p ∈ S \ smallSix, capDen p) = 1 ∧ (∏ p ∈ S \ smallSix, capNum p) = 1 := by
  constructor
  · refine Finset.prod_eq_one (fun p hp => capDen_eq_one_of_notMem ?_)
    exact (Finset.mem_sdiff.mp hp).2
  · refine Finset.prod_eq_one (fun p hp => capNum_eq_one_of_notMem ?_)
    exact (Finset.mem_sdiff.mp hp).2

private lemma envelope_subset {T : Finset ℕ} (hsub : T ⊆ smallSix) :
    (∏ p ∈ T, capNum p) ≤ 9 ^ 4 * (∏ p ∈ T, capDen p) := by
  have hcompl : (∏ p ∈ smallSix \ T, capDen p) ≤ (∏ p ∈ smallSix \ T, capNum p) := by
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hmem : p ∈ smallSix := (Finset.mem_sdiff.mp hp).1
    simp only [smallSix, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hden_pos : 0 < ∏ p ∈ smallSix \ T, capDen p :=
    Finset.prod_pos (fun p _ => capDen_pos p)
  have hmul_num : (∏ p ∈ T, capNum p) * (∏ p ∈ smallSix \ T, capNum p) =
      ∏ p ∈ smallSix, capNum p := by
    rw [mul_comm]
    exact Finset.prod_sdiff hsub
  have hmul_den : (∏ p ∈ T, capDen p) * (∏ p ∈ smallSix \ T, capDen p) =
      ∏ p ∈ smallSix, capDen p := by
    rw [mul_comm]
    exact Finset.prod_sdiff hsub
  have hfull : (∏ p ∈ smallSix, capNum p) ≤ 9 ^ 4 * (∏ p ∈ smallSix, capDen p) := by decide
  have hchain : (∏ p ∈ T, capNum p) * (∏ p ∈ smallSix \ T, capDen p) ≤
      (9 ^ 4 * ∏ p ∈ T, capDen p) * (∏ p ∈ smallSix \ T, capDen p) := by
    calc
      (∏ p ∈ T, capNum p) * (∏ p ∈ smallSix \ T, capDen p)
        ≤ (∏ p ∈ T, capNum p) * (∏ p ∈ smallSix \ T, capNum p) :=
          Nat.mul_le_mul_left _ hcompl
      _ = ∏ p ∈ smallSix, capNum p := hmul_num
      _ ≤ 9 ^ 4 * (∏ p ∈ smallSix, capDen p) := hfull
      _ = (9 ^ 4 * ∏ p ∈ T, capDen p) * (∏ p ∈ smallSix \ T, capDen p) := by
          rw [← hmul_den, mul_assoc]
  exact Nat.le_of_mul_le_mul_right hchain hden_pos

end OMA.Erdos647R5H1

open ArithmeticFunction.sigma OMA.Erdos647R5H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5.H1 := by
  intro m
  by_cases hm0 : m = 0
  · simp [hm0]
  let S := m.primeFactors
  let e := m.factorization
  have hfact : ∏ p ∈ S, p ^ e p = m := (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hsig : σ 0 m = ∏ p ∈ S, (e p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm0]
  have hpow4 : (σ 0 m) ^ 4 = ∏ p ∈ S, (e p + 1) ^ 4 := by
    rw [hsig, Finset.prod_pow]
  have hprod_ineq :
      (∏ p ∈ S, capDen p) * (∏ p ∈ S, (e p + 1) ^ 4) ≤
        (∏ p ∈ S, capNum p) * (∏ p ∈ S, p ^ e p) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun p hp => prime_pow_cap (Nat.prime_of_mem_primeFactors hp) (e p))
  rw [← hpow4, hfact] at hprod_ineq
  let T := S ∩ smallSix
  have hST_den : ∏ p ∈ S, capDen p = ∏ p ∈ T, capDen p := by
    have hsplit := (Finset.prod_sdiff (Finset.inter_subset_left : T ⊆ S) (f := capDen)).symm
    have hdiff : S \ T = S \ smallSix := by ext x; simp [T]
    rw [hdiff, (prod_cap_bound S).1, one_mul] at hsplit
    exact hsplit
  have hST_num : ∏ p ∈ S, capNum p = ∏ p ∈ T, capNum p := by
    have hsplit := (Finset.prod_sdiff (Finset.inter_subset_left : T ⊆ S) (f := capNum)).symm
    have hdiff : S \ T = S \ smallSix := by ext x; simp [T]
    rw [hdiff, (prod_cap_bound S).2, one_mul] at hsplit
    exact hsplit
  rw [hST_den, hST_num] at hprod_ineq
  have henv := envelope_subset (Finset.inter_subset_right : T ⊆ smallSix)
  have hden_pos : 0 < ∏ p ∈ T, capDen p := Finset.prod_pos (fun p _ => capDen_pos p)
  have hfinal : (∏ p ∈ T, capDen p) * (σ 0 m) ^ 4 ≤ (∏ p ∈ T, capDen p) * (9 ^ 4 * m) := by
    calc
      (∏ p ∈ T, capDen p) * (σ 0 m) ^ 4
        ≤ (∏ p ∈ T, capNum p) * m := hprod_ineq
      _ ≤ (9 ^ 4 * ∏ p ∈ T, capDen p) * m := Nat.mul_le_mul_right m henv
      _ = (∏ p ∈ T, capDen p) * (9 ^ 4 * m) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal hden_pos
