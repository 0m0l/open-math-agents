import OMAReductions.R_oeis_a401365_R1

/-! A block certificate for the partial sums through 100000. -/

open OMA.S_oeis_a401365

namespace A401365Certificate

private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
      if n < d * d then n else if n % d = 0 then d else trial n fuel (d + 2)

private theorem trial_eq (n fuel d : ℕ) (h : n < (d + 2 * fuel) * (d + 2 * fuel)) :
    trial n fuel d = Nat.minFacAux n d := by
  induction fuel generalizing d with
  | zero => rw [trial, Nat.minFacAux, if_pos (by simpa using h)]
  | succ fuel ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> try rfl
    exact ih (d + 2) (by
      have e : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
      simpa only [e] using h)

private def leastFactor (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else trial n (n + 1) 3

private theorem leastFactor_eq (n : ℕ) : leastFactor n = n.minFac := by
  rw [leastFactor, Nat.minFac_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs
  · rfl
  · apply trial_eq
    nlinarith [Nat.zero_le n, Nat.zero_le (n * n)]

private def factorCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n < 2 then 0 else 1 + factorCount fuel (n / leastFactor n)

private theorem factorCount_eq (fuel n : ℕ) (h : n ≤ fuel) :
    factorCount fuel n = (Nat.primeFactorsList n).length := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [factorCount]
  | succ fuel ih =>
    rcases n with _ | _ | n
    · simp [factorCount]
    · simp [factorCount]
    · rw [factorCount, if_neg (by omega), leastFactor_eq, Nat.primeFactorsList]
      have hmin : 1 < (n + 2).minFac := (Nat.minFac_prime (by omega)).one_lt
      have hdiv : (n + 2) / (n + 2).minFac < n + 2 := Nat.div_lt_self (by omega) hmin
      rw [ih ((n + 2) / (n + 2).minFac) (by omega)]
      simp only [List.length_cons, Nat.add_comm 1]

private theorem neg_pow_mod (k : ℕ) : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by
  conv_lhs => rw [show k = k % 2 + 2 * (k / 2) by omega, pow_add, pow_mul]
  norm_num

private def term (k : ℕ) : ℤ :=
  if k % 2 = 0 then 0 else
    (-1 : ℤ) ^ ((k - factorCount k k) % 2) * chi k

private theorem sum_succ (n : ℕ) : S (n + 1) = S n + term (n + 1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  by_cases h : (n + 1) % 2 = 0
  · have h1 : (n + 1) % 4 ≠ 1 := by omega
    have h3 : (n + 1) % 4 ≠ 3 := by omega
    simp [term, h, chi, h1, h3]
  · simp only [term, if_neg h, factorCount_eq _ _ le_rfl, ← neg_pow_mod]

/-- Return the last sum only when every new sum is negative. -/
private def scan : ℕ → ℕ → ℤ → Option ℤ
  | 0, _, acc => some acc
  | len + 1, start, acc =>
      let next := acc + term (start + 1)
      if next < 0 then scan len (start + 1) next else none

private theorem scan_sound {len start : ℕ} {last : ℤ}
    (h : scan len start (S start) = some last) :
    S (start + len) = last ∧ ∀ n : ℕ, start < n → n ≤ start + len → S n < 0 := by
  induction len generalizing start with
  | zero =>
    exact ⟨by simpa [scan] using h, fun n hn hb => by omega⟩
  | succ len ih =>
    rw [scan, ← sum_succ] at h
    split at h
    next hneg =>
      obtain ⟨heq, hrest⟩ := ih h
      refine ⟨?_, ?_⟩
      · rw [show start + (len + 1) = (start + 1) + len by omega]
        exact heq
      · intro n hn hb
        by_cases he : n = start + 1
        · simpa [he] using hneg
        · exact hrest n (by omega) (by omega)
    next => contradiction

/-- The starting sums for blocks of length 1000, together with the final sum. -/
private def checkpoints : List ℤ :=
  [0, -26, -48, -26, -42, -56, -88, -86, -36, -32,
   -36, -72, -100, -84, -104, -124, -132, -152, -170, -160,
   -92, -100, -102, -108, -74, -100, -54, -28, -42, -66,
   -98, -84, -102, -116, -116, -118, -162, -180, -178, -188,
   -214, -230, -242, -248, -222, -244, -222, -242, -224, -252,
   -250, -282, -266, -238, -216, -186, -170, -182, -134, -138,
   -102, -82, -108, -148, -158, -174, -146, -152, -152, -178,
   -182, -154, -134, -124, -164, -162, -134, -172, -170, -134,
   -132, -122, -116, -128, -128, -124, -108, -110, -110, -114,
   -112, -164, -158, -138, -162, -138, -176, -202, -206, -206,
   -220]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem certified (b : ℕ) (hb : b < 100) :
    scan 1000 (b * 1000) (checkpoints[b]?.getD 0) =
      some (checkpoints[b + 1]?.getD 0) := by
  interval_cases b <;> decide +kernel

private theorem endpoint (b : ℕ) (hb : b ≤ 100) :
    S (b * 1000) = checkpoints[b]?.getD 0 := by
  induction b with
  | zero => simp [S, checkpoints]
  | succ b ih =>
    have h := certified b (by omega)
    rw [← ih (by omega)] at h
    rw [show (b + 1) * 1000 = b * 1000 + 1000 by omega]
    exact (scan_sound h).1

theorem finite_negative (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 100000) : S n < 0 := by
  let b := (n - 1) / 1000
  have hb : b < 100 := by dsimp [b]; omega
  have h := certified b hb
  rw [← endpoint b hb.le] at h
  exact (scan_sound h).2 n (by dsimp [b]; omega) (by dsimp [b]; omega)

end A401365Certificate

theorem OMA.solution : OMA.R_oeis_a401365_R1.H1 :=
  A401365Certificate.finite_negative
