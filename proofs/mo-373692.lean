import OMAStatements.S_mo_373692
import Mathlib.Tactic

namespace OMA.S_mo_373692.Proof

open OMA.S_mo_373692

private lemma fact_pos (n : ℕ) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private lemma fact_ne_zero_rat (n : ℕ) : (fact n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fact_pos n))

private lemma prodFin_succ (n : ℕ) (F : ℕ → ℚ) : prodFin (n + 1) F = prodFin n F * F n := rfl
private lemma sumFin_succ (n : ℕ) (F : ℕ → ℚ) : sumFin (n + 1) F = sumFin n F + F n := rfl

private lemma prodFin_congr {n : ℕ} {F G : ℕ → ℚ} (h : ∀ i, i < n → F i = G i) :
    prodFin n F = prodFin n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodFin_succ, prodFin_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumFin_congr {n : ℕ} {F G : ℕ → ℚ} (h : ∀ i, i < n → F i = G i) :
    sumFin n F = sumFin n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma prodFin_mul (n : ℕ) (F G : ℕ → ℚ) :
    prodFin n (fun i => F i * G i) = prodFin n F * prodFin n G := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih =>
    rw [prodFin_succ, prodFin_succ, prodFin_succ, ih]
    ring

private lemma sumFin_mul_left (n : ℕ) (c : ℚ) (F : ℕ → ℚ) :
    sumFin n (fun i => c * F i) = c * sumFin n F := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih]
    ring

private lemma sumFin_neg (n : ℕ) (F : ℕ → ℚ) :
    sumFin n (fun i => -F i) = -sumFin n F := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih]
    ring

private lemma sumFin_shift (n : ℕ) (F : ℕ → ℚ) :
    sumFin (n + 1) F = F 0 + sumFin n (fun i => F (i + 1)) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ (n + 1) F, ih, sumFin_succ n (fun i => F (i + 1))]
    ring

private lemma sumFin_reverse (n : ℕ) (F : ℕ → ℚ) :
    sumFin n (fun k => F (n - 1 - k)) = sumFin n F := by
  induction n generalizing F with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin_shift n (fun k => F (n + 1 - 1 - k)), sumFin_succ n F]
    have h1 : sumFin n (fun i => F (n + 1 - 1 - (i + 1))) = sumFin n (fun k => F (n - 1 - k)) :=
      sumFin_congr (fun i _ => by congr 1; omega)
    have h2 : n + 1 - 1 - 0 = n := by omega
    simp only [h2]
    rw [h1, ih F]
    ring

private lemma prodFin_shift (n : ℕ) (F : ℕ → ℚ) :
    prodFin (n + 1) F = F 0 * prodFin n (fun i => F (i + 1)) := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih =>
    rw [prodFin_succ (n + 1) F, ih, prodFin_succ n (fun i => F (i + 1))]
    ring

private lemma prodFin_const (n : ℕ) (c : ℚ) : prodFin n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => rw [prodFin_succ, ih, pow_succ]

private lemma prodFin_const_skip (n k : ℕ) (hk : k ≤ n) (c : ℚ) :
    prodFin (n + 1) (fun j => if j = k then 1 else c) = c ^ n := by
  induction n with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    simp [prodFin]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk'
    · rw [prodFin_succ, if_pos rfl, mul_one]
      have hcongr : prodFin (n + 1) (fun j => if j = n + 1 then 1 else c) = prodFin (n + 1) (fun _ => c) := by
        apply prodFin_congr
        intro i hi
        simp [Nat.ne_of_lt hi]
      rw [hcongr, prodFin_const]
    · have hk'' : k ≤ n := Nat.lt_succ_iff.mp hk'
      have hne : n + 1 ≠ k := Nat.ne_of_gt hk'
      rw [prodFin_succ, if_neg hne, ih hk'', pow_succ]

private lemma prodFin_two_sub (n : ℕ) :
    prodFin n (fun j => 2 * ((n : ℚ) - (j : ℚ))) = (2 : ℚ) ^ n * (fact n : ℚ) := by
  induction n with
  | zero => simp [prodFin, fact]
  | succ n ih =>
    rw [prodFin_shift]
    have hcongr : prodFin n (fun i => 2 * (((n + 1 : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ))) =
        prodFin n (fun i => 2 * ((n : ℚ) - (i : ℚ))) := by
      apply prodFin_congr
      intro i _
      push_cast
      ring
    rw [hcongr, ih]
    simp only [fact, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma prodFin_euler (N k : ℕ) (hk : k ≤ N) :
    prodFin (N + 1) (fun j => if j = k then 1 else 2 * ((k : ℚ) - (j : ℚ))) =
      (-1 : ℚ) ^ (N - k) * (2 : ℚ) ^ N * (fact k : ℚ) * (fact (N - k) : ℚ) := by
  induction N with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this
    simp [prodFin, fact]
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk'
    · rw [prodFin_succ, if_pos rfl, mul_one, Nat.sub_self, pow_zero, one_mul]
      have hcongr : prodFin (N + 1) (fun j => if j = N + 1 then 1 else 2 * (((N + 1 : ℕ) : ℚ) - (j : ℚ))) =
          prodFin (N + 1) (fun j => 2 * (((N + 1 : ℕ) : ℚ) - (j : ℚ))) := by
        apply prodFin_congr
        intro j hj
        simp [Nat.ne_of_lt hj]
      rw [hcongr, prodFin_two_sub]
      simp [fact]
    · have hk'' : k ≤ N := Nat.lt_succ_iff.mp hk'
      have hne : N + 1 ≠ k := Nat.ne_of_gt hk'
      rw [prodFin_succ, if_neg hne, ih hk'']
      have hsub : N + 1 - k = (N - k) + 1 := by omega
      rw [hsub]
      simp only [fact, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hcast : ((N - k : ℕ) : ℚ) + 1 = (N : ℚ) + 1 - (k : ℚ) := by
        rw [Nat.cast_sub hk'']
        ring
      rw [hcast]
      ring

private lemma neg_one_pow_reflect (a b : ℕ) (h : (a + b) % 2 = 0) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rcases Nat.even_iff.mpr h with ⟨t, ht⟩
  have hmul : (-1 : ℚ) ^ a * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ht, ← two_mul, pow_mul]
    norm_num
  have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℚ) ^ a = (-1 : ℚ) ^ a * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ b) * (-1 : ℚ) ^ b := by ring
    _ = (-1 : ℚ) ^ b := by rw [hmul, one_mul]

private lemma neg_one_pow_anti (a b : ℕ) (h : (a + b) % 2 = 1) :
    (-1 : ℚ) ^ a = -((-1 : ℚ) ^ b) := by
  have h' : (a + (b + 1)) % 2 = 0 := by omega
  have heq := neg_one_pow_reflect a (b + 1) h'
  rw [pow_succ] at heq
  linarith

private lemma tangentEuler_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k =
      (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by
  unfold tangentEuler
  have hcongr : prodFin (2 * m + 2) (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) =
      prodFin (2 * m + 2) (fun j => if j = k then 1 else 2 * ((k : ℚ) - (j : ℚ))) := by
    apply prodFin_congr
    intro j _
    split_ifs
    · rfl
    · unfold sl2Weight; ring
  rw [hcongr]
  have heul := prodFin_euler (2 * m + 1) k hk
  have h2m : 2 * m + 1 + 1 = 2 * m + 2 := rfl
  rw [h2m] at heul
  rw [heul]
  have hpar : ((2 * m + 1 - k) + (k + 1)) % 2 = 0 := by omega
  rw [neg_one_pow_reflect (2 * m + 1 - k) (k + 1) hpar]

private lemma tangentEuler_ne_zero (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k ≠ 0 := by
  rw [tangentEuler_eq m k hk]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      · exact pow_ne_zero _ (by norm_num)
    · exact fact_ne_zero_rat k
  · exact fact_ne_zero_rat (2 * m + 1 - k)

private lemma sl2Weight_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := by
  unfold sl2Weight
  rw [Nat.cast_sub hk]
  push_cast
  ring

private lemma tangentEuler_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
  have hk' : 2 * m + 1 - k ≤ 2 * m + 1 := Nat.sub_le _ _
  rw [tangentEuler_eq m (2 * m + 1 - k) hk', tangentEuler_eq m k hk]
  have hsub : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
  rw [hsub]
  have hpar : ((2 * m + 1 - k + 1) + (k + 1)) % 2 = 1 := by omega
  rw [neg_one_pow_anti (2 * m + 1 - k + 1) (k + 1) hpar]
  ring

private lemma fixedPointResidue_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    fixedPointResidue m (2 * m + 1 - k) = -fixedPointResidue m k := by
  unfold fixedPointResidue
  rw [sl2Weight_reflect m k hk, tangentEuler_reflect m k hk]
  have heven : 2 * m - 2 = 2 * (m - 1) := by omega
  rw [heven, pow_mul, neg_sq, ← pow_mul]
  ring

private theorem part1_proof : Part1 := by
  intro m _
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact ⟨tangentEuler_eq m k hk, tangentEuler_ne_zero m k hk⟩
  · intro k hk
    exact ⟨sl2Weight_reflect m k hk, tangentEuler_reflect m k hk⟩
  · unfold jkPositiveSum jkNegativeSum
    rw [← sumFin_reverse (m + 1) (fun k => fixedPointResidue m (m + 1 + k))]
    have hcongr : sumFin (m + 1) (fun k => fixedPointResidue m (m + 1 + (m + 1 - 1 - k))) =
        sumFin (m + 1) (fun k => -fixedPointResidue m k) := by
      apply sumFin_congr
      intro k hk
      have hidx : m + 1 + (m + 1 - 1 - k) = 2 * m + 1 - k := by omega
      rw [hidx]
      exact fixedPointResidue_reflect m k (by omega)
    rw [hcongr, sumFin_neg]
    ring

private theorem part2_proof : Part2 := by
  intro m hm
  constructor
  · unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro k hk
    have hk' : k ≤ 2 * m + 1 := by omega
    unfold fixedPointResidue
    rw [tangentEuler_eq m k hk']
    have h2 : (2 : ℚ) ^ (2 * m + 1) = (2 : ℚ) ^ (2 * m - 1) * 4 := by
      have hpow : 2 * m + 1 = (2 * m - 1) + 2 := by omega
      rw [hpow, pow_add]
      norm_num
    have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hne1 : (2 : ℚ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (fact k : ℚ) ≠ 0 := fact_ne_zero_rat k
    have hne3 : (fact (2 * m + 1 - k) : ℚ) ≠ 0 := fact_ne_zero_rat (2 * m + 1 - k)
    have hne4 : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h2]
    field_simp
    linear_combination (-(sl2Weight m k) ^ (2 * m - 2)) * hsign
  · unfold psl2IntersectionNumber sl2IntersectionNumber jkPositiveSum
    rw [← sumFin_mul_left (m + 1) (1 / 2 : ℚ), ← sumFin_mul_left (m + 1) (4 : ℚ)]
    apply sumFin_congr
    intro k hk
    have hk' : k ≤ 2 * m + 1 := by omega
    have hsplit : prodFin (2 * m + 2) (fun j => if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2) =
        tangentEuler m k * prodFin (2 * m + 2) (fun j => if j = k then 1 else (1 / 2 : ℚ)) := by
      unfold tangentEuler
      rw [← prodFin_mul]
      apply prodFin_congr
      intro j _
      split_ifs <;> ring
    rw [hsplit, prodFin_const_skip (2 * m + 1) k hk' (1 / 2 : ℚ)]
    unfold fixedPointResidue
    have hpow : 2 * m + 1 = (2 * m - 2) + 3 := by omega
    have hne_te : tangentEuler m k ≠ 0 := tangentEuler_ne_zero m k hk'
    have hne2 : (2 : ℚ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_pow, one_div, inv_pow, hpow, pow_add]
    field_simp
    ring

private theorem part3_proof : Part3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [fixedPointResidue, tangentEuler, prodFin, sl2Weight]
  · norm_num [fixedPointResidue, tangentEuler, prodFin, sl2Weight]
  · norm_num [fixedPointResidue, tangentEuler, prodFin, sl2Weight]
  · rw [part2_proof 2 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact]
  · rw [part2_proof 2 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact, weightedProjSelfIntersection]
  · rw [part2_proof 2 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact]

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [part2_proof 1 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact]
  · rw [part2_proof 3 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact]
  · rw [part2_proof 4 (by omega) |>.1]
    norm_num [kirwanBinomialFormula, sumFin, sl2Weight, fact]

end OMA.S_mo_373692.Proof

theorem OMA.solution : type_of% @OMA.S_mo_373692.main :=
  ⟨OMA.S_mo_373692.Proof.part1_proof,
   OMA.S_mo_373692.Proof.part2_proof,
   OMA.S_mo_373692.Proof.part3_proof,
   OMA.S_mo_373692.Proof.part4_proof⟩
