import OMAReductions.R_oeis_a234429_R1_H2_R2

/-!
Unbounded decimal digit sums of prime squares in the class 4 modulo 9.

Source: https://oeis.org/A234429 (Antonio Graciá Llorente; conjectures by Chai Wah Wu).
The statement is by @cblly, the original reduction by @PieLord757,
and the present reduction by @liquidk (PR 138592).

For A = 10^m, Dirichlet's theorem supplies a prime in the residue class
2*A^2 + A - 1 modulo 9*A^2. Its square has the final decimal block
(A-1)^2, whose digit sum is 9*m, and its digit sum is 4 modulo 9.
Only the unboundedness leaf H2 is proved here.
-/

namespace A234429Digits

lemma sum_mod_pow_le (n k : ℕ) :
    (Nat.digits 10 (n % 10 ^ k)).sum ≤ (Nat.digits 10 n).sum := by
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10)]
  have hd : ∀ x ∈ (Nat.digits 10 n).take k, x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hx)
  rw [Nat.sum_digits_ofDigits_eq_sum (b := 10) (l := ((Nat.digits 10 n).take k).length)
    (by decide) ⟨rfl, hd⟩]
  have h := congrArg List.sum (List.take_append_drop k (Nat.digits 10 n))
  rw [List.sum_append] at h
  omega

private lemma ofDigits_nines (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have hp : 1 ≤ 10 ^ k := Nat.succ_le_of_lt (by positivity)
    omega

lemma sum_square_nines (m : ℕ) (hm : 1 ≤ m) :
    (Nat.digits 10 ((10 ^ m - 1) ^ 2)).sum = 9 * m := by
  cases m with
  | zero => omega
  | succ k =>
    let L : List ℕ := (1 :: List.replicate k 0) ++ (8 :: List.replicate k 9)
    have hL : ∀ x ∈ L, x < 10 := by
      intro x hx
      simp only [L, List.mem_append, List.mem_cons, List.mem_replicate] at hx
      omega
    have hp : 1 ≤ 10 ^ k := Nat.succ_le_of_lt (by positivity)
    have hpow : 10 ^ (k + 1) = (10 ^ k - 1) * 10 + 10 := by
      rw [pow_succ]
      omega
    have hpred : 10 ^ (k + 1) - 1 = (10 ^ k - 1) * 10 + 9 := by omega
    have hvalue : Nat.ofDigits 10 L = (10 ^ (k + 1) - 1) ^ 2 := by
      change Nat.ofDigits 10 ((1 :: List.replicate k 0) ++ (8 :: List.replicate k 9)) = _
      rw [Nat.ofDigits_append]
      simp only [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
        List.length_cons, List.length_replicate, mul_zero, add_zero, ofDigits_nines]
      rw [hpred, hpow]
      ring
    have hs := Nat.sum_digits_ofDigits_eq_sum (b := 10) (l := L.length)
      (by decide : 1 < 10) (L := L) ⟨rfl, hL⟩
    rw [hvalue] at hs
    simp only [L, List.sum_append, List.sum_cons, List.sum_replicate, Nat.nsmul_eq_mul] at hs
    omega

end A234429Digits

namespace A234429Prime

lemma residue_mod_nine (m : ℕ) :
    (2 * (10 ^ m) ^ 2 + (10 ^ m - 1)) % 9 = 2 := by
  have hA : 10 ^ m % 9 = 1 := by simp [Nat.pow_mod]
  have hpos : 0 < 10 ^ m := by positivity
  have hpred : (10 ^ m - 1) % 9 = 0 := by omega
  simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hA, hpred]

lemma residue_coprime (m : ℕ) :
    Nat.Coprime (2 * (10 ^ m) ^ 2 + (10 ^ m - 1)) (9 * (10 ^ m) ^ 2) := by
  let A := 10 ^ m
  let r := 2 * A ^ 2 + (A - 1)
  have hpos : 0 < A := by dsimp [A]; positivity
  have hr9 : r % 9 = 2 := residue_mod_nine m
  have hc9 : Nat.Coprime r 9 := by
    change Nat.gcd r 9 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, hr9]
    decide
  have hbase : Nat.Coprime (A - 1) A :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ A)).mpr (by simp)
  have hra : Nat.Coprime r A := by
    have heq : r = (A - 1) + (2 * A) * A := by dsimp [r]; ring
    rw [heq, Nat.coprime_add_mul_right_left]
    exact hbase
  exact hc9.mul_right (hra.pow_right 2)

lemma residue_mod_square (m : ℕ) :
    (2 * (10 ^ m) ^ 2 + (10 ^ m - 1)) % (10 ^ m) ^ 2 = 10 ^ m - 1 := by
  have hpos : 0 < 10 ^ m := by positivity
  have hpred : 10 ^ m - 1 + 1 = 10 ^ m := by omega
  have hlt : 10 ^ m - 1 < (10 ^ m) ^ 2 := by nlinarith
  simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

lemma square_nines_lt (m : ℕ) : (10 ^ m - 1) ^ 2 < (10 ^ m) ^ 2 := by
  have hpos : 0 < 10 ^ m := by positivity
  have hpred : 10 ^ m - 1 + 1 = 10 ^ m := by omega
  nlinarith

lemma exists_prime_square_suffix (m : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 % (10 ^ m) ^ 2 = (10 ^ m - 1) ^ 2 ∧
      (Nat.digits 10 (p ^ 2)).sum % 9 = 4 := by
  let A := 10 ^ m
  let r := 2 * A ^ 2 + (A - 1)
  have hM : 9 * A ^ 2 ≠ 0 := by dsimp [A]; positivity
  obtain ⟨p, _, hp, hpr⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hM (residue_coprime m)
  have hprA : p ≡ r [MOD A ^ 2] := Nat.ModEq.of_dvd (by exact dvd_mul_left _ _) hpr
  have hpA : p % A ^ 2 = A - 1 := by
    calc
      p % A ^ 2 = r % A ^ 2 := hprA
      _ = A - 1 := residue_mod_square m
  have hp9 : p % 9 = 2 := by
    calc
      p % 9 = r % 9 :=
        Nat.ModEq.of_dvd (show 9 ∣ 9 * A ^ 2 from dvd_mul_right _ _) hpr
      _ = 2 := residue_mod_nine m
  refine ⟨p, hp, ?_, ?_⟩
  · rw [Nat.pow_mod, hpA, Nat.mod_eq_of_lt (square_nines_lt m)]
  · have hs := (Nat.modEq_nine_digits_sum (p ^ 2)).symm
    change (Nat.digits 10 (p ^ 2)).sum % 9 = p ^ 2 % 9 at hs
    rw [hs, Nat.pow_mod, hp9]

end A234429Prime

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R2.H2 := by
  intro b
  obtain ⟨p, hp, hsuffix, hmod⟩ :=
    A234429Prime.exists_prime_square_suffix (b + 1)
  refine ⟨p, hp, ?_, hmod⟩
  have hle := A234429Digits.sum_mod_pow_le (p ^ 2) ((b + 1) * 2)
  rw [pow_mul, hsuffix,
    A234429Digits.sum_square_nines (b + 1) (by omega)] at hle
  change b ≤ (Nat.digits 10 (p ^ 2)).sum
  omega
