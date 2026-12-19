import OMAStatements.S_oeis_a386657

/- Paul D. Hanna's A386657. First Lean proof in #42316.
Work directly modulo six. The positive powers of four equal four, so except
at k = 0 the binomial weight depends only on j = n-k. Splitting off j = 1
leaves a six-periodic weight. Pascal's rule acts on its six translates. -/

open Finset OMA.S_oeis_a386657

namespace OMA.A386657

private abbrev R := ZMod 6

private def K (b : R) (j : ℕ) : R := (b - j) ^ (j - 1)
private def w : R → R := ![4, 0, 2, 4, 0, 4]
private def T (f : R → R) (i : R) := f i + f (i+1)

private lemma cast6 (j : ℕ) : ((j+6 : ℕ) : R) = j := by
  rw [Nat.cast_add, show ((6:ℕ) : R) = 0 by decide, add_zero]

private lemma period (b : R) (j : ℕ) (hj : 2 ≤ j) : K b (j+6) = K b j := by
  unfold K
  rw [cast6, show j+6-1 = j-2+7 by omega, show j-1 = j-2+1 by omega,
    pow_add, pow_add, show ∀ x : R, x ^ 7 = x by decide, pow_one]

private lemma weight (j : ℕ) :
    4 * K 4 j = w j + (if j = 1 then 4 else 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 8
    · interval_cases j <;> decide
    · obtain ⟨t, rfl⟩ : ∃ t, j = t+6 := ⟨j-6, by omega⟩
      rw [period 4 t (by omega), cast6, if_neg (by omega)]
      simpa only [if_neg (show t ≠ 1 by omega)] using ih t (by omega)

private lemma four_pow (n : ℕ) (hn : 0 < n) : (4 : R)^n = 4 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, ih (Nat.succ_pos _)]; decide

private lemma transform (n : ℕ) (f : R → R) (i : R) :
    ∑ j ∈ range (n+1), (n.choose j : R) * f (i+j) = (T^[n] f) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ' _ (n+1), Function.iterate_succ_apply', T, ← ih, ← ih]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib]
    rw [sum_range_succ' (fun j => (n.choose j : R) * f (i+j)) n,
        sum_range_succ (fun j => (n.choose (j+1) : R) * f (i+((j:R)+(1:ℕ)))) n]
    simp [add_comm, add_left_comm]

private lemma formula (n : ℕ) (hn : 6 ≤ n) :
    (a n : R) = (T^[n] w) 0 + n * 4 + (K 1 n - 4 * K 4 n) := by
  have h : (a n : R) =
      (∑ k ∈ range (n+1), (n.choose k : R) * (4 * K 4 (n-k))) +
      (K 1 n - 4 * K 4 n) := by
    obtain ⟨t,rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
    unfold a
    push_cast
    rw [sum_range_succ (n := t+1), sum_range_succ' _ t, sum_range_succ' _ t]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
      Nat.sub_zero, one_mul, pow_zero, K, four_pow _ (show 0 < (t+1)^2 by positivity)]
    simp only [four_pow _ (Nat.succ_pos _), four_pow _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
      ← mul_assoc]
    ring
  rw [h, ← sum_range_reflect]
  have ref : ∀ j ∈ range (n+1), (n.choose (n+1-1-j) : R) * (4 * K 4 (n-(n+1-1-j))) =
      (n.choose j : R) * (w j + (if j = 1 then 4 else 0)) := by
    intro j hj
    have hle : j ≤ n := by simpa using hj
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle, weight]
  rw [sum_congr rfl ref]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range,
    if_pos (show 1 < n+1 by omega), Nat.choose_one_right]
  simpa using congrArg (fun x : R => x + n * 4 + (K 1 n - 4 * K 4 n)) (transform n w 0)

private lemma cycle (n : ℕ) (hn : 6 ≤ n) : (T^[n+6] w) = T^[n] w := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
  rw [Nat.add_assoc, Function.iterate_add_apply, show T^[3+6] w = T^[3] w by decide,
    ← Function.iterate_add_apply]

theorem proof (n : ℕ) (hn : 6 ≤ n) : a n ≡ targetMod6 n [ZMOD 6] := by
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  rw [formula n hn]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · interval_cases n <;> decide
    · obtain ⟨t,rfl⟩ : ∃ t, n = t+6 := ⟨n-6, by omega⟩
      rw [cycle t (by omega), cast6, period 1 t (by omega), period 4 t (by omega)]
      simpa [targetMod6, show (t+6)%6 = t%6 by omega] using ih t (by omega) (by omega)

end OMA.A386657

theorem OMA.solution : type_of% @OMA.S_oeis_a386657.main := OMA.A386657.proof
