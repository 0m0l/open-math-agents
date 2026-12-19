import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2
import Mathlib

/-!
# Linear padding: `NE ≠ coNE` gives an `NP` language with complement outside `NP`

The parent leaf `H2` asks for an explicit `L ∈ NP` whose complement has no polynomial-time
verifier. This reduction builds such an `L` by padding a language from
`NE = ⋃_c NTIME(2 ^ (c n))`.

`NE` here is the certificate class with certificates of length at most `2 ^ (c |x| + c)` and a
polynomial-time verifier. Since the verifier runs in time polynomial in `|x| + 2 ^ (c |x| + c)`,
this is nondeterministic time `2 ^ O(n)`.

`H1` is the open separation `NE ≠ coNE`: a language `A ∈ NE` whose complement is not in `NE`.
It is implied by `NEXP ≠ coNEXP`, because padding to length `n ^ k` shows
`NE = coNE → NEXP = coNEXP`. So `H1` is a weaker hypothesis than the exponential-time
separation.

The proof of `main`. Take `A ∈ NE` via `c` and `R`, with complement outside `NE`.
* The padded language `L = {delimit x ++ 1^(2^(c|x|+c)) | x ∈ A}` is in `NP`. Its verifier
  parses the input, checks the padding and the certificate length, and runs `R`. It is
  polynomial-time (`H2`), and certificates of length at most the input length suffice.
* Suppose the complement of `L` had a polynomial-time verifier `S` with certificates of length
  at most `q(|y|)`. A certificate for `x ∉ A` is then `delimit v ++ 1^(2^(c|x|+c))`, where `v`
  is an `S`-certificate for the padded input. The unpadding verifier rebuilds the padded input
  from `x` and the padding carried by the certificate, checks `|v|`, and runs `S`; it is
  polynomial-time (`H3`). The certificate length is at most `2 q(m) + 1 + 2^(c n + c)` with
  `m = 2n + 1 + 2^(c n + c)`, and `cert_bound` bounds this by `2 ^ (c' n + c')` with
  `c' = q(1) + 2 + (deg q + 1)(c + 2)`. So the complement of `A` is in `NE`, a contradiction.

`H2` and `H3` are parse-and-check wrappers around a polynomial-time verifier, closure
properties of polynomial time for the encoding used by `ComplexityTheory.IsPolyTime`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1

open ComplexityTheory BitstringEncoding

/-- `NE ≠ coNE`: some language with a polynomial-time verifier and certificates of length at most
`2 ^ (c |x| + c)` has a complement admitting no such verifier for any constant `c'`. -/
def H1 : Prop :=
  ∃ (A : DecisionProblem) (c : ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, A x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (c * x.length + c) ∧ R (x, w) = true) ∧
    ∀ (c' : ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' →
      ¬ ∀ x : List Bool, (!A x) = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (c' * x.length + c') ∧ R' (x, w) = true

/-- The padded verifier is polynomial-time: parse `y` as `delimit x ++ pad`, check that `pad`
is the all-ones string of length `2 ^ (c |x| + c)` and that the certificate is no longer than
`pad`, then run the polynomial-time verifier `R` on `(x, w)`. -/
def H2 : Prop :=
  ∀ (c : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      match undelimit yw.1 with
      | none => false
      | some xs =>
        decide (xs.2 = List.replicate (2 ^ (c * xs.1.length + c)) true) &&
          decide (yw.2.length ≤ xs.2.length) && R (xs.1, yw.2))

/-- The unpadding co-verifier is polynomial-time: parse the certificate `u` as
`delimit v ++ pad`, check that `pad` is the all-ones string of length `2 ^ (c |x| + c)` and that
`|v| ≤ q(|delimit x ++ pad|)`, then run the polynomial-time verifier `S` on the padded input
`delimit x ++ pad` with certificate `v`. -/
def H3 : Prop :=
  ∀ (c : ℕ) (q : Polynomial ℕ) (S : List Bool × List Bool → Bool), IsPolyTime S →
    IsPolyTime (fun xu : List Bool × List Bool =>
      match undelimit xu.2 with
      | none => false
      | some vs =>
        decide (vs.2 = List.replicate (2 ^ (c * xu.1.length + c)) true) &&
          decide (vs.1.length ≤ q.eval (delimit xu.1 ++ vs.2).length) &&
          S (delimit xu.1 ++ vs.2, vs.1))

theorem length_delimit (x : List Bool) : (delimit x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    simp only [delimit, List.length_cons, ih]
    ring

/-- A polynomial with natural coefficients grows at most like `q(1) * m ^ deg q`. -/
theorem poly_le (q : Polynomial ℕ) (m : ℕ) (hm : 1 ≤ m) :
    q.eval m ≤ q.eval 1 * m ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- The certificate bound for the complement: `2 q(m) + 1 + 2^P ≤ 2 ^ E` where
`m = 2n + 1 + 2^P` and `E = q(1) + 2 + (deg q + 1)(P + 2n + 2)`. -/
theorem cert_bound (q : Polynomial ℕ) (n P : ℕ) :
    2 * q.eval (2 * n + 1 + 2 ^ P) + 1 + 2 ^ P ≤
      2 ^ (q.eval 1 + 2 + (q.natDegree + 1) * (P + 2 * n + 2)) := by
  obtain ⟨C, hCdef⟩ : ∃ C, C = q.eval 1 := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d, d = q.natDegree := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = P + 2 * n + 2 := ⟨_, rfl⟩
  rw [← hCdef, ← hddef, ← hKdef]
  have hm : 2 * n + 1 + 2 ^ P ≤ 2 ^ K := by
    have h1 : 2 * n + 1 ≤ 2 ^ (2 * n + 1) := (Nat.lt_two_pow_self).le
    have h2 : 2 ^ (2 * n + 1) ≤ 2 ^ (P + 2 * n + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ P ≤ 2 ^ (P + 2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ K = 2 * 2 ^ (P + 2 * n + 1) := by
      rw [hKdef, show P + 2 * n + 2 = (P + 2 * n + 1) + 1 by omega, pow_succ]
      ring
    linarith
  have hq : q.eval (2 * n + 1 + 2 ^ P) ≤ C * 2 ^ (K * d) := by
    calc q.eval (2 * n + 1 + 2 ^ P) ≤ q.eval 1 * (2 * n + 1 + 2 ^ P) ^ q.natDegree :=
          poly_le q _ (Nat.le_add_right_of_le (Nat.le_add_left 1 (2 * n)))
      _ = C * (2 * n + 1 + 2 ^ P) ^ d := by rw [hCdef, hddef]
      _ ≤ C * (2 ^ K) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm d)
      _ = C * 2 ^ (K * d) := by rw [← pow_mul]
  have hC : C ≤ 2 ^ C := (Nat.lt_two_pow_self).le
  have hM1 : 2 * (C * 2 ^ (K * d)) ≤ 2 ^ (C + 1 + (d + 1) * K) := by
    have : C * 2 ^ (K * d) ≤ 2 ^ (C + K * d) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hC
    have h2 : 2 ^ (C + K * d + 1) ≤ 2 ^ (C + 1 + (d + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [pow_succ] at h2
    linarith
  have hM2 : 1 + 2 ^ P ≤ 2 ^ (C + 1 + (d + 1) * K) := by
    have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    have h2 : 2 ^ (P + 1) ≤ 2 ^ (C + 1 + (d + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [pow_succ] at h2
    linarith
  have hE : 2 ^ (C + 2 + (d + 1) * K) = 2 * 2 ^ (C + 1 + (d + 1) * K) := by
    rw [show C + 2 + (d + 1) * K = (C + 1 + (d + 1) * K) + 1 by omega, pow_succ]
    ring
  rw [hE]
  linarith

/-- The exponent of `cert_bound` at `P = c n + c` is at most `c' n + c'` for the constant
`c' = q(1) + 2 + (deg q + 1)(c + 2)`. -/
theorem exp_le (C d c n : ℕ) :
    C + 2 + (d + 1) * (c * n + c + 2 * n + 2) ≤
      (C + 2 + (d + 1) * (c + 2)) * n + (C + 2 + (d + 1) * (c + 2)) := by
  have h : (d + 1) * (c * n + c + 2 * n + 2) = (d + 1) * (c + 2) * n + (d + 1) * (c + 2) := by
    ring
  rw [h]
  nlinarith

/-- Under `H2`, padding an `NE` language with `1^(2^(c|x|+c))` gives an `NP` language. -/
theorem padded_NP (h2 : H2) (A : DecisionProblem) (c : ℕ)
    (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hA : ∀ x : List Bool, A x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (c * x.length + c) ∧ R (x, w) = true) :
    ∃ L : DecisionProblem, L ∈ NP ∧
      ∀ x, A x = L (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true) := by
  classical
  obtain ⟨F, hF, hFeq⟩ : ∃ F : List Bool × List Bool → Bool, IsPolyTime F ∧
      ∀ x pad w : List Bool, F (delimit x ++ pad, w) =
        (decide (pad = List.replicate (2 ^ (c * x.length + c)) true) &&
          decide (w.length ≤ pad.length) && R (x, w)) :=
    ⟨_, h2 c R hR, fun x pad w => by simp only [undelimit_delimit]⟩
  let L : DecisionProblem := fun y =>
    decide (∃ w : List Bool, w.length ≤ y.length ∧ F (y, w) = true)
  refine ⟨L, ⟨Polynomial.X, F, hF, fun y => ?_⟩, fun x => ?_⟩
  · simp only [L, decide_eq_true_eq, Polynomial.eval_X]
  · apply Bool.eq_iff_iff.mpr
    rw [hA x]
    simp only [L, decide_eq_true_eq, hFeq, Bool.and_eq_true, decide_true, true_and,
      List.length_append, List.length_replicate]
    constructor
    · rintro ⟨w, hw, hR⟩
      exact ⟨w, le_trans hw (Nat.le_add_left _ _), hw, hR⟩
    · rintro ⟨w, -, hw, hR⟩
      exact ⟨w, hw, hR⟩

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_NP_ne_coNP_R2.H2 := by
  rintro ⟨A, c, R, hR, hA, hnot⟩ h2 h3
  obtain ⟨L, hNP, hAL⟩ := padded_NP h2 A c R hR hA
  refine ⟨L, hNP, fun q S hS => ?_⟩
  by_contra hall
  have hSq : ∀ y : List Bool, (!L y) = true ↔
      ∃ w : List Bool, w.length ≤ q.eval y.length ∧ S (y, w) = true := by
    intro y
    by_contra hy
    exact hall ⟨y, by simpa only [Bool.decide_eq_true] using hy⟩
  apply hnot (q.eval 1 + 2 + (q.natDegree + 1) * (c + 2)) _ (h3 c q S hS)
  intro x
  have hx : (!A x) = true ↔
      (!L (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true)) = true := by
    rw [hAL x]
  rw [hx, hSq]
  constructor
  · rintro ⟨v, hv, hs⟩
    refine ⟨delimit v ++ List.replicate (2 ^ (c * x.length + c)) true, ?_, ?_⟩
    · have hb := cert_bound q x.length (c * x.length + c)
      have hmono : q.eval (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true).length ≤
          q.eval (2 * x.length + 1 + 2 ^ (c * x.length + c)) := by
        rw [List.length_append, List.length_replicate, length_delimit]
      have hexp := exp_le (q.eval 1) q.natDegree c x.length
      have hpow := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hexp
      simp only [List.length_append, List.length_replicate, length_delimit]
      have : v.length ≤ q.eval (2 * x.length + 1 + 2 ^ (c * x.length + c)) := le_trans hv hmono
      calc 2 * v.length + 1 + 2 ^ (c * x.length + c)
          ≤ 2 * q.eval (2 * x.length + 1 + 2 ^ (c * x.length + c)) + 1 +
              2 ^ (c * x.length + c) := by omega
        _ ≤ _ := hb
        _ ≤ _ := hpow
    · simp only [undelimit_delimit, decide_true, hv, hs, Bool.and_self]
  · rintro ⟨u, -, hu⟩
    rcases h : undelimit u with _ | ⟨v, pad⟩
    · simp only [h] at hu
      exact absurd hu Bool.false_ne_true
    · simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨⟨rfl, hv⟩, hs⟩ := hu
      exact ⟨v, hv, hs⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1
