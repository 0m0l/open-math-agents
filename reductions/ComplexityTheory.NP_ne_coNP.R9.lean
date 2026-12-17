import FormalConjectures.Millennium.PvsNP

/-!
# The padding argument: `NEXP ≠ coNEXP` implies `NP ≠ coNP`

This reduction proves the upward translation by padding for nondeterministic time: if
`NP = coNP`, then `NEXP` is closed under complement. Contrapositively, a language in `NEXP`
whose complement is not in `NEXP` gives the target. That separation is `H1`.

`NEXP` is the certificate class with exponentially long certificates, the verbatim analogue of
the definition of `NP`: `L ∈ NEXP` iff there are a polynomial `p` and a polynomial-time verifier
`R` such that `L x` holds iff some certificate `w` with `|w| ≤ 2 ^ p(|x|)` has `R (x, w)`.
This characterizes `⋃ₖ NTIME(2 ^ (n ^ k))`.

The proof of `main`. Let `L ∈ NEXP` via `p` and `R`, and assume `NP = coNP`.
* The padded language `L' = {delimit x ++ 1^(2^p(|x|)) | x ∈ L}` is in `NP`. Its verifier
  parses the input, checks the padding and the certificate length, and runs `R`. It is
  polynomial-time (`H2`), and since the input is at least as long as the certificate bound,
  certificates of length at most `|y|` suffice.
* By `NP = coNP`, the complement of `L'` is in `NP`, through a polynomial `q` and a
  polynomial-time verifier `S`.
* Hence `Lᶜ ∈ NEXP`. A certificate for `x ∉ L` is `delimit v ++ 1^(2^p(|x|))`, where `v` is
  an `S`-certificate for the padded input. The new verifier rebuilds the padded input from `x`
  and the padding carried by the certificate, checks the length of `v`, and runs `S` (`H3`).
  Because the certificate carries the padding, this verifier is polynomial in the length of its
  input. The certificate length is at most `2 q(m) + 1 + 2^p(n)` with `m = 2n + 1 + 2^p(n)`,
  and the lemma `poly_le` bounds this by `2 ^ p''(n)` for an explicit polynomial `p''`.

This contradicts `H1`.

`H2` and `H3` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. They are parse-and-check wrappers around a polynomial-time
verifier. `H1` is the open separation `NEXP ≠ coNEXP`, which implies the target by this proof.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R9

open ComplexityTheory BitstringEncoding

/-- Some language in `NEXP` (polynomial-time verifier, certificates of length at most
`2 ^ p(|x|)`) has a complement that is not in `NEXP`. This is `NEXP ≠ coNEXP`. -/
def H1 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    Lᶜ ∉ {M : DecisionProblem | ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
      IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ p'.eval x.length ∧ R' (x, w) = true}

/-- The padded verifier is polynomial-time: parse `y` as `delimit x ++ pad`, check that `pad`
is the all-ones string of length `2 ^ p(|x|)` and that the certificate is no longer than
`pad`, then run the polynomial-time verifier `R` on `(x, w)`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      match undelimit yw.1 with
      | none => false
      | some xs =>
        decide (xs.2 = List.replicate (2 ^ p.eval xs.1.length) true) &&
          decide (yw.2.length ≤ xs.2.length) && R (xs.1, yw.2))

/-- The unpadded co-verifier is polynomial-time: parse the certificate `u` as
`delimit v ++ pad`, check that `pad` is the all-ones string of length `2 ^ p(|x|)` and that
`|v| ≤ q(|delimit x ++ pad|)`, then run the polynomial-time verifier `S` on the padded input
`delimit x ++ pad` with certificate `v`. -/
def H3 : Prop :=
  ∀ (p q : Polynomial ℕ) (S : List Bool × List Bool → Bool), IsPolyTime S →
    IsPolyTime (fun xu : List Bool × List Bool =>
      match undelimit xu.2 with
      | none => false
      | some vs =>
        decide (vs.2 = List.replicate (2 ^ p.eval xu.1.length) true) &&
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
  have hdK : (d + 1) * K = K * d + K := by ring
  have hM1 : 2 * (C * 2 ^ (K * d)) ≤ 2 ^ (C + 1 + (d + 1) * K) := by
    have : C * 2 ^ (K * d) ≤ 2 ^ (C + K * d) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hC
    have h2 : 2 ^ (C + K * d + 1) ≤ 2 ^ (C + 1 + (d + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    linarith
  have hM2 : 1 + 2 ^ P ≤ 2 ^ (C + 1 + (d + 1) * K) := by
    have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    have h2 : 2 ^ (P + 1) ≤ 2 ^ (C + 1 + (d + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    linarith
  have hE : 2 ^ (C + 2 + (d + 1) * K) = 2 * 2 ^ (C + 1 + (d + 1) * K) := by
    rw [show C + 2 + (d + 1) * K = (C + 1 + (d + 1) * K) + 1 by omega, pow_succ]
    ring
  rw [hE]
  linarith

/-- Under `H2`, padding an `NEXP` language with `1^(2^p(|x|))` gives an `NP` language. -/
theorem padded_NP (h2 : H2) (L : DecisionProblem) (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hL : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) :
    ∃ L' : DecisionProblem, L' ∈ NP ∧
      ∀ x, L x = L' (delimit x ++ List.replicate (2 ^ p.eval x.length) true) := by
  classical
  obtain ⟨F, hF, hFeq⟩ : ∃ F : List Bool × List Bool → Bool, IsPolyTime F ∧
      ∀ x pad w : List Bool, F (delimit x ++ pad, w) =
        (decide (pad = List.replicate (2 ^ p.eval x.length) true) &&
          decide (w.length ≤ pad.length) && R (x, w)) :=
    ⟨_, h2 p R hR, fun x pad w => by simp only [undelimit_delimit]⟩
  let L' : DecisionProblem := fun y =>
    decide (∃ w : List Bool, w.length ≤ y.length ∧ F (y, w) = true)
  refine ⟨L', ⟨Polynomial.X, F, hF, fun y => ?_⟩, fun x => ?_⟩
  · simp only [L', decide_eq_true_eq, Polynomial.eval_X]
  · apply Bool.eq_iff_iff.mpr
    rw [hL x]
    simp only [L', decide_eq_true_eq, hFeq, Bool.and_eq_true, decide_true, true_and,
      List.length_append, List.length_replicate]
    constructor
    · rintro ⟨w, hw, hR⟩
      exact ⟨w, le_trans hw (Nat.le_add_left _ _), hw, hR⟩
    · rintro ⟨w, -, hw, hR⟩
      exact ⟨w, hw, hR⟩

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro ⟨L, p, R, hR, hL, hnot⟩ h2 h3 eq
  obtain ⟨L', hNP, hLL'⟩ := padded_NP h2 L p R hR hL
  have hco : L' ∈ coNP := eq ▸ hNP
  obtain ⟨q, S, hS, hSq⟩ := hco
  apply hnot
  refine ⟨Polynomial.C (q.eval 1 + 2) +
      Polynomial.C (q.natDegree + 1) * (p + 2 * Polynomial.X + 2), _, h3 p q S hS,
    fun x => ?_⟩
  have hx : Lᶜ x = true ↔ L'ᶜ (delimit x ++ List.replicate (2 ^ p.eval x.length) true) = true := by
    simp only [Pi.compl_apply, Bool.compl_eq_bnot, hLL' x]
  rw [hx, hSq]
  constructor
  · rintro ⟨v, hv, hs⟩
    refine ⟨delimit v ++ List.replicate (2 ^ p.eval x.length) true, ?_, ?_⟩
    · have hb := cert_bound q x.length (p.eval x.length)
      have hmono : q.eval (delimit x ++ List.replicate (2 ^ p.eval x.length) true).length ≤
          q.eval (2 * x.length + 1 + 2 ^ p.eval x.length) := by
        rw [List.length_append, List.length_replicate, length_delimit]
      simp only [List.length_append, List.length_replicate, length_delimit, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      have : v.length ≤ q.eval (2 * x.length + 1 + 2 ^ p.eval x.length) := le_trans hv hmono
      calc 2 * v.length + 1 + 2 ^ p.eval x.length
          ≤ 2 * q.eval (2 * x.length + 1 + 2 ^ p.eval x.length) + 1 + 2 ^ p.eval x.length := by
            omega
        _ ≤ _ := hb
        _ = _ := by congr 1
    · simp only [undelimit_delimit, decide_true, hv, hs, Bool.and_self]
  · rintro ⟨u, -, hu⟩
    rcases h : undelimit u with _ | ⟨v, pad⟩
    · simp only [h] at hu
      exact absurd hu Bool.false_ne_true
    · simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨⟨rfl, hv⟩, hs⟩ := hu
      exact ⟨v, hv, hs⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R9
