import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# NP = coNP collapses the linear-exponential hierarchy into `NE`

This reduction combines the Meyer–Stockmeyer collapse of the polynomial hierarchy with linear
padding. If `NP = coNP`, then every language at every finite level of the exponential hierarchy
with linear exponent (`Σₖᴱ`) is in `NE = NTIME(2^O(n))`. Contrapositively, a single language of
this hierarchy outside `NE` gives the target. That separation is `H4`.

The classes, over the bitstring encoding used by `ComplexityTheory.IsPolyTime`:
* the polynomial hierarchy is defined by quantifier alternation, writing the pair `(x, w)` as
  `delimit x ++ w`: `Σ₀ᴾ = P`, and `L ∈ Σₖ₊₁ᴾ` iff there are a polynomial `p` and a language
  `M` with `Mᶜ ∈ Σₖᴾ` such that `L x` holds iff some `w` with `|w| ≤ p |x|` has
  `M (delimit x ++ w)`;
* `NE` is the certificate class with a polynomial-time verifier and certificates of length at
  most `2 ^ (c |x| + c)` for a constant `c`. The verifier runs in time polynomial in
  `|x| + 2 ^ (c |x| + c)`, so this is nondeterministic time `2 ^ O(n)`;
* `L ∈ Σₖᴱ` iff for some constant `c` the padded language
  `{delimit x ++ 1^(2^(c|x|+c)) | x ∈ L}` agrees on padded inputs with a `Σₖᴾ` language.
  This is the padding characterization of the `k`-th level of the exponential hierarchy with
  linear exponent.

The proof of `main`. Assume `NP = coNP`.
* By induction on `k`, `Σₖᴾ ⊆ NP`. Level `0` is `P ⊆ NP` (`H1`). At level `k + 1` the induction
  hypothesis puts `Mᶜ` in `NP`, so `M ∈ coNP = NP` with a verifier `R`. The language is then
  verified by one delimited witness `delimit w ++ v`, checking both length bounds and running
  `R` (`H2`).
* Let `L ∈ Σₖᴱ` via `c` and `L' ∈ Σₖᴾ`. Then `L' ∈ NP` with a verifier `S` and bound `q`. A
  certificate for `x ∈ L` is `delimit v ++ 1^(2^(c|x|+c))`, where `v` is an `S`-certificate for
  the padded input. The unpadding verifier checks the padding carried by the certificate and
  the length of `v`, rebuilds the padded input and runs `S` (`H3`). The certificate length is
  at most `2 q(m) + 1 + 2^(c n + c)` with `m = 2n + 1 + 2^(c n + c)`, and `cert_bound` bounds
  this by `2 ^ (c' n + c')` with `c' = q(1) + 2 + (deg q + 1)(c + 2)`. So `L ∈ NE`, which
  contradicts `H4`.

`H1`, `H2` and `H3` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. `H1` and `H2` are the hypotheses of the `R8` reduction. `H4` is
the open separation `EH ⊄ NE`. It is implied by `NE ≠ coNE` (a language of `coNE` lies at
level `2` of this hierarchy), so it is weaker than the cores `NEXP ≠ coNEXP` of `R9` and
`NE ≠ coNE` of `R2.H2.R1`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R13

open ComplexityTheory BitstringEncoding

/-- A decider read through the first component of a pair is still polynomial-time. -/
def H1 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool => D xw.1)

/-- Two witnesses joined by `delimit` can be checked in polynomial time, with both length
bounds and a polynomial-time verifier on the extended input. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun xt : List Bool × List Bool =>
      match undelimit xt.2 with
      | none => false
      | some (w, v) => decide (w.length ≤ p.eval xt.1.length) &&
          decide (v.length ≤ q.eval (delimit xt.1 ++ w).length) && R (delimit xt.1 ++ w, v))

/-- The unpadding verifier is polynomial-time: parse the certificate `u` as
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

/-- Some language at a finite level of the linear-exponential hierarchy is not in `NE`: its
padding by `1^(2^(c|x|+c))` agrees on padded inputs with a language `L'` at level `k` of the
polynomial hierarchy, but it has no polynomial-time verifier with certificates of length at
most `2 ^ (c' |x| + c')` for any constant `c'`. -/
def H4 : Prop :=
  ∃ (k c : ℕ) (L L' : DecisionProblem),
    L' ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem) ∧
    (∀ x : List Bool, L x = L' (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true)) ∧
    ¬ ∃ (c' : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (c' * x.length + c') ∧ R (x, w) = true

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- `P ⊆ NP`, from a verifier that ignores its witness. -/
theorem P_sub_NP (lift : H1) (L : DecisionProblem) (hL : L ∈ P) : L ∈ NP := by
  refine ⟨0, fun xw => L xw.1, lift L hL, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, -, hw⟩
    exact hw

/-- A bounded existential projection of an `NP` language is in `NP`. -/
theorem exists_mem_NP (merge : H2) (L M : DecisionProblem) (p : Polynomial ℕ) (hM : M ∈ NP)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      M (delimit x ++ w) = true) : L ∈ NP := by
  obtain ⟨q, R, hR, hq⟩ := hM
  refine ⟨2 * p + 1 + q.comp (2 * Polynomial.X + 1 + p), _, merge p q R hR, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hMw⟩ := (hL x).1 hx
    obtain ⟨v, hv, hRv⟩ := (hq (delimit x ++ w)).1 hMw
    refine ⟨delimit w ++ v, ?_, ?_⟩
    · have hz : (delimit x ++ w).length ≤ 2 * x.length + 1 + p.eval x.length := by
        simp only [List.length_append, length_delimit]; omega
      have hm := eval_mono_nat q hz
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        at hv hm ⊢
      omega
    · simp only [undelimit_delimit, hw, hv, hRv, decide_true, Bool.and_self]
  · rintro ⟨t, -, ht⟩
    simp only at ht
    split at ht
    · exact absurd ht Bool.false_ne_true
    · rename_i w v _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hw, hv⟩, hRv⟩ := ht
      exact (hL x).2 ⟨w, hw, (hq _).2 ⟨v, hv, hRv⟩⟩

/-- If `NP = coNP`, every level of the polynomial hierarchy is contained in `NP`. -/
theorem sigma_mem_NP (lift : H1) (merge : H2) (eq : NP = coNP) (k : ℕ) (L : DecisionProblem)
    (hk : L ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem)) : L ∈ NP := by
  induction k generalizing L with
  | zero => exact P_sub_NP lift L hk
  | succ k ih =>
    obtain ⟨p, M, hM, hL⟩ := hk
    have hMco : M ∈ coNP := ih (Mᶜ) hM
    rw [← eq] at hMco
    exact exists_mem_NP merge L M p hMco hL

/-- A polynomial with natural coefficients grows at most like `q(1) * m ^ deg q`. -/
theorem poly_le (q : Polynomial ℕ) (m : ℕ) (hm : 1 ≤ m) :
    q.eval m ≤ q.eval 1 * m ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- The certificate bound: `2 q(m) + 1 + 2^P ≤ 2 ^ E` where `m = 2n + 1 + 2^P` and
`E = q(1) + 2 + (deg q + 1)(P + 2n + 2)`. -/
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

/-- Under `H3`, a language whose padding by `1^(2^(c|x|+c))` agrees with an `NP` language on
padded inputs is in `NE`. -/
theorem unpad_mem_NE (unpad : H3) (c : ℕ) (L L' : DecisionProblem) (hL' : L' ∈ NP)
    (hL : ∀ x : List Bool,
      L x = L' (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true)) :
    ∃ (c' : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ (c' * x.length + c') ∧ R (x, w) = true := by
  obtain ⟨q, S, hS, hq⟩ := hL'
  refine ⟨q.eval 1 + 2 + (q.natDegree + 1) * (c + 2), _, unpad c q S hS, fun x => ?_⟩
  rw [hL x, hq]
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

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro lift merge unpad ⟨k, c, L, L', hk, hL, hnot⟩ eq
  exact hnot (unpad_mem_NE unpad c L L' (sigma_mem_NP lift merge eq k L' hk) hL)

end OMA.R_ComplexityTheory_NP_ne_coNP_R13
