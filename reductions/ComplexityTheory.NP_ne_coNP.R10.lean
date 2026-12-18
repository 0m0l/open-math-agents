import FormalConjectures.Millennium.PvsNP

/-!
# Fixed-polynomial co-nondeterministic lower bounds for linear `NTIME` imply `NP ≠ coNP`

Let `NLIN` be linear nondeterministic time in certificate form: `L ∈ NLIN` iff there is a
verifier `R` computed by a multi-stack Turing machine (`Turing.TM2ComputableInTime`) in time
`a * (n + 1)` on encoded inputs of length `n`, such that `L x` holds iff some certificate `w`
with `|w| ≤ |x|` has `R (x, w)`. For an exponent `k`, say that `M` is in
`coNTIME_k` if the complement of `M` has a verifier `S` running in time `C * (n ^ k + 1)` on
encoded inputs of length `n`, with certificates of length at most `C * (|x| ^ k + 1)`.
`coNP` is the union of the classes `coNTIME_k`.

`H1` says that for every fixed `k`, some `NLIN` language is outside `coNTIME_k`. This is
equivalent to `NP ≠ coNP`: the direction proved here is the universal-language argument, and the
converse is padding (if `NLIN ⊆ coNTIME_k`, padding an `NP` language into `NLIN` shows that it
is in `coNP`).

The proof of `main`, assuming `NP = coNP`:
* There is a universal `NLIN` problem `U ∈ NP` (`H2`): every `NLIN` language `L` reduces to `U`
  by a map `f` computable in linear time with linear encoded output length.
* Under `NP = coNP`, the complement of `U` has an `NP` verifier `S` with certificate bound `q`.
  The machine for `S` runs in polynomial time `t`. With `k = deg t + deg q + 1`, the lemma
  `poly_bound` (`p(n) ≤ p(1) * (n ^ (deg p + 1) + 1)`) puts the running time of `S` below
  `2 t(1) * (n ^ k + 1)`.
* For `L ∈ NLIN`, the complement of `L` is verified by
  `S' (x, w) = (|w| ≤ q |f x|) && S (f x, w)`. Its running time is `O(n ^ k)` (`H3`: compute
  `f` on the first component, compare the certificate length with `q`, then run `S`), and
  `|f x| = O(|x|)` gives the certificate bound `q (|f x|) = O(|x| ^ k)` (lemma `poly_linear`).
  So every `NLIN` language is in `coNTIME_k`, which contradicts `H1` at this `k`.

`H2` is verbatim the universal-machine hypothesis `H2` of `ComplexityTheory.P_ne_NP.R14`, so one
construction serves both trees. `H3` (sequential composition of multi-stack machines with the
obvious time bound) is a construction in the Turing-machine model. `H1` is the open core.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R10

open ComplexityTheory BitstringEncoding

/-- For every exponent `k`, some language in linear nondeterministic time (a verifier running
in time `a * (n + 1)`, certificates no longer than the input) is not in `coNTIME_k`: its
complement has no verifier running in time `C * (n ^ k + 1)` with certificates of length at most
`C * (|x| ^ k + 1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ L : DecisionProblem,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ (S : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode S),
        (∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)) ∧
        ∀ x : List Bool, L x = false ↔
          ∃ w : List Bool, w.length ≤ C * (x.length ^ k + 1) ∧ S (x, w) = true

/-- A universal problem for linear nondeterministic time lies in `NP`: every language in linear
nondeterministic time reduces to it by a map computable in linear time whose output has linear
encoded length. -/
def H2 : Prop :=
  ∃ U : DecisionProblem, U ∈ NP ∧
    ∀ L : DecisionProblem,
      (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
          (c : Turing.TM2ComputableInTime
            (BitstringEncoding.toEncoding :
              Computability.Encoding (List Bool × List Bool) Bool).encode
            (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
          (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) →
      ∃ (f : List Bool → List Bool) (b : ℕ),
        (∃ c : Turing.TM2ComputableInTime
            (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
            (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f,
          ∀ n : ℕ, c.time n ≤ b * (n + 1)) ∧
        (∀ x : List Bool,
          ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
            (f x)).length ≤
          b * (((BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool) Bool).encode x).length + 1)) ∧
        ∀ x : List Bool, L x = U (f x)

/-- Composition on the first component: apply a linear-time, linear-output map `f` to the input
part, check the certificate length against a polynomial `q` of degree below `k`, and run a
verifier of running time `a * (n ^ k + 1)`. The result runs in time `C * (n ^ k + 1)`. -/
def H3 : Prop :=
  ∀ (S : List Bool × List Bool → Bool) (f : List Bool → List Bool) (q : Polynomial ℕ)
    (a b k : ℕ), q.natDegree < k →
    (∃ c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding :
          Computability.Encoding (List Bool × List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode S,
      ∀ n : ℕ, c.time n ≤ a * (n ^ k + 1)) →
    (∃ c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode f,
      ∀ n : ℕ, c.time n ≤ b * (n + 1)) →
    (∀ x : List Bool,
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (f x)).length ≤
      b * (((BitstringEncoding.toEncoding :
        Computability.Encoding (List Bool) Bool).encode x).length + 1)) →
    ∃ C : ℕ, ∃ c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding :
          Computability.Encoding (List Bool × List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
        (fun xw : List Bool × List Bool =>
          decide (xw.2.length ≤ q.eval (f xw.1).length) && S (f xw.1, xw.2)),
      ∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)

/-- The encoding of a bit list has three symbols per bit. -/
theorem encode_length (x : List Bool) :
    ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length
      = 3 * x.length := by
  induction x with
  | nil => simp [BitstringEncoding.toEncoding]
  | cons b t ih =>
    simp [BitstringEncoding.toEncoding] at ih ⊢
    rw [ih]
    have : (bitEncode b).length = 1 := by cases b <;> rfl
    omega

/-- A polynomial with natural coefficients is bounded by `p(1) * (n ^ (deg p + 1) + 1)`. -/
theorem poly_bound (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n ^ (p.natDegree + 1) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    apply Finset.sum_le_sum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [Nat.pos_iff_ne_zero.mp hi]
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simp only [one_pow, mul_one]
    apply Nat.mul_le_mul_left
    have h1 : n ^ i ≤ n ^ (p.natDegree + 1) :=
      Nat.pow_le_pow_right hn (by have := Finset.mem_range.mp hi; omega)
    omega

/-- Evaluation of a polynomial with natural coefficients is monotone. -/
theorem eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- A lower power is bounded by a higher power plus one. -/
theorem pow_le_pow_succ (n j k : ℕ) (h : j ≤ k) : n ^ j ≤ n ^ k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [Nat.pos_iff_ne_zero.mp hj]
  · have := Nat.pow_le_pow_right hn h
    omega

/-- `(n + 1) ^ k ≤ 2 ^ k * (n ^ k + 1)`. -/
theorem succ_pow_le (n k : ℕ) : (n + 1) ^ k ≤ 2 ^ k * (n ^ k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, one_pow]
    exact le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · calc (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * n ^ k := mul_pow 2 n k
      _ ≤ 2 ^ k * (n ^ k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- A polynomial of degree below `k`, evaluated at a linear function of `n`, is `O(n ^ k)`. -/
theorem poly_linear (q : Polynomial ℕ) (B k : ℕ) (hk : q.natDegree < k) :
    ∃ C : ℕ, ∀ n m : ℕ, m ≤ B * (n + 1) → q.eval m ≤ C * (n ^ k + 1) := by
  refine ⟨q.eval 1 * ((B + 1) ^ k * 2 ^ k + 1), fun n m hm => ?_⟩
  have hq := poly_bound q m
  have hmono : q.eval m ≤ q.eval ((B + 1) * (n + 1)) :=
    eval_mono q (le_trans hm (Nat.mul_le_mul_right _ (Nat.le_succ B)))
  have h1 := poly_bound q ((B + 1) * (n + 1))
  have hpos : 1 ≤ (B + 1) * (n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : ((B + 1) * (n + 1)) ^ (q.natDegree + 1) ≤ ((B + 1) * (n + 1)) ^ k :=
    Nat.pow_le_pow_right hpos hk
  have h3 : ((B + 1) * (n + 1)) ^ k ≤ (B + 1) ^ k * 2 ^ k * (n ^ k + 1) := by
    rw [mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ (succ_pow_le n k)
  have h4 : 1 ≤ n ^ k + 1 := Nat.le_add_left 1 _
  calc q.eval m ≤ q.eval ((B + 1) * (n + 1)) := hmono
    _ ≤ q.eval 1 * (((B + 1) * (n + 1)) ^ (q.natDegree + 1) + 1) := h1
    _ ≤ q.eval 1 * ((B + 1) ^ k * 2 ^ k * (n ^ k + 1) + (n ^ k + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = q.eval 1 * ((B + 1) ^ k * 2 ^ k + 1) * (n ^ k + 1) := by ring

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.NP_ne_coNP := by
  intro h1 h2 h3 same
  obtain ⟨U, hU, hred⟩ := h2
  have hUco : U ∈ coNP := same ▸ hU
  obtain ⟨q, S, ⟨c⟩, hSq⟩ := hUco
  set k := c.time.natDegree + q.natDegree + 1 with hkdef
  have hqk : q.natDegree < k := by omega
  have hS : ∃ c' : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding :
        Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode S,
      ∀ n : ℕ, c'.time n ≤ (2 * c.time.eval 1) * (n ^ k + 1) := by
    refine ⟨c.toTM2ComputableInTime, fun n => ?_⟩
    have hb := poly_bound c.time n
    have hp := pow_le_pow_succ n (c.time.natDegree + 1) k (by omega)
    calc c.toTM2ComputableInTime.time n = c.time.eval n := rfl
      _ ≤ c.time.eval 1 * (n ^ (c.time.natDegree + 1) + 1) := hb
      _ ≤ c.time.eval 1 * (2 * (n ^ k + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * c.time.eval 1 * (n ^ k + 1) := by ring
  obtain ⟨L, hlin, hnot⟩ := h1 k
  obtain ⟨f, b, hf, hlen, hLU⟩ := hred L hlin
  obtain ⟨C₁, c₁, hc₁⟩ := h3 S f q (2 * c.time.eval 1) b k hqk hS hf hlen
  obtain ⟨C₂, hC₂⟩ := poly_linear q (3 * b) k hqk
  apply hnot (C₁ + C₂)
  refine ⟨_, c₁, fun n => le_trans (hc₁ n) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    fun x => ?_⟩
  have hfx : (f x).length ≤ 3 * b * (x.length + 1) := by
    have := hlen x
    rw [encode_length, encode_length] at this
    nlinarith
  have hbound : q.eval (f x).length ≤ (C₁ + C₂) * (x.length ^ k + 1) :=
    le_trans (hC₂ x.length _ hfx) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hcompl : L x = false ↔ ∃ w : List Bool, w.length ≤ q.eval (f x).length ∧
      S (f x, w) = true := by
    rw [← hSq (f x), hLU x]
    simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_eq_true']
  rw [hcompl]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, le_trans hw hbound, by simp [hw, hs]⟩
  · rintro ⟨w, -, hs⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨w, hs.1, hs.2⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R10
