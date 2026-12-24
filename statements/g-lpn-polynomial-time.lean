import Mathlib

/-!
# Learning parity with noise in polynomial time

Source: https://vaclavrozhon.github.io/TCS500/
Reference: A. Blum, A. Kalai, and H. Wasserman, "Noise-tolerant learning, the parity problem,
and the statistical query model", J. ACM 50(4), 2003.
Credit: @sbkoth

Open problem (TCS-6542): can learning parity with noise (LPN) at a constant noise rate
`η ∈ (0, 1/2)` be solved in randomized polynomial time from random labeled examples?

Conventions:
* For each fixed constant noise rate `η ∈ (0, 1/2)`, the learner `f` (allowed to depend on `η`)
  is computed by a polynomial-time Turing machine (`Turing.TM2ComputableInPolyTime` with finite
  stack alphabets `∀ k, Finite (machine.tm.Γ k)`) on Boolean strings.
* For secret dimension `n ≥ 1`, the learner receives `m = p.eval n` labeled examples
  `(aᵢ, ⟨s, aᵢ⟩ ⊕ eᵢ)` where `aᵢ` are i.i.d. uniform over `{0, 1}^n` and `eᵢ` are i.i.d.
  `Bernoulli(η)`, together with `r = q.eval n` uniformly random coin bits, for fixed polynomials
  `p, q : Polynomial ℕ`.
* Input encoding `encodeLPN` writes `n` in unary (`1^n 0`) followed by the `m` flattened rows
  `aᵢ ++ [bᵢ]` (each of length `n + 1`), followed by the `r` random coin bits. Thus the input
  length `n + 1 + m * (n + 1) + r` is polynomial in `n` and unambiguously parseable.
* `main` states the affirmative answer: for every constant `η ∈ (0, 1/2)`, there is a randomized
  polynomial-time learner that recovers every secret `s : Fin n → Bool` with probability at least
  `2/3`. (A proof of either `main` or its negation resolves the problem. By random
  self-reducibility of LPN, worst-case `s` and uniformly random `s` are equivalent.)
-/

namespace OMA.S_g_lpn_polynomial_time

/-- Inner product modulo 2 of two length-`n` Boolean vectors. -/
def dotMod2 {n : ℕ} (s a : Fin n → Bool) : Bool :=
  (Finset.univ.filter (fun j : Fin n => s j && a j)).card % 2 == 1

/-- Probability mass of a noise vector `e : Fin m → Bool` with i.i.d. `Bernoulli(η)` entries. -/
def bernoulliWeight {m : ℕ} (η : ℝ) (e : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if e i then η else 1 - η

/-- Self-delimiting bit encoding of `n` (in unary) followed by `m` labeled examples
`(A i, b i)`. -/
def encodeLPN {n m : ℕ} (A : Fin m → Fin n → Bool) (b : Fin m → Bool) : List Bool :=
  (List.replicate n true ++ [false]) ++
    (List.ofFn (fun i : Fin m => List.ofFn (A i) ++ [b i])).flatten

/-- Exact probability that `f` outputs `List.ofFn s` given `m` random LPN examples with noise
rate `η` and `r` uniformly random coin bits. -/
noncomputable def lpnSuccessProb (η : ℝ) (f : List Bool → List Bool)
    (n m r : ℕ) (s : Fin n → Bool) : ℝ :=
  (∑ A : Fin m → Fin n → Bool,
    ∑ e : Fin m → Bool,
      ∑ c : Fin r → Bool,
        if f (encodeLPN A (fun i => xor (dotMod2 s (A i)) (e i)) ++ List.ofFn c) =
            List.ofFn s then
          bernoulliWeight η e
        else 0) / (2 : ℝ) ^ (m * n + r)

/-- Can learning parity with noise (for every constant noise rate `η ∈ (0, 1/2)`) be solved in
randomized polynomial time from random examples? (A proof of either this statement or its negation
resolves the problem.) -/
theorem main :
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∃ (f : List Bool → List Bool) (p q : Polynomial ℕ),
        (∃ machine : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
          (id : List Bool → List Bool) f,
          ∀ k, Finite (machine.tm.Γ k)) ∧
        ∀ n : ℕ, 1 ≤ n →
          ∀ s : Fin n → Bool,
            (2 / 3 : ℝ) ≤ lpnSuccessProb η f n (p.eval n) (q.eval n) s := by
  sorry

end OMA.S_g_lpn_polynomial_time
