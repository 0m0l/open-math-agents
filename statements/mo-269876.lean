import Mathlib

/-!
# Markov modelling and validation at random observation times

Source: https://mathoverflow.net/questions/269876
Question by Andres Burbano (CC BY-SA).
Credit: @asieke

Study the sequence indexed by observation number. As Robert Israel
explains in the thread, predictions at a specified elapsed time are a
different problem. A path is a list in reverse chronological order.
A predictor gives the conditional law of the next observation, or
the initial distribution on the empty history. The likelihood is the
probability of the ordered path. State occupancy need not estimate the
initial law. We allow arbitrary initial distributions throughout.

For a finite collection of gaps, assume that given the history and next
gap g the next state has kernel K g. Let W give the conditional gap
probabilities. This covers exogenous independent gaps, with arbitrary
elapsed times as labels, and state-dependent choices. Independence
cannot simply be assumed for a general random schedule. We give the
exact criterion for discarding gaps. We also give a finite check if
the observation law has a d-dimensional linear representation, such
as a hidden Markov model, with no irreducibility assumption.

For one observed path we give an anytime validation test. Use a
precommitted sequential alternative Q, possibly using the past to
learn. Reject when the best homogeneous conditional likelihood fit is
at most α times the alternative path likelihood. Proportions among
exits from each state do maximize the former, using an arbitrary
self-loop row for unvisited states. The probability of ever rejecting
through any horizon is at most α under every homogeneous chain. We
also certify the inflation under multiplicative predictive errors or additive
row errors in total variation (including the initial distribution).
This test uses no independence of overlapping transitions or asymptotic
chi-square approximation. Failure to reject is no proof of the model.

The example samples a deterministic binary alternating signal. A gap
of one flips the state, a gap of two repeats it. Independent fair gaps
give fair transitions. Alternating gaps with a random initial phase
give the same first pair law, yet no homogeneous observation chain.
We prove that all positive-probability sample paths at 4k transitions
in this latter model give exactly the fair transition frequencies,
but the likelihood test against that model detects it with certainty
at an explicit sample size.

Related precedents include Barsotti et al., Estimating the transition
matrix of a Markov chain observed at random times, Stat. Probab. Lett.
(2014), Kemeny and Snell on lumpability, and the likelihood principle
of universal inference (Wasserman, Ramdas, Balakrishnan, 2020).
-/

namespace OMA.S_mo_269876
noncomputable section
open Finset

abbrev Predictor (S : Type) := List S → S → ℝ
abbrev Kernel (S : Type) := S → S → ℝ

variable {S G : Type}

def Row [Fintype S] (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def Valid [Fintype S] (Q : Predictor S) := ∀ h, Row (Q h)

def MatrixLaw [Fintype S] (P : Kernel S) := ∀ i, Row (P i)

def markov (π : S → ℝ) (P : Kernel S) : Predictor S
  | [] => π
  | i :: _ => P i

def like (Q : Predictor S) : List S → ℝ
  | [] => 1
  | i :: h => like Q h * Q h i

def Follows (Q : Predictor S) (P : Kernel S) : Prop :=
  ∀ (h : List S) (i j : S), like Q (j::i::h) = like Q (i::h) * P i j

def mix [Fintype G] (K : G → Kernel S) (w : S → G → ℝ) : Kernel S :=
  fun i j => ∑ g, w i g * K g i j

def observed [Fintype G] (π : S → ℝ) (K : G → Kernel S)
    (W : List S → S → G → ℝ) : Predictor S
  | [] => π
  | i :: h => mix K (W h) i

def state {d : ℕ} (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ)) :
    List S → (Fin d → ℝ)
  | [] => v
  | i :: h => T i (state v T h)

def LinearLaw (d : ℕ) (Q : Predictor S) :=
  ∃ (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ))
    (l : (Fin d → ℝ) →ₗ[ℝ] ℝ), ∀ h, like Q h = l (state v T h)

def visits [DecidableEq S] : List S → S → S → ℕ
  | j::i::h, a, b => visits (i::h) a b + if a=i ∧ b=j then 1 else 0
  | _, _, _ => 0

def empirical [DecidableEq S] [Fintype S] (h : List S) : Kernel S :=
  fun i j =>
    let t := ∑ b, (visits h i b : ℝ)
    if t = 0 then (if j = i then 1 else 0) else visits h i j / t

def fit [DecidableEq S] [Fintype S] (h : List S) :=
  ∏ i, ∏ j, empirical h i j ^ visits h i j

/-- Sum the true masses of first-alarm prefixes in the observation tree. -/
def alarm [DecidableEq S] [Fintype S] (R Q : Predictor S) (α : ℝ) :
    ℕ → List S → ℝ
  | 0, h => if fit h ≤ α * like Q h then like R h else 0
  | n+1, h => if fit h ≤ α * like Q h then like R h else
    ∑ i, alarm R Q α n (i::h)

def fair (_ : Bool) := (1/2 : ℝ)

def signal (g i j : Bool) : ℝ := if j = (if g then !i else i) then 1 else 0

def phase : List Bool → Bool → Bool → ℝ
  | [], _, _ => 1/2
  | a::_, i, g => if g = decide (a = i) then 1 else 0

def alternating := observed fair signal phase

theorem main :
    (∀ (S G : Type) [Fintype S] [Fintype G] (π : S → ℝ) (K : G → Kernel S)
      (W : List S → S → G → ℝ), Row π → (∀ g, MatrixLaw (K g)) →
      (∀ h i, Row (W h i)) →
      Valid (observed π K W) ∧
      (∀ P, Follows (observed π K W) P ↔
        ∀ h i, 0 < like (observed π K W) (i::h) → mix K (W h) i = P i) ∧
      (∀ w, (∀ h, W h = w) → MatrixLaw (mix K w) ∧
        Follows (observed π K W) (mix K w))) ∧
    (∀ (S : Type) (Q : Predictor S) (P : Kernel S) (d : ℕ), LinearLaw d Q →
      (Follows Q P ↔ ∀ h : List S, h.length < d → ∀ i j,
        like Q (j::i::h) = like Q (i::h) * P i j)) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (π : S → ℝ) (P : Kernel S),
      Row π → MatrixLaw P →
      (∀ h, MatrixLaw (empirical h) ∧
        like (markov π P) h ≤ like (markov π (empirical h)) h ∧
        like (markov π (empirical h)) h ≤ fit h) ∧
      (∀ (Q : Predictor S) (α : ℝ) (N : ℕ), Valid Q → 0 ≤ α →
        alarm (markov π P) Q α N [] ≤ α ∧
        (∀ (R : Predictor S) (ε : ℝ), Valid R → 0 ≤ ε →
          (∀ h, (∑ i, max (R h i - markov π P h i) 0) ≤ ε) →
          alarm R Q α N [] ≤ α + N*ε) ∧
        ∀ (R : Predictor S) (c : ℝ), Valid R → 1 ≤ c →
          (∀ h i, R h i ≤ c * markov π P h i) →
          alarm R Q α N [] ≤ c^N * α)) ∧
    (Valid alternating ∧
      (∀ h i, Row (phase h i)) ∧
      Follows (observed fair signal (fun _ _ => fair)) (fun _ => fair) ∧
      (∀ i j, like alternating [j,i] = 1/4) ∧
      (¬ ∃ P, Follows alternating P) ∧
      (∀ (k : ℕ), 0 < k → ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α →
        alarm alternating alternating α (4*k+1) [] = 1) ∧
      ∀ (k : ℕ), 0 < k → ∀ h : List Bool, h.length = 4*k+1 → 0 < like alternating h →
        (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
        ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h) := by
  sorry

end
end OMA.S_mo_269876
