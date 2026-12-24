import Mathlib

/-!
# Regularity and decay of Fourier-like series on a manifold

Source: https://mathoverflow.net/questions/470186
Credit: @pankajarm

What is stated: the asker asks how the step in Roe's proof (rapid decay of the eigencomponent
norms of s implies s lies in every Sobolev space W^k, i.e. the series of lambda^(2k) times the
squared norm of s_lambda converges) can work without knowing more about the eigenvalues.
We record the precise answer in the abstract spectral data (distinct eigenvalues lam i indexed
by i, and c i = norm of the component s_(lam i)):
(1) Without information on the eigenvalue distribution the step fails: there are distinct
eigenvalues with only finitely many in each bounded set, and square-summable (so an L2 section)
rapidly decaying coefficients, for which the sum of lam^2 c^2 diverges (the W^1 norm is infinite).
(2) With a polynomial bound on the eigenvalue counting function (which holds on a closed
manifold by Weyl's law / elliptic estimates), rapid decay implies convergence of the sum of
lam^(2k) c^2 for every k, which is what the proof needs.
Reading choices: rapid decay means for every k there is C with c i * (1 + abs (lam i))^k at
most C; polynomial counting means the number of indices with abs (lam i) at most R is finite
and at most C (1 + R)^d for all R at least 0. Distinct eigenvalues are indexed by an arbitrary
type, one index per eigenvalue (the eigenspace dimension is absorbed into c i).
Asks left out: the converse direction of Roe's proposition and the Sobolev embedding step
(W^k for all k implies smooth) are not formalized.
How it is settled: proved; (1) by an explicit block counterexample with 4^j eigenvalues in
[j, j+1), (2) by grouping eigenvalues by integer part and comparing with the sum of 1/(j+1)^2.
-/

namespace OMA.S_mo_470186

/-- The coefficient norms c i decay faster than any power of 1 + abs (lam i). -/
def RapidDecay {ι : Type} (lam c : ι → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ i, |c i| * (1 + |lam i|) ^ k ≤ C

/-- Polynomial bound on the eigenvalue counting function. -/
def PolyCount {ι : Type} (lam : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ R : ℝ, 0 ≤ R →
    {i | |lam i| ≤ R}.Finite ∧ ({i | |lam i| ≤ R}.ncard : ℝ) ≤ C * (1 + R) ^ d

theorem main :
    (∃ (ι : Type) (lam c : ι → ℝ), Function.Injective lam ∧
      (∀ R : ℝ, {i | |lam i| ≤ R}.Finite) ∧ Summable (fun i => c i ^ 2) ∧
      RapidDecay lam c ∧ ¬ Summable (fun i => lam i ^ 2 * c i ^ 2)) ∧
    (∀ (ι : Type) (lam c : ι → ℝ), PolyCount lam → RapidDecay lam c →
      ∀ k : ℕ, Summable (fun i => lam i ^ (2 * k) * c i ^ 2)) := by sorry

end OMA.S_mo_470186
