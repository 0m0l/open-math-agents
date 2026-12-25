/-
Big cone threshold sigma(L) and Seshadri constant epsilon(L) on Fano manifolds

Source: https://mathoverflow.net/questions/356217
Given a Fano manifold X of dimension n and an ample line bundle L on X, define
  sigma(L, x) = sup {t > 0 : mu^* L - t E is big}
  epsilon(L, x) = sup {t > 0 : mu^* L - t E is ample}
for the blow-up mu : Y -> X at x with exceptional divisor E, and set
sigma(L) = sup_x sigma(L, x) and epsilon(L) = inf_x epsilon(L, x).
The question asks for uniform upper bounds on sigma(L) and lower bounds on
epsilon(L), remarking that sigma(L) * epsilon(L)^(n-1) <= L^n, and mentioning
del Pezzo surfaces S_r = Bl_{p_1,...,p_r}(P^2).

We formalize the exact intersection-theoretic inequalities and S_r geometry:
1. Blow-up intersection pairing identity (for all n >= 1):
   On mu : Y -> X at a smooth point with (mu^* L)^n = L^n, mixed terms = 0,
   and E^n = (-1)^(n-1), the binomial expansion gives
   (mu^* L - t E) . (mu^* L - s E)^(n-1) = L^n - t * s^(n-1).
   Hence non-negativity of pairing a big (pseudoeffective) class with (n-1)
   ample (nef) classes yields t * s^(n-1) <= L^n.
2. Supremum/infimum theorem (the question's exact key remark):
   For any point set X and bounded positive threshold families B x, A x
   satisfying t * s^(n-1) <= Ln for all x in X, t in B x, s in A x:
   - pointwise: sigma_x * epsilon_x^(n-1) <= Ln,
   - global: sigma * epsilon^(n-1) <= Ln (where sigma = sSup_x sigma_x and
     epsilon = sInf_x epsilon_x),
   - hence any lower bound 0 < c <= epsilon yields the upper bound
     sigma <= Ln / c^(n-1),
   - and since ample subseteq big (epsilon_x <= sigma_x), we have
     epsilon_x^n <= Ln and epsilon^n <= Ln.
3. Exact equality on P^n with L = O(1) (L^n = 1): sigma = epsilon = 1 gives
   sigma * epsilon^(n-1) = 1 = L^n.
4. Del Pezzo blow-ups S_r = Bl_{p_1,...,p_r}(P^2) (0 <= r <= 8):
   With Picard lattice Z^{r+1} (H^2 = 1, E_i^2 = -1, orthogonal) and
   anticanonical class -K_{S_r} = 3 H - sum E_i:
   - (-K_{S_r})^2 = 9 - r > 0 (so -K_{S_r} is big/ample for r <= 8, while
     (-K_{S_9})^2 = 0 is the rational elliptic surface boundary),
   - (-K_{S_r}) . E_i = 1 for every exceptional curve E_i (so epsilon <= 1),
   - for r >= 1, (-K_{S_r}) . (H - E_i) = 2 (lines through p_i),
   - for r >= 2, (-K_{S_r}) . (H - E_i - E_j) = 1 (lines through p_i, p_j),
   - for r = 8 (L^2 = 1), epsilon = 1 implies sigma <= 1.

Not formalized: Seshadri positivity lower bounds for general Fano manifolds
in terms of n, L^n, (-K_X)^n (the open research question).

Conventions: real thresholds and suprema/infima live in R; Picard intersection
pairing on S_r is modeled explicitly on Z x (Fin r -> Z).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_356217

/-- Binomial expansion of (mu^* L - t E) . (mu^* L - s E)^(n-1) on a point blow-up
where (mu^* L)^n = Ln, mixed terms vanish, and E^n = (-1)^(n-1). -/
noncomputable def blowupPair (n : ℕ) (Ln t s : ℝ) : ℝ :=
  Ln + (-t) * ((-s) ^ (n - 1)) * ((-1 : ℝ) ^ (n - 1))

/-- Intersection pairing on Pic(Bl_{p_1,...,p_r} P^2) = Z * H oplus Z^r. -/
def delPezzoPair {r : ℕ} (D1 D2 : ℤ × (Fin r → ℤ)) : ℤ :=
  D1.1 * D2.1 - ∑ i : Fin r, D1.2 i * D2.2 i

/-- Anticanonical divisor -K_{S_r} = 3 H - sum E_i on S_r. -/
def antiCan (r : ℕ) : ℤ × (Fin r → ℤ) := (3, fun _ => -1)

/-- Exceptional divisor E_i on S_r. -/
def excDiv {r : ℕ} (i : Fin r) : ℤ × (Fin r → ℤ) := (0, fun j => if j = i then 1 else 0)

theorem main : (∀ (n : ℕ) (Ln t s : ℝ), 1 ≤ n → blowupPair n Ln t s = Ln - t * s ^ (n - 1) ∧ (0 ≤ blowupPair n Ln t s ↔ t * s ^ (n - 1) ≤ Ln)) ∧ (∀ (n : ℕ) (Ln : ℝ) (B A : Set ℝ), 1 ≤ n → 0 < Ln → B.Nonempty → A.Nonempty → (∀ t ∈ B, 0 ≤ t) → (∀ s ∈ A, 0 ≤ s) → BddAbove B → (∀ t ∈ B, ∀ s ∈ A, t * s ^ (n - 1) ≤ Ln) → sSup B * (sSup A) ^ (n - 1) ≤ Ln ∧ (B ⊇ A → BddAbove A → (sSup A) ^ n ≤ Ln)) ∧ (∀ (X : Type) [Nonempty X] (n : ℕ) (Ln : ℝ) (sig eps : X → ℝ), 1 ≤ n → (∀ x, 0 ≤ sig x) → (∀ x, 0 ≤ eps x) → (∀ x, eps x ≤ sig x) → BddAbove (Set.range sig) → BddBelow (Set.range eps) → (∀ x, sig x * (eps x) ^ (n - 1) ≤ Ln) → sSup (Set.range sig) * (sInf (Set.range eps)) ^ (n - 1) ≤ Ln ∧ (sInf (Set.range eps)) ^ n ≤ Ln ∧ (∀ c : ℝ, 0 < c → c ≤ sInf (Set.range eps) → sSup (Set.range sig) ≤ Ln / c ^ (n - 1))) ∧ (∀ (n : ℕ), 1 ≤ n → (1 : ℝ) * (1 : ℝ) ^ (n - 1) = 1) ∧ (∀ r : ℕ, delPezzoPair (antiCan r) (antiCan r) = 9 - (r : ℤ) ∧ (r ≤ 8 → 0 < delPezzoPair (antiCan r) (antiCan r)) ∧ (∀ i : Fin r, delPezzoPair (antiCan r) (excDiv i) = 1) ∧ (∀ i : Fin r, delPezzoPair (antiCan r) (1, fun j => if j = i then -1 else 0) = 2) ∧ (∀ i j : Fin r, i ≠ j → delPezzoPair (antiCan r) (1, fun k => if k = i ∨ k = j then -1 else 0) = 1)) ∧ (delPezzoPair (antiCan 9) (antiCan 9) = 0 ∧ delPezzoPair (antiCan 8) (antiCan 8) = 1 ∧ (∀ s : ℝ, 1 ≤ s → s * (1 : ℝ) ^ 1 ≤ 1 → s = 1)) := by sorry

end OMA.S_mo_356217
