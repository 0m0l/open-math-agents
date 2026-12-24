import Mathlib

/-!
# Codimension of the complement of the stable locus in vector bundle moduli

Source: https://mathoverflow.net/questions/404698 (question body and comments by
users discussing the genus-2 rank-2 fixed-determinant Kummer surface exception and
the codimension formula `2k(r-k)(g-1) - 1` for strictly semistable strata of
`M(r)`).

## Formalized claims

1. For any genus `g >= 2`, rank `r >= 2`, and proper splitting `0 < k < r`, the
   dimension of the moduli space `M(r, d)` (`moduliDim r g = r^2(g-1) + 1`) and
   the fixed-determinant moduli space (`fixedDetDim r g = (r^2-1)(g-1)`) both
   exceed the corresponding strictly semistable stratum (`M(k) x M(r-k)`, resp.
   fixed-determinant factors plus Jacobian twist of dimension `g`) by the exact
   codimension `ssCodim r k g = 2k(r-k)(g-1) - 1`, which is symmetric in `k` and
   `r - k` and at least `1`.
2. For every multi-summand polystable type `rs : List Nat` with `rs.length >= 2`,
   every part positive, and `rs.sum = r`, the stratum codimension
   `polyStratumCodim rs g = (r^2 - sum r_i^2)(g-1) - (t-1)` matches the exact
   dimension drop in both the unfixed- and fixed-determinant moduli spaces and is
   at least `ssCodim r 1 g = 2(r-1)(g-1) - 1`, with equality if and only if
   `rs = [1, r - 1]` or `rs = [r - 1, 1]`.
3. Threshold and exception: for all `g >= 3, r >= 2, 0 < k < r` and for all
   `g = 2, r >= 3, 0 < k < r`, `ssCodim r k g >= 3 >= 2`; whereas for
   `g = 2, r = 2, k = 1`, `ssCodim 2 1 2 = 1` (fixed-determinant moduli of
   dimension `3` and strictly semistable Kummer locus of dimension `2`).
4. General degree `d : Int`: letting `m = r / gcd(r, |d|)`, a splitting of rank
   `k` has the same slope `d_1 / k = d / r` if and only if `m | k`; hence for
   `gcd(r, |d|) = 1` no strictly semistable splitting exists, while for
   `gcd(r, |d|) >= 2` one exists and every such stratum has codimension at least
   `ssCodim r m g`.
5. Schur's lemma for finite-rank slope-stable objects over a field `k`: given a
   finite-dimensional `k`-vector space `V` with an additive degree function
   satisfying strict slope stability on proper nonzero subspaces, every nonzero
   endomorphism is bijective, and if `k` is algebraically closed and `dim V > 0`,
   every endomorphism is a scalar multiple of the identity.

## What is not formalized

The GIT construction of `M(r, d)` and `SU_X(r, L)`, Narasimhan-Ramanan's
identification of the singular locus with the strictly semistable locus, the
actual algebraic category of coherent sheaves on a Riemann surface, and the
parabolic bundle case are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_404698

def moduliDim (r g : ℕ) : ℕ := r ^ 2 * (g - 1) + 1

def fixedDetDim (r g : ℕ) : ℕ := (r ^ 2 - 1) * (g - 1)

def splitStratumDim (r k g : ℕ) : ℕ := moduliDim k g + moduliDim (r - k) g

def fixedDetSplitDim (r k g : ℕ) : ℕ := fixedDetDim k g + fixedDetDim (r - k) g + g

def ssCodim (r k g : ℕ) : ℕ := 2 * k * (r - k) * (g - 1) - 1

def sumSq (rs : List ℕ) : ℕ := (rs.map (fun a => a ^ 2)).sum

def polyModuliDim (rs : List ℕ) (g : ℕ) : ℕ := (rs.map (fun a => moduliDim a g)).sum

def polyFixedDetDim (rs : List ℕ) (g : ℕ) : ℕ :=
  (rs.map (fun a => fixedDetDim a g)).sum + (rs.length - 1) * g

def polyStratumCodim (rs : List ℕ) (g : ℕ) : ℕ :=
  (rs.sum ^ 2 - sumSq rs) * (g - 1) - (rs.length - 1)

def sameSlope (r : ℕ) (d : ℤ) (k : ℕ) (d₁ : ℤ) : Prop :=
  d₁ * (r : ℤ) = d * (k : ℤ)

theorem main : (∀ g r k : ℕ, 2 ≤ g → 2 ≤ r → 0 < k → k < r → splitStratumDim r k g + ssCodim r k g = moduliDim r g ∧ fixedDetSplitDim r k g + ssCodim r k g = fixedDetDim r g ∧ ssCodim r k g = ssCodim r (r - k) g ∧ 1 ≤ ssCodim r k g) ∧ (∀ (g : ℕ) (rs : List ℕ), 2 ≤ g → 2 ≤ rs.length → (∀ a ∈ rs, 1 ≤ a) → polyModuliDim rs g + polyStratumCodim rs g = moduliDim rs.sum g ∧ polyFixedDetDim rs g + polyStratumCodim rs g = fixedDetDim rs.sum g ∧ ssCodim rs.sum 1 g ≤ polyStratumCodim rs g ∧ (polyStratumCodim rs g = ssCodim rs.sum 1 g ↔ rs = [1, rs.sum - 1] ∨ rs = [rs.sum - 1, 1])) ∧ (∀ g r k : ℕ, 3 ≤ g → 2 ≤ r → 0 < k → k < r → 3 ≤ ssCodim r k g) ∧ (∀ r k : ℕ, 3 ≤ r → 0 < k → k < r → 3 ≤ ssCodim r k 2) ∧ (ssCodim 2 1 2 = 1 ∧ fixedDetDim 2 2 = 3 ∧ fixedDetSplitDim 2 1 2 = 2) ∧ (∀ (r : ℕ) (d : ℤ), 2 ≤ r → let m := r / Nat.gcd r d.natAbs; (∀ k : ℕ, (∃ d₁ : ℤ, sameSlope r d k d₁) ↔ m ∣ k) ∧ (Nat.Coprime r d.natAbs → ∀ (k : ℕ) (d₁ : ℤ), 0 < k → k < r → ¬ sameSlope r d k d₁) ∧ (2 ≤ Nat.gcd r d.natAbs ↔ ∃ k : ℕ, 0 < k ∧ k < r ∧ ∃ d₁ : ℤ, sameSlope r d k d₁) ∧ (∀ (k : ℕ) (d₁ : ℤ) (g : ℕ), 0 < k → k < r → sameSlope r d k d₁ → 2 ≤ g → ssCodim r m g ≤ ssCodim r k g)) ∧ (∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (deg : Submodule k V → ℤ), (∀ f : V →ₗ[k] V, deg (LinearMap.ker f) + deg (LinearMap.range f) = deg ⊤) → (∀ W : Submodule k V, W ≠ ⊥ → W ≠ ⊤ → deg W * (Module.finrank k V : ℤ) < deg ⊤ * (Module.finrank k W : ℤ)) → (∀ f : V →ₗ[k] V, f ≠ 0 → Function.Bijective f) ∧ (IsAlgClosed k → 0 < Module.finrank k V → ∀ f : V →ₗ[k] V, ∃ c : k, f = c • LinearMap.id)) := by sorry

end OMA.S_mo_404698
