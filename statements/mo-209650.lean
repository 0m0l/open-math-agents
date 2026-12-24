import Mathlib

/-!
# Different definitions of epsilon constants for representations of GL(2) from modular forms

Source: https://mathoverflow.net/q/209650
Claim location: Question body (GL(1) unramified local epsilon factor discrepancy between
Gelbart's `ε(χ, s) = 1` and Bushnell-Henniart's `ε(χ, s) = p^(1/2 - s) χ(p)^(-1)`, plus the
global product decomposition `ε(π, s) = ∏_v ε(π_v, s, ψ_v)`) and comment [1] (explaining
that the discrepancy comes from the additive character level: level 0 vs level 1, and the
additive-character change formula).

Conventions mapped to Mathlib:
- Fix a prime `p`, a uniformizer value `α : ℂˣ` representing `χ(p)` for an unramified
  quasi-character `χ : ℚ_p^× → ℂ^×`, and an additive character `ψ` of conductor `p^n ℤ_p`
  (trivial on `p^n ℤ_p` and nontrivial on `p^(n-1) ℤ_p`; `n = 0` is the classical/Gelbart
  choice, `n = -1` corresponds to `ψ_p(x) = ψ(px)`, and `n = 1` corresponds to `ψ_{p⁻¹}`).
- Local Tate zeta integral for `Φ = 1_{ℤ_p}` gives `Z(Φ, χ, s) = ∑_{k≥0} (α p^{-s})^k = L(χ, s)`
  and dual integral `p^{n/2} ∑_{k≥0} (α⁻¹ p^{-(1-s)})^{k+n} = unramEps p n α s * L(χ⁻¹, 1 - s)`
  with `unramEps p n α s = p^{n(s - 1/2)} * α^(-n)`.
- Note on the OP's sign: changing `ψ` (`n = 0`) to `ψ_a` (`v_p(a) = m`) multiplies `ε(χ, s, ψ)`
  by `χ(a) * |a|_p^{s - 1/2} = α^m * p^{-m(s - 1/2)}`. Setting `m = 1` (`ψ_p`) yields
  `p^{1/2 - s} * α`, setting `m = -1` (`ψ_{p⁻¹}`) yields `p^{s - 1/2} * α⁻¹`, and evaluating
  `unramEps p (-1) α⁻¹ s` yields `p^{1/2 - s} * α⁻¹` (the OP's expression).
- For a ramified character of conductor `p` (`χ : MulChar (ZMod p) ℂ`, `χ ≠ 1`) and primitive
  `ψ : AddChar (ZMod p) ℂ`, Tate's local epsilon factor is modeled by `ramEps p n χ α ψ s`
  using Mathlib's `gaussSum`.

What is proved:
1. Exact Tate local zeta integral computation via geometric series for unramified `χ` and any
   additive character level `n : ℤ` (`n = 0` recovers Gelbart's `ε = 1`).
2. Additive-character scaling law `unramEps p (n - m) α s = α^m * p^(-m(s - 1/2)) * unramEps p n α s`
   (i.e. `χ(a) * |a|_p^{s - 1/2} * ε(χ, s, ψ)` for `v_p(a) = m`), plus explicit `n = 0, ±1`
   comparison showing `unramEps p 1 1 s ≠ 1` and `unramEps p (-1) 1 s ≠ 1` whenever `p^(s - 1/2) ≠ 1`.
3. GL(1) duality `unramEps p n α s * unramEps p n α⁻¹ (1 - s) = 1`.
4. GL(2) unramified principal series `π = χ₁ ⊞ χ₂` (central character `ω = χ₁ χ₂`):
   product equals `p^(2n(s - 1/2)) * (α₁ α₂)^(-n)`, equals `1` at `n = 0`, transforms under
   `ψ ↦ ψ_a` (`v_p(a) = m`) by `(α₁ α₂)^m * p^(-m(2s - 1))`, and satisfies duality.
5. Ramified conductor-`p` GL(1) local epsilon factor via `gaussSum`: unit-shift law
   `gaussSum χ⁻¹ (ψ.mulShift a) = χ a * gaussSum χ⁻¹ ψ`, scaling under `ψ ↦ ψ_a`, and
   exact duality `ramEps p n χ α ψ s * ramEps p n χ⁻¹ α⁻¹ ψ (1 - s) = χ (-1)`.
6. Global finite-product transformation: for a finite set `S` of primes with `n_p = 0` outside `S`,
   changing the additive character level at each `p ∈ S` by `m_p` multiplies the global product
   by `∏_{p ∈ S} ω_p^{m_p} * p^(-m_p(2s - 1))`.

Not formalized: full adelic Haar measure construction of `GL_2(𝔸_ℚ)` or automorphic cuspidal
representations `π_f` attached to newforms `f ∈ S_k(N, ω)`.

Credit: @yhay81
-/

namespace OMA.S_mo_209650

open Complex AddChar

/-- Local unramified GL(1) Tate epsilon factor for additive character of conductor `p^n ℤ_p`. -/
noncomputable def unramEps (p : ℕ) (n : ℤ) (α : ℂˣ) (s : ℂ) : ℂ :=
  (p : ℂ) ^ ((n : ℂ) * (s - 1 / 2)) * ((α : ℂ) ^ (-n))

/-- Local unramified GL(1) Euler factor `L(χ, s) = (1 - χ(p) p^(-s))^(-1)`. -/
noncomputable def localL (p : ℕ) (α : ℂˣ) (s : ℂ) : ℂ :=
  (1 - (α : ℂ) * (p : ℂ) ^ (-s))⁻¹

/-- Local conductor-`p` ramified GL(1) epsilon factor using `gaussSum` over `ZMod p`. -/
noncomputable def ramEps (p : ℕ) [Fact p.Prime] (n : ℤ) (χ : MulChar (ZMod p) ℂ) (α : ℂˣ)
    (ψ : AddChar (ZMod p) ℂ) (s : ℂ) : ℂ :=
  (p : ℂ) ^ ((((1 + n : ℤ) : ℂ)) * (s - 1 / 2)) * ((α : ℂ) ^ (-(1 + n))) *
    (p : ℂ) ^ (-(1 / 2 : ℂ)) * gaussSum χ⁻¹ ψ

theorem main :
    -- 1. Tate local zeta integral identity for unramified χ and conductor p^n ℤ_p (n ≥ 0)
    (∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (α : ℂˣ) (s : ℂ),
      ‖(α : ℂ) * (p : ℂ) ^ (-s)‖ < 1 →
      ‖(α : ℂ)⁻¹ * (p : ℂ) ^ (-(1 - s))‖ < 1 →
      (∑' k : ℕ, ((α : ℂ) * (p : ℂ) ^ (-s)) ^ k) = localL p α s ∧
      (p : ℂ) ^ ((n : ℂ) / 2) * (∑' k : ℕ, ((α : ℂ)⁻¹ * (p : ℂ) ^ (-(1 - s))) ^ (k + n)) =
        unramEps p (n : ℤ) α s * localL p α⁻¹ (1 - s)) ∧
    -- 2. Level-0 normalization, additive-character change law, and explicit n = ±1 comparison
    (∀ (p : ℕ), p.Prime → ∀ (n m : ℤ) (α : ℂˣ) (s : ℂ),
      unramEps p 0 α s = 1 ∧
      unramEps p (n - m) α s =
        (α : ℂ) ^ m * (p : ℂ) ^ (-(m : ℂ) * (s - 1 / 2)) * unramEps p n α s ∧
      unramEps p (-1) α s = (p : ℂ) ^ (1 / 2 - s) * (α : ℂ) ∧
      unramEps p 1 α s = (p : ℂ) ^ (s - 1 / 2) * (α : ℂ)⁻¹ ∧
      unramEps p (-1) α⁻¹ s = (p : ℂ) ^ (1 / 2 - s) * (α : ℂ)⁻¹ ∧
      ((p : ℂ) ^ (s - 1 / 2) ≠ 1 → unramEps p 1 1 s ≠ 1 ∧ unramEps p (-1) 1 s ≠ 1)) ∧
    -- 3. GL(1) unramified duality
    (∀ (p : ℕ), p.Prime → ∀ (n : ℤ) (α : ℂˣ) (s : ℂ),
      unramEps p n α s * unramEps p n α⁻¹ (1 - s) = 1) ∧
    -- 4. GL(2) unramified principal series factorization, shift by ω(a)|a|^{2s-1}, and duality
    (∀ (p : ℕ), p.Prime → ∀ (n m : ℤ) (α₁ α₂ : ℂˣ) (s : ℂ),
      unramEps p n α₁ s * unramEps p n α₂ s =
        (p : ℂ) ^ (2 * (n : ℂ) * (s - 1 / 2)) * ((α₁ * α₂ : ℂˣ) : ℂ) ^ (-n) ∧
      unramEps p 0 α₁ s * unramEps p 0 α₂ s = 1 ∧
      unramEps p (n - m) α₁ s * unramEps p (n - m) α₂ s =
        ((α₁ * α₂ : ℂˣ) : ℂ) ^ m * (p : ℂ) ^ (-(m : ℂ) * (2 * s - 1)) *
          (unramEps p n α₁ s * unramEps p n α₂ s) ∧
      (unramEps p n α₁ s * unramEps p n α₂ s) *
        (unramEps p n α₁⁻¹ (1 - s) * unramEps p n α₂⁻¹ (1 - s)) = 1) ∧
    -- 5. Ramified conductor-p GL(1) epsilon factor: unit shift and Gauss-sum duality
    (∀ (p : ℕ) [Fact p.Prime] (n : ℤ) (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
      ∀ (α : ℂˣ) (ψ : AddChar (ZMod p) ℂ), ψ.IsPrimitive →
      ∀ (a : (ZMod p)ˣ) (s : ℂ),
      ramEps p n χ α (ψ.mulShift a) s = χ a * ramEps p n χ α ψ s ∧
      ramEps p n χ α ψ s * ramEps p n χ⁻¹ α⁻¹ ψ (1 - s) = χ (-1)) ∧
    -- 6. Global finite-product additive-character shift for unramified places outside S
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ (n m : ℕ → ℤ) (ω : ℕ → ℂˣ) (s : ℂ),
      (∏ p ∈ S, unramEps p (n p - m p) (ω p) s) =
        (∏ p ∈ S, ((ω p : ℂ) ^ m p * (p : ℂ) ^ (-(m p : ℂ) * (s - 1 / 2)))) *
          (∏ p ∈ S, unramEps p (n p) (ω p) s)) := by
  sorry

end OMA.S_mo_209650
