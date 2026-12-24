import Mathlib

/-!
# Fourier representation of the complete character sum S_{h,d,n₁,n₂}(c)

Source: https://arxiv.org/abs/2610.20182 (Guangwei Hu, Guangshi Lü, New bounds for
GL(3)×GL(2) shifted convolution sums, Lemma 2.9 of Section 2.5, with the definition of
S_{h,d,n₁,n₂}(c) in Section 2.4)

> For each divisor n₁ ∣ c, let q = c/n₁. We define
> S_{h,d,n₁,n₂}(c) = ∑*_{b mod c} e_c(hb + b̄d) S(b̄, n₂; q).

> Lemma 2.9. For n₁ ∣ c and q = c/n₁, we have
> S_{h,d,n₁,n₂}(c) = ∑*_{x mod q} S(h, d + n₁x; c) e_q(n₂ x̄).

What is stated: Lemma 2.9 exactly, for all integers h, d, n₂ and all positive integers n₁, q,
with c = n₁ q (equivalently: c ≥ 1, n₁ ∣ c, q = c/n₁).

Conventions:
* the positivity of n₁ and q is expressed by the instances `NeZero n₁`, `NeZero q` (n₁ ≠ 0,
  q ≠ 0), which also make the unit groups `(ZMod m)ˣ` finite;
* e_m(t) = exp(2πi t/m); for t ∈ ℤ/mℤ it is computed from the representative `t.val`
  (definition `e`), which is well defined since exp(2πi k) = 1 for k ∈ ℤ;
* ∑*_{b mod c} is the sum over the units of ℤ/cℤ (`(ZMod c)ˣ`), and b̄ is the inverse of b
  modulo c; in S(b̄, n₂; q) it is reduced modulo q (`ZMod.castHom`), as in the paper's proof;
* S(m, n; c) = ∑*_{x mod c} e_c(m x + n x̄) is the Kloosterman sum (definition `kl`), as written
  in the paper's proof of Lemma 2.9;
* in S(h, d + n₁x; c) the unit x mod q is represented by the integer `x.val` ∈ [0, q), so that
  d + n₁x is read modulo c (the value does not depend on the representative since c = n₁q).
-/

namespace OMA.S_arxiv_2610_20182

/-- `e m t = exp(2πi t / m)` for `t ∈ ℤ/mℤ`. -/
noncomputable def e (m : ℕ) (t : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / m)

/-- The Kloosterman sum `S(m, n; c) = ∑*_{x mod c} e_c(m x + n x̄)`. -/
noncomputable def kl (c : ℕ) [NeZero c] (m n : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ, e c (m * x + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- `S_{h,d,n₁,n₂}(c)` for `c = n₁ q`. -/
noncomputable def charSum (n₁ q : ℕ) [NeZero n₁] [NeZero q] (h d n₂ : ℤ) : ℂ :=
  ∑ b : (ZMod (n₁ * q))ˣ,
    e (n₁ * q) ((h : ZMod (n₁ * q)) * b + ((b⁻¹ : (ZMod (n₁ * q))ˣ) : ZMod (n₁ * q)) * d) *
      kl q (ZMod.castHom (Dvd.intro_left n₁ rfl) (ZMod q)
        ((b⁻¹ : (ZMod (n₁ * q))ˣ) : ZMod (n₁ * q))) (n₂ : ZMod q)

theorem main : ∀ (n₁ q : ℕ) [NeZero n₁] [NeZero q] (h d n₂ : ℤ),
    charSum n₁ q h d n₂ =
      ∑ x : (ZMod q)ˣ,
        kl (n₁ * q) (h : ZMod (n₁ * q))
            ((d : ZMod (n₁ * q)) + (n₁ : ZMod (n₁ * q)) * (((x : ZMod q).val : ℕ) : ZMod (n₁ * q))) *
          e q ((n₂ : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  sorry

end OMA.S_arxiv_2610_20182
