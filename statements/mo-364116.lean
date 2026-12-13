import Mathlib

/-!
# Toward a cyclotomic Riemann hypothesis: the cyclotomic `v_n` need not be finite

Source: https://mathoverflow.net/questions/364116

For `r ≥ 1` let `ζ_r = e^{2πi/r}` and let `ℤ[ζ_r] ⊆ ℂ` be the ring of cyclotomic integers.
Let `i : ℤ[ζ_r] → ℤ[ζ_r]/∼` identify associates (`x ∼ y` iff `x = u y` for a unit `u`), and
`𝒫_r = i(ℤ[ζ_r] ∩ ℝ)`. For `x ∈ 𝒫_r` with a real representative `a`, the divisors of `x` are
`D(x) = i({b ∈ ℤ[ζ_r] ∩ ℝ, b ≠ 0 | a/b ∈ ℤ[ζ_r] ∩ ℝ})`.

Let `s : ℤ^r → ℤ[ζ_r]`, `s(n_0, …, n_{r-1}) = ∑ n_k ζ_r^k`. For `S ⊆ ℤ^r`, `m(S)` is the set of
elements of `S` of least Euclidean norm and `l(S)` the least element of `S` in the reverse
lexicographic order (the last coordinate compared first). Then
`τ(x) = (s ∘ l ∘ m ∘ s⁻¹)(i⁻¹(x) ∩ ℝ_{≥0})`, `σ(x) = ∑_{y ∈ D(x)} τ(y)`,
`u(x) = σ(x) / (τ(x) log log τ(x))` and `v_n = sup_{τ(x) > n} u(x)`.

Question 2 of the post asks whether `v_n` is finite (for `r = 1, 2` it is, by Gronwall's
theorem). Answer: no. For `r = 5` the set of values `u(x)` with `τ(x) > n` is unbounded above
for every `n ≥ 3`, so `v_n = +∞`. The statement below says that some `r ≥ 1` has this property.
-/

namespace OMA.S_mo_364116

open scoped BigOperators

/-- `ζ_r = e^{2πi/r}`. -/
noncomputable def zeta (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / r)

/-- The ring `ℤ[ζ_r]` of cyclotomic integers, as a subring of `ℂ`. -/
noncomputable def cycInt (r : ℕ) : Subring ℂ :=
  Subring.closure {zeta r}

/-- `ζ_r` as an element of `ℤ[ζ_r]`. -/
noncomputable def zetaElt (r : ℕ) : cycInt r :=
  ⟨zeta r, Subring.subset_closure (Set.mem_singleton _)⟩

/-- The real elements of `ℤ[ζ_r]`. -/
def realPart (r : ℕ) : Set (cycInt r) :=
  {a | (a : ℂ).im = 0}

/-- `𝒫_r = i(ℤ[ζ_r] ∩ ℝ)`, where `i` is the quotient map to classes of associates. -/
def P (r : ℕ) : Set (Associates (cycInt r)) :=
  Associates.mk '' realPart r

/-- `s(n_0, …, n_{r-1}) = ∑ n_k ζ_r^k`. -/
noncomputable def sMap (r : ℕ) (v : Fin r → ℤ) : cycInt r :=
  ∑ k : Fin r, (v k : cycInt r) * zetaElt r ^ (k : ℕ)

/-- Squared Euclidean norm on `ℤ^r`. -/
def sqNorm (r : ℕ) (v : Fin r → ℤ) : ℤ :=
  ∑ k : Fin r, v k ^ 2

/-- `m(S)`: the elements of `S` of least Euclidean norm. -/
def normMin (r : ℕ) (S : Set (Fin r → ℤ)) : Set (Fin r → ℤ) :=
  {v | v ∈ S ∧ ∀ w ∈ S, sqNorm r v ≤ sqNorm r w}

/-- The reverse lexicographic order on `ℤ^r` (the last coordinate is compared first). -/
def revLexLe (r : ℕ) (v w : Fin r → ℤ) : Prop :=
  v = w ∨ ∃ k : Fin r, v k < w k ∧ ∀ j : Fin r, k < j → v j = w j

/-- `s⁻¹(i⁻¹(x) ∩ ℝ_{≥0})`. -/
def preimg (r : ℕ) (x : Associates (cycInt r)) : Set (Fin r → ℤ) :=
  {v | Associates.mk (sMap r v) = x ∧ ((sMap r v : cycInt r) : ℂ).im = 0 ∧
    0 ≤ ((sMap r v : cycInt r) : ℂ).re}

open Classical in
/-- `τ(x) = (s ∘ l ∘ m ∘ s⁻¹)(i⁻¹(x) ∩ ℝ_{≥0})`, as a real number. -/
noncomputable def tau (r : ℕ) (x : Associates (cycInt r)) : ℝ :=
  if h : ∃ v ∈ normMin r (preimg r x), ∀ w ∈ normMin r (preimg r x), revLexLe r v w then
    ((sMap r h.choose : cycInt r) : ℂ).re
  else 0

/-- `D(x)`: the classes of the nonzero real divisors `b` of a real representative `a` of `x`
with real quotient `a / b`. -/
def D (r : ℕ) (x : Associates (cycInt r)) : Set (Associates (cycInt r)) :=
  {y | ∃ a b c : cycInt r, Associates.mk a = x ∧ a ∈ realPart r ∧ Associates.mk b = y ∧
    b ∈ realPart r ∧ b ≠ 0 ∧ c ∈ realPart r ∧ a = b * c}

/-- `σ(x) = ∑_{y ∈ D(x)} τ(y)`. -/
noncomputable def sigma (r : ℕ) (x : Associates (cycInt r)) : ℝ :=
  ∑' y : D r x, tau r y

/-- `u(x) = σ(x) / (τ(x) log log τ(x))`. -/
noncomputable def u (r : ℕ) (x : Associates (cycInt r)) : ℝ :=
  sigma r x / (tau r x * Real.log (Real.log (tau r x)))

/-- `v_n` is not finite: for some `r ≥ 1` (in fact `r = 5`), for every `n ≥ 3` the values
`u(x)` with `x ∈ 𝒫_r` and `τ(x) > n` are unbounded above. -/
theorem main :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, 3 ≤ n →
      ¬ BddAbove {t : ℝ | ∃ x ∈ P r, (n : ℝ) < tau r x ∧ t = u r x} := by
  sorry

end OMA.S_mo_364116
