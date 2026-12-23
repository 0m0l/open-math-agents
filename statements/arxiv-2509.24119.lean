import Mathlib

/-!
# Rationality fields of CM modular forms

Source: https://arxiv.org/abs/2509.24119
Credit: @myonlinecode1988

Kimball Martin, *Rationality fields of CM modular forms*, arXiv:2509.24119 (v2), Conjecture 1(a):

  Fix an integer `d ≥ 1`. (a) For a fixed weight `k`, there are only finitely many number
  fields `K` of degree `d` such that `K = K_f` for some weight `k` newform `f` with trivial
  nebentypus.

Here `K_f = ℚ((a_n)_n)` is the rationality (Hecke) field of `f = ∑ a_n q^n`, and the level `N`
of `f` is arbitrary, so `f` ranges over the newforms in `S_k(Γ₀(N))` for all `N ≥ 1`.
Only part (a) is stated here; part (b) (non-CM newforms of arbitrary weight) is a separate claim.

Mathlib has cusp forms for `Γ₀(N)` and their `q`-expansions but no Hecke operators or
newforms, so these are defined below in the standard way (Diamond-Shurman, Sections 5.3, 5.6
and 5.8):
* `qCoeff f n` is the coefficient `a_n(f)` of `q^n`, `q = e^{2πiτ}`.
* `heckeCoeff k p f n` is `a_n(T_p f) = a_{pn}(f) + p^{k-1} a_{n/p}(f)` (the second term only
  when `p ∣ n`), the weight `k` Hecke operator `T_p` with trivial character and `p ∤ N`.
* `oldSpace N k` is the span of the functions `τ ↦ g(dτ)` with `g ∈ S_k(Γ₀(M))`, `M ∣ N`,
  `M < N` and `d ∣ N / M`.
* `IsNewform N k f` says `a_1(f) = 1`, `f` is an eigenform of every `T_p` with `p ∤ N`, and
  `f` is not an oldform. By Atkin-Lehner-Li theory (Atkin-Lehner 1970, Li 1975) this is
  equivalent to `f` being a newform of level `N` (a normalized eigenform for all Hecke
  operators lying in the new subspace).

Number fields of degree `d` are taken as subfields of `ℂ` (the fields `K_f` lie in `ℂ`).
Since a number field has at most `d` embeddings in `ℂ`, finiteness up to isomorphism is
the same. Weights `k ≤ 0` and odd `k` give no nonzero forms, so they are harmless.
-/

namespace OMA.S_arxiv_2509_24119

open UpperHalfPlane CongruenceSubgroup

/-- The `n`-th Fourier coefficient `a_n(f)` of `f(τ) = ∑ a_n q^n` with `q = e^{2πiτ}`. -/
noncomputable def qCoeff (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- The `n`-th Fourier coefficient of `T_p f` for the weight `k` Hecke operator `T_p` with
trivial character and `p` prime to the level: `a_{pn}(f) + p^{k-1} a_{n/p}(f)`, where the
second term is present only when `p ∣ n`. -/
noncomputable def heckeCoeff (k : ℤ) (p : ℕ) (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  qCoeff f (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * qCoeff f (n / p) else 0

/-- The space of oldforms of weight `k` and level `N`: the `ℂ`-span of the functions
`τ ↦ g(dτ)` with `g ∈ S_k(Γ₀(M))`, `M ∣ N`, `M < N` and `d ∣ N / M`. -/
noncomputable def oldSpace (N : ℕ) (k : ℤ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {F | ∃ M d : ℕ, ∃ hd : 0 < d, 0 < M ∧ M ∣ N ∧ M < N ∧ d ∣ N / M ∧
    ∃ g : CuspForm (Gamma0 M) k,
      F = fun τ ↦ g ((⟨(d : ℝ), Nat.cast_pos.mpr hd⟩ : {x : ℝ // 0 < x}) • τ)}

/-- `f ∈ S_k(Γ₀(N))` is a newform of level `N` (with trivial nebentypus): it is normalized
(`a_1(f) = 1`), it is an eigenform of every Hecke operator `T_p` with `p ∤ N`, and it is not
an oldform. -/
def IsNewform (N : ℕ) (k : ℤ) (f : CuspForm (Gamma0 N) k) : Prop :=
  qCoeff f 1 = 1 ∧
  (∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∃ c : ℂ, ∀ n : ℕ, heckeCoeff k p f n = c * qCoeff f n) ∧
  (f : ℍ → ℂ) ∉ oldSpace N k

/-- The rationality field `K_f = ℚ((a_n)_{n ≥ 1})` of `f`, as a subfield of `ℂ`. -/
noncomputable def rationalityField (f : ℍ → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (qCoeff f '' Set.Ici 1)

/-- Conjecture 1(a) of arXiv:2509.24119: for every `d ≥ 1` and every weight `k`, only finitely
many number fields of degree `d` are rationality fields of weight `k` newforms with trivial
nebentypus (of any level `N ≥ 1`). -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∀ k : ℤ,
    {K : IntermediateField ℚ ℂ | Module.finrank ℚ K = d ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f}.Finite := by
  sorry

end OMA.S_arxiv_2509_24119
