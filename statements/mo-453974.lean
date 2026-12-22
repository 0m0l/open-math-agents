import Mathlib

/-!
# Double Schubert-positivity of sufficiently fat Schur–Schubert products

Source: https://mathoverflow.net/questions/453974

Let `k > 0`, `m > 0`, `u ∈ S_n` be a permutation with its final descent at position `m`
(1-based, so `u(m) > u(m+1)` and `u(j) < u(j+1)` for `j > m`), and `λ = (λ₁ ≥ ⋯ ≥ λ_k ≥ 0)`
be a partition of at most `k` parts that is "sufficiently fat", i.e. `λ_i ≥ m - k` for all
`1 ≤ i ≤ k`.

Using the `x + y` convention for double Schubert polynomials (matching the source's phrasing):
* `S_{w₀}(x; y) = ∏_{i + j ≤ n} (x_i + y_j)` (1-based; `i.val + j.val + 1 < n` in 0-based `Fin n`),
* `S_w(x; y) = ∂_l S_{w₀}(x; y)` for a reduced word `l` of `w⁻¹ w₀`,
* The factorial/double Schur polynomial `s_λ(x₁, …, x_k; y)` is the sum over semistandard Young
  tableaux `T` of shape `λ` with entries in `{0, …, k-1}` of
  `∏_{(i, j) ∈ λ} (x_{T(i,j)} + y_{T(i,j) + j - i})`.

`main` states that when `λ_i ≥ m - k` for all `i`, the product
`s_λ(x₁, …, x_k; y) * S_u(x; z)` expands as a linear combination of double Schubert polynomials
`S_w(x; z)` whose coefficients are polynomials in the differences `y_i - z_j` with nonnegative
integer coefficients (the double-Schubert form stated in the final paragraph of the source;
specializing `y = z = 0` gives ordinary Schubert-positivity of `s_λ(x₁, …, x_k) * 𝔖_u`).
-/

namespace OMA.S_mo_453974

/-- Variables `(x₁, …, x_M, y₁, …, y_M, z₁, …, z_M)`. -/
abbrev Var (M : ℕ) := Fin M ⊕ (Fin M ⊕ Fin M)

/-- Left index `i : Fin M` embedded from `i : Fin (M - 1)`. -/
def leftIdx {M : ℕ} (i : Fin (M - 1)) : Fin M :=
  ⟨i.val, by omega⟩

/-- Right index `i + 1 : Fin M` embedded from `i : Fin (M - 1)`. -/
def rightIdx {M : ℕ} (i : Fin (M - 1)) : Fin M :=
  ⟨i.val + 1, by omega⟩

/-- Adjacent transposition `s_{i+1} ∈ S_M`. -/
def adjSwap (M : ℕ) (i : Fin (M - 1)) : Equiv.Perm (Fin M) :=
  Equiv.swap (leftIdx i) (rightIdx i)

/-- Reversal permutation `w₀ ∈ S_M`. -/
def revPerm (M : ℕ) : Equiv.Perm (Fin M) :=
  Fin.revPerm

/-- Coxeter length (number of inversions) of `v ∈ S_M`. -/
def invLength {M : ℕ} (v : Equiv.Perm (Fin M)) : ℕ :=
  ((Finset.univ : Finset (Fin M × Fin M)).filter fun p => p.1 < p.2 ∧ v p.2 < v p.1).card

/-- `l` is a reduced word for `v ∈ S_M`. -/
def IsReducedWord (M : ℕ) (l : List (Fin (M - 1))) (v : Equiv.Perm (Fin M)) : Prop :=
  l.length = invLength v ∧ l.foldr (fun i acc => adjSwap M i * acc) 1 = v

/-- `m` (0-based) is the final descent of `u ∈ S_n` (corresponding to 1-based position `m.val + 1`). -/
def IsLastDescent {n : ℕ} (u : Equiv.Perm (Fin n)) (m : Fin n) : Prop :=
  ∃ hm : m.val + 1 < n,
    u ⟨m.val + 1, hm⟩ < u m ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n), m.val < i.val → u i < u ⟨i.val + 1, hi⟩

/-- Divided difference `∂_{i+1}` acting on the `x`-variables of a single monomial. -/
noncomputable def divDiffMono (M : ℕ) (i : Fin (M - 1)) (e : Var M →₀ ℕ) :
    MvPolynomial (Var M) ℤ :=
  let xi : Var M := Sum.inl (leftIdx i)
  let xj : Var M := Sum.inl (rightIdx i)
  let a := e xi
  let b := e xj
  let base : Var M →₀ ℕ := e.erase xi |>.erase xj
  if a = b then 0
  else if b < a then
    ∑ t ∈ Finset.range (a - b),
      MvPolynomial.monomial
        (base + Finsupp.single xi (b + t) + Finsupp.single xj (a - 1 - t)) 1
  else
    - ∑ t ∈ Finset.range (b - a),
      MvPolynomial.monomial
        (base + Finsupp.single xi (a + t) + Finsupp.single xj (b - 1 - t)) 1

/-- Divided difference operator `∂_{i+1}(f) = (f - s_{i+1} f) / (x_{i+1} - x_{i+2})`. -/
noncomputable def divDiff (M : ℕ) (i : Fin (M - 1)) (f : MvPolynomial (Var M) ℤ) :
    MvPolynomial (Var M) ℤ :=
  ∑ e ∈ f.support, MvPolynomial.coeff e f • divDiffMono M i e

/-- Top double Schubert polynomial `S_{w₀}(x; z) = ∏_{i+j ≤ M} (x_i + z_j)` (1-based). -/
noncomputable def doubleSchubertZTop (M : ℕ) : MvPolynomial (Var M) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1.val + p.2.val + 1 < M),
    (MvPolynomial.X (Sum.inl p.1) + MvPolynomial.X (Sum.inr (Sum.inr p.2)))

/-- Double Schubert polynomial `S_w(x; z)` for a reduced word `l` of `w⁻¹ w₀`. -/
noncomputable def doubleSchubertZ (M : ℕ) (l : List (Fin (M - 1))) : MvPolynomial (Var M) ℤ :=
  l.foldr (divDiff M) (doubleSchubertZTop M)

/-- Embed `u ∈ S_n` into `S_M` (`n ≤ M`) by fixing indices `≥ n`. -/
def embedPerm {n M : ℕ} (hn : n ≤ M) (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin M) where
  toFun i := if h : i.val < n then ⟨(u ⟨i.val, h⟩).val, by omega⟩ else i
  invFun i := if h : i.val < n then ⟨(u.symm ⟨i.val, h⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases h : i.val < n
    · simp [h, (u ⟨i.val, h⟩).isLt]
    · simp [h]
  right_inv i := by
    by_cases h : i.val < n
    · simp [h, (u.symm ⟨i.val, h⟩).isLt]
    · simp [h]

/-- A semistandard Young tableau of shape `lam : Fin k → ℕ` with entries in `Fin k`. -/
def IsSSYT {k : ℕ} (lam : Fin k → ℕ) (T : (i : Fin k) → Fin (lam i) → Fin k) : Prop :=
  (∀ i j₁ j₂, j₁ ≤ j₂ → T i j₁ ≤ T i j₂) ∧
  (∀ (i₁ i₂ : Fin k) (j : ℕ) (h₁ : j < lam i₁) (h₂ : j < lam i₂),
    i₁ < i₂ → T i₁ ⟨j, h₁⟩ < T i₂ ⟨j, h₂⟩)

/-- Factorial/double Schur polynomial `s_λ(x₁, …, x_k; y)` in the `x + y` convention:
`∑_{T ∈ SSYT} ∏_{(i, j) ∈ λ} (x_{T(i,j)} + y_{T(i,j) + j - i})`. -/
noncomputable def doubleSchur (M k : ℕ) (lam : Fin k → ℕ) (hk : k ≤ M)
    (hlam : ∀ i : Fin k, k + lam i ≤ M) : MvPolynomial (Var M) ℤ := by
  classical
  exact ∑ T : {T : (i : Fin k) → Fin (lam i) → Fin k // IsSSYT lam T},
    ∏ i : Fin k, ∏ j : Fin (lam i),
      (MvPolynomial.X (Sum.inl ⟨(T.val i j).val, by omega⟩) +
        MvPolynomial.X (Sum.inr (Sum.inl ⟨(T.val i j).val + j.val - i.val, by
          have := (T.val i j).isLt; have := j.isLt; have := hlam i; omega⟩)))

/-- A polynomial in `ℤ[y₁, …, y_M, z₁, …, z_M]` is nonnegative in the differences `y_i - z_j`. -/
def IsPosInDiffs (M : ℕ) (p : MvPolynomial (Var M) ℤ) : Prop :=
  ∃ Q : MvPolynomial (Fin M × Fin M) ℕ,
    p = MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Var M) ℤ) |>.comp (Nat.castRingHom ℤ))
      (fun ij : Fin M × Fin M =>
        MvPolynomial.X (Sum.inr (Sum.inl ij.1)) - MvPolynomial.X (Sum.inr (Sum.inr ij.2))) Q

/-- Double Schubert-positivity of sufficiently fat Schur–Schubert products: when `u` has final
descent at 1-based position `m + 1` and `λ_i ≥ (m + 1) - k` for all `i < k`, the product
`s_λ(x₁, …, x_k; y) * S_u(x; z)` expands into double Schubert polynomials `S_w(x; z)` with
coefficients that are nonnegative integer polynomials in `y_i - z_j`. -/
theorem main :
    ∀ (n k : ℕ) (u : Equiv.Perm (Fin n)) (m : Fin n) (lam : Fin k → ℕ),
      0 < k →
      IsLastDescent u m →
      Antitone lam →
      (∀ i : Fin k, m.val + 1 - k ≤ lam i) →
      ∃ (M : ℕ) (hn : n ≤ M) (hk : k ≤ M) (hlam : ∀ i : Fin k, k + lam i ≤ M),
        ∀ (lw : Equiv.Perm (Fin M) → List (Fin (M - 1))),
          (∀ w, IsReducedWord M (lw w) (w⁻¹ * revPerm M)) →
          ∃ p : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ,
            doubleSchur M k lam hk hlam * doubleSchubertZ M (lw (embedPerm hn u)) =
              ∑ w, p w * doubleSchubertZ M (lw w) ∧
            ∀ w, IsPosInDiffs M (p w) := by
  sorry

end OMA.S_mo_453974
