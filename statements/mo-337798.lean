import Mathlib

/-!
# Cyclic shift acting on the finite Grassmannian

Source: https://mathoverflow.net/questions/337798 (Sam Hopkins, August 2019).

Consider the (twisted or untwisted) cyclic shift on `Fⁿ` over a finite field `F` of cardinality
`q` and characteristic `p`:
  `(v₁, v₂, …, vₙ) ↦ (v₂, v₃, …, vₙ, ε · v₁)`,
where `ε = (-1) ^ (k - 1)` for the twisted cyclic shift (we write `(-1) ^ (k + 1)`, which agrees
with `(-1) ^ (k - 1)` for all `k ≥ 1` and induces the same action on `Gr(F; 0, n)`), or `ε = 1`
for the untwisted cyclic shift.

Since the `n`-th power of this linear automorphism is scalar multiplication by `ε`, it induces an
action of the cyclic group `Cₙ` on the finite Grassmannian `Gr(F; k, n)` of `k`-dimensional
subspaces of `Fⁿ`.

The MathOverflow question asks whether the orbit structure of this cyclic shift acting on
`Gr(𝔽_q; k, n)` is understood, and in particular whether there is a cyclic sieving phenomenon
(CSP) generalizing the classical `𝔽₁` CSP for `k`-subsets of `{1, …, n}` under rotation.

## Summary of the result formalized in `main`

1. **Exact fixed-point generating function** (for all finite fields `F`, `n ≥ 1`, `k ≤ n`, both
   twisted and untwisted shifts, and all powers `r : ℕ`):
   Setting `d = gcd(r, n)`, `m = n / d`, `a = p ^ v_p(m)`, `m' = m / a`, and
   `isNeg = twisted ∧ Even k ∧ p ≠ 2`, the number of `k`-planes fixed by the `r`-th power of the
   cyclic shift equals the coefficient of `X ^ k` in
   `∏_{u ∈ U(m', isNeg)} (P_{d, a}(q ^ δ_u; X ^ δ_u)) ^ (φ(u) / δ_u)`,
   where `δ_u = ord_u(q)` is the multiplicative order of `q` modulo `u`, `U(m', false)` is the set
   of divisors of `m'`, `U(m', true)` is the set of divisors of `2m'` not dividing `m'`, and
   `P_{d, a}(Q; Y)` is the Birkhoff generating polynomial counting submodules of
   `(𝔽_Q[u]/(u^a))^d` by `𝔽_Q`-dimension (which reduces to `∑_{j=0}^d [d choose j]_Q Y^j`
   whenever `p ∤ m`).
2. **Exact orbit structure** via Möbius inversion: every orbit has size `ℓ ∣ n`, and
   `ℓ · (# orbits of size ℓ) = ∑_{d ∣ ℓ} μ(ℓ / d) · |Fix(σ^d)|`.
3. **Fixed-field cyclic sieving (positive)**: for every fixed finite field `F`, `n ≥ 1`, `k ≤ n`,
   there exists a unique polynomial `f ∈ ℕ[t]` with `∀ j ≥ n, coeff f j = 0` such that
   `f(ζ^r) = |Fix(σ^r)|` for every primitive `n`-th root of unity `ζ ∈ ℂ` and every `r : ℕ`.
4. **No universal bivariate CSP polynomial in `(q, t)` (negative)**: for all `n ≥ 2` and
   `1 ≤ k < n`, and any primitive `n`-th root of unity `ζ ∈ ℂ`:
   - there is no bivariate polynomial `P(q, t) ∈ ℂ[q][t]` such that `P(|F|, ζ^r) = |Fix(σ^r)|`
     for all finite fields `F` and all `r : ℕ`;
   - even restricted to split fields where `2n ∣ |F| - 1`, there is no bivariate integer
     polynomial `P(q, t) ∈ ℤ[q][t]` such that `P(|F|, ζ^r) = |Fix(σ^r)|` for all such `F` and `r`.
-/

namespace OMA.S_mo_337798

/-- The finite Grassmannian `Gr(F; k, n)` of `k`-dimensional subspaces of `Fⁿ`. -/
abbrev Grassmannian (F : Type*) [Field F] (k n : ℕ) : Type _ :=
  { W : Submodule F (Fin n → F) // Module.finrank F W = k }

/-- The sign `ε ∈ Fˣ` used in the cyclic shift: `(-1) ^ (k + 1)` when `twisted = true`
(equal to `(-1) ^ (k - 1)` for all `k ≥ 1`) and `1` when `twisted = false`. -/
def shiftSign (F : Type*) [Field F] (k : ℕ) (twisted : Bool) : Fˣ :=
  if twisted then (-1 : Fˣ) ^ (k + 1) else 1

/-- The (twisted) cyclic shift `(v₁, v₂, …, vₙ) ↦ (v₂, v₃, …, vₙ, ε · v₁)` as a linear
automorphism of `Fⁿ`. -/
def cyclicShiftLinearEquiv (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) (ε : Fˣ) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun v i :=
    if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else (ε : F) * v ⟨0, hn⟩
  map_add' u v := by
    ext i
    by_cases h : i.val + 1 < n <;> simp [h, mul_add]
  map_smul' c v := by
    ext i
    by_cases h : i.val + 1 < n
    · simp [h]
    · simp [h, mul_left_comm]
  invFun v i :=
    if h : i.val = 0 then (ε⁻¹ : Fˣ) * v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    else v ⟨i.val - 1, by omega⟩
  left_inv v := by
    ext i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hn⟩ := Fin.ext h0
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [hnot, hi]
    · have hlt : i.val - 1 + 1 < n := by omega
      have hi : (⟨i.val - 1 + 1, hlt⟩ : Fin n) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
      simp [h0, hlt, hi]
  right_inv v := by
    ext i
    by_cases h : i.val + 1 < n
    · simp [h]
    · have hi : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) = i :=
        Fin.ext (show n - 1 = i.val by omega)
      simp [h, hi]

/-- The permutation of `Gr(F; k, n)` induced by the cyclic shift `cyclicShiftLinearEquiv`. -/
def cyclicShiftOnGr (F : Type*) [Field F] (k : ℕ) {n : ℕ} (hn : 0 < n) (ε : Fˣ) :
    Equiv.Perm (Grassmannian F k n) where
  toFun W :=
    ⟨W.1.map (cyclicShiftLinearEquiv F hn ε).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, W.2]⟩
  invFun W :=
    ⟨W.1.map (cyclicShiftLinearEquiv F hn ε).symm.toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, W.2]⟩
  left_inv W := by
    apply Subtype.ext
    dsimp only
    rw [← Submodule.map_comp]
    have h : (cyclicShiftLinearEquiv F hn ε).symm.toLinearMap.comp
        (cyclicShiftLinearEquiv F hn ε).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (cyclicShiftLinearEquiv F hn ε).symm_apply_apply x
    rw [h, Submodule.map_id]
  right_inv W := by
    apply Subtype.ext
    dsimp only
    rw [← Submodule.map_comp]
    have h : (cyclicShiftLinearEquiv F hn ε).toLinearMap.comp
        (cyclicShiftLinearEquiv F hn ε).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (cyclicShiftLinearEquiv F hn ε).apply_symm_apply x
    rw [h, Submodule.map_id]

/-- The finite set of fixed points of a permutation on a finite type. -/
noncomputable def fixedPoints {α : Type*} [Fintype α] (σ : Equiv.Perm α) : Finset α :=
  open Classical in
  Finset.univ.filter fun x => σ x = x

/-- The orbit of `x` under a permutation `σ` satisfying `σ ^ n = 1`. -/
noncomputable def orbitOf {α : Type*} [Fintype α] (σ : Equiv.Perm α) (n : ℕ) (x : α) : Finset α :=
  open Classical in
  (Finset.range n).image fun r => (σ ^ r) x

/-- The set of orbits of exact size `ℓ` under a permutation `σ` satisfying `σ ^ n = 1`. -/
noncomputable def orbitsOfSize {α : Type*} [Fintype α] (σ : Equiv.Perm α) (n ℓ : ℕ) :
    Finset (Finset α) :=
  open Classical in
  (Finset.univ.image (orbitOf σ n)).filter fun o => o.card = ℓ

/-- The Gaussian (`q`-binomial) coefficient `[n choose k]_q`, defined via the `q`-Pascal recurrence. -/
def qBinom (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- The Birkhoff generating polynomial `P_{d, a}(Q; Y)` counting `𝔽_Q[u]/(u^a)`-submodules of
`(𝔽_Q[u]/(u^a))^d` by `𝔽_Q`-dimension. When `a = 1`, this equals `∑_{j=0}^d [d choose j]_Q Y^j`. -/
noncomputable def chainSubmodulePoly (d a Q : ℕ) : Polynomial ℕ :=
  open Classical in
  ∑ c ∈ Finset.univ.filter (fun c : Fin a → Fin (d + 1) => Antitone c),
    Polynomial.C
      (∏ j : Fin a,
        let next : ℕ := if h : j.val + 1 < a then (c ⟨j.val + 1, h⟩).val else 0
        Q ^ (next * (d - (c j).val)) * qBinom Q (d - next) ((c j).val - next)) *
      Polynomial.X ^ (∑ j : Fin a, (c j).val)

/-- The explicit generating polynomial whose `X ^ k` coefficient counts `k`-planes in `𝔽_qⁿ` fixed
by the `d`-th power of the cyclic shift (where `d = gcd(r, n)` and `p = char(𝔽_q)`). -/
noncomputable def fixedPointPoly (q p n d : ℕ) (isNeg : Bool) : Polynomial ℕ :=
  let m := n / d
  let a := p ^ m.factorization p
  let m' := m / a
  let us := if isNeg then (2 * m').divisors.filter (fun u => ¬ u ∣ m') else m'.divisors
  ∏ u ∈ us,
    let δ := orderOf (q : ZMod u)
    ((chainSubmodulePoly d a (q ^ δ)).comp (Polynomial.X ^ δ)) ^ (Nat.totient u / δ)

/-- Evaluation of a bivariate polynomial `P ∈ ℂ[q][t]` at `(q, t) ∈ ℂ × ℂ`. -/
noncomputable def evalBivarC (P : Polynomial (Polynomial ℂ)) (q t : ℂ) : ℂ :=
  (P.map (Polynomial.evalRingHom q)).eval t

/-- Evaluation of a bivariate integer polynomial `P ∈ ℤ[q][t]` at `(q, t) ∈ ℂ × ℂ`. -/
noncomputable def evalBivarZ (P : Polynomial (Polynomial ℤ)) (q t : ℂ) : ℂ :=
  (P.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) q)).eval t

theorem main :
    -- (1) Order divides n and exact fixed-point count for every finite field, n ≥ 1, k ≤ n, r ≥ 0
    (∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (hn : 0 < n) (_hk : k ≤ n) (twisted : Bool),
      let σ := cyclicShiftOnGr F k hn (shiftSign F k twisted)
      let isNeg := twisted && decide (Even k ∧ ringChar F ≠ 2)
      σ ^ n = 1 ∧
      (∀ r : ℕ,
        (fixedPoints (σ ^ r)).card =
          (fixedPointPoly (Fintype.card F) (ringChar F) n (Nat.gcd r n) isNeg).coeff k) ∧
      -- (2) Exact orbit structure by Möbius inversion
      (∀ ℓ : ℕ, ¬ ℓ ∣ n → (orbitsOfSize σ n ℓ).card = 0) ∧
      (∀ ℓ : ℕ, ℓ ∣ n →
        ((ℓ * (orbitsOfSize σ n ℓ).card : ℕ) : ℤ) =
          ∑ d ∈ ℓ.divisors,
            ArithmeticFunction.moebius (ℓ / d) *
              ((fixedPointPoly (Fintype.card F) (ringChar F) n d isNeg).coeff k : ℤ)) ∧
      -- (3) Fixed-field cyclic sieving phenomenon (positive)
      (∃! f : Polynomial ℕ,
        (∀ j : ℕ, n ≤ j → f.coeff j = 0) ∧
        ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ r : ℕ,
          (f.map (algebraMap ℕ ℂ)).eval (ζ ^ r) = ((fixedPoints (σ ^ r)).card : ℂ))) ∧
    -- (4) No universal bivariate CSP polynomial in (q, t) (negative)
    (∀ (n k : ℕ) (hn : 2 ≤ n) (_hk1 : 1 ≤ k) (_hk2 : k < n) (twisted : Bool)
      (ζ : ℂ) (_hζ : IsPrimitiveRoot ζ n),
      (¬ ∃ P : Polynomial (Polynomial ℂ),
        ∀ (F : Type) [Field F] [Fintype F] (r : ℕ),
          evalBivarC P (Fintype.card F : ℂ) (ζ ^ r) =
            ((fixedPoints (cyclicShiftOnGr F k (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
              (shiftSign F k twisted) ^ r)).card : ℂ)) ∧
      (¬ ∃ P : Polynomial (Polynomial ℤ),
        ∀ (F : Type) [Field F] [Fintype F],
          (2 * n ∣ Fintype.card F - 1) →
          ∀ r : ℕ,
            evalBivarZ P (Fintype.card F : ℂ) (ζ ^ r) =
              ((fixedPoints (cyclicShiftOnGr F k (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
                (shiftSign F k twisted) ^ r)).card : ℂ))) := by
  sorry

end OMA.S_mo_337798
