import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Choose.Sum

/-!
# Segre Embedding Pushforward for Arbitrary Coherent Sheaves in K-Theory (`mo-445501`)

For the Segre embedding `σ : ℙᵐ × ℙⁿ ↪ ℙᴺ` with `N = m * n + m + n`, the Grothendieck ring
of coherent sheaves on projective space `ℙʳ` is the quotient ring
`K₀(ℙʳ) = ℤ[h] / (h^(r+1))`, where `h = [𝒪_H] = 1 - [𝒪(-1)]` is the hyperplane class
subject to the Koszul relation `h^(r+1) = 0`.

We formalize:
1. The exact ring structure of `K₀(ℙʳ)`, invertibility of `[𝒪(-1)] = 1 - h`, line bundle
   classes `[𝒪(a)]` for all `a ∈ ℤ`, and the Koszul exact sequence relation
   `∑_{j=0}^{r+1} (-1)^j C(r+1, j) [𝒪(a - j)] = 0`.
2. The Hilbert polynomial / Euler characteristic homomorphism
   `χ_r : K₀(ℙʳ) →ₗ[ℤ] (ℕ → ℤ)`, its twisting shift `χ_r([𝒪(a)] · x)(t) = χ_r(x)(t + a)`,
   and its injectivity (every class in `K₀(ℙʳ)` is uniquely determined by its Hilbert polynomial).
3. The explicit bilinear Segre pushforward `σ_* : K₀(ℙᵐ) →ₗ[ℤ] K₀(ℙⁿ) →ₗ[ℤ] K₀(ℙᴺ)` given
   on the hyperplane-power basis `h₁^i ⊠ h₂^j` (`p = m - i`, `q = n - j`) by the exact
   alternating trinomial formula
   `σ_*(h₁^i ⊠ h₂^j) = ∑_{r=0}^{min p q} (-1)^r C(p+q-r, p) C(p, r) H^(N - (p+q-r))`,
   satisfying the Künneth Hilbert polynomial identity
   `χ_N(σ_*(x, y))(t) = χ_m(x)(t) · χ_n(y)(t)` for all `x ∈ K₀(ℙᵐ)`, `y ∈ K₀(ℙⁿ)`, `t ∈ ℕ`,
   and uniquely determined by this identity.
4. The projection formula `σ_*([𝒪(c)] · x, [𝒪(c)] · y) = [𝒪(c)] · σ_*(x, y)` for all `c ∈ ℤ`.
5. Beilinson / line-bundle basis reduction of arbitrary coherent sheaf classes `x ∈ K₀(ℙᵐ)`,
   `y ∈ K₀(ℙⁿ)` to line bundles `∑_a ∑_b α_a β_b σ_*([𝒪(a)], [𝒪(b)])`, together with the
   explicit Segre quadric formula `σ_*(1, 1) = 2H - H² = 1 - [𝒪_{ℙ³}(-2)]` for `ℙ¹ × ℙ¹ ↪ ℙ³`.
-/

namespace OMA.S_mo_445501

noncomputable section

/-- The Koszul ideal `(X^(r+1)) ⊂ ℤ[X]` defining `K₀(ℙʳ)`. -/
def koszulIdeal (r : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({Polynomial.X ^ (r + 1)} : Set (Polynomial ℤ))

/-- The Grothendieck ring `K₀(ℙʳ) ≅ ℤ[h] / (h^(r+1))` of coherent sheaves on `ℙʳ`. -/
abbrev K0Proj (r : ℕ) : Type :=
  Polynomial ℤ ⧸ koszulIdeal r

/-- The hyperplane class `h = [𝒪_H] = 1 - [𝒪_{ℙʳ}(-1)] ∈ K₀(ℙʳ)`. -/
def hClass (r : ℕ) : K0Proj r :=
  Ideal.Quotient.mk (koszulIdeal r) Polynomial.X

/-- The line bundle class `[𝒪_{ℙʳ}(-1)] = 1 - h ∈ K₀(ℙʳ)`. -/
def O_minus_one (r : ℕ) : K0Proj r :=
  1 - hClass r

/-- The line bundle class `[𝒪_{ℙʳ}(1)] = ∑_{j=0}^r h^j ∈ K₀(ℙʳ)`. -/
def O_one (r : ℕ) : K0Proj r :=
  ∑ j ∈ Finset.range (r + 1), (hClass r) ^ j

/-- The line bundle class `[𝒪_{ℙʳ}(a)] ∈ K₀(ℙʳ)` for any integer twist `a ∈ ℤ`. -/
def lineBundleClass (r : ℕ) : ℤ → K0Proj r
  | Int.ofNat k => (O_one r) ^ k
  | Int.negSucc k => (O_minus_one r) ^ (k + 1)

/-- Polynomial-level Hilbert polynomial map sending `X^i` (`i ≤ r`) to `t ↦ C(t + r - i, r - i)`. -/
def hilbertPolyPre (r : ℕ) : Polynomial ℤ →ₗ[ℤ] (ℕ → ℤ) where
  toFun p t := ∑ i ∈ Finset.range (r + 1), p.coeff i * (Nat.choose (t + (r - i)) (r - i) : ℤ)
  map_add' p q := funext fun t => by
    simp only [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c p := funext fun t => by
    simp only [Polynomial.coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, Pi.smul_apply]

/-- The Hilbert polynomial / Euler characteristic homomorphism `χ_r : K₀(ℙʳ) →ₗ[ℤ] (ℕ → ℤ)`. -/
def hilbertPoly (r : ℕ) : K0Proj r →ₗ[ℤ] (ℕ → ℤ) :=
  Submodule.liftQ ((koszulIdeal r).restrictScalars ℤ) (hilbertPolyPre r) (fun p hp => by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    funext t
    change ∑ i ∈ Finset.range (r + 1),
      (Polynomial.X ^ (r + 1) * q).coeff i * (Nat.choose (t + (r - i)) (r - i) : ℤ) = 0
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (Finset.mem_range.mp hi)), zero_mul])

/-- Explicit image of the basis class `h₁^i ⊠ h₂^j = [𝒪_{ℙ^{m-i} × ℙ^{n-j}}]` in `K₀(ℙᴺ)`. -/
def segreBasisClass (m n i j : ℕ) : K0Proj (m * n + m + n) :=
  let p := m - i
  let q := n - j
  let N := m * n + m + n
  ∑ r ∈ Finset.range (min p q + 1),
    ((-1 : ℤ) ^ r * (Nat.choose (p + q - r) p : ℤ) * (Nat.choose p r : ℤ)) •
      (hClass N) ^ (N - (p + q - r))

/-- Polynomial-level bilinear Segre pushforward map. -/
def segrePushforwardPre (m n : ℕ) :
    Polynomial ℤ →ₗ[ℤ] Polynomial ℤ →ₗ[ℤ] K0Proj (m * n + m + n) where
  toFun f :=
    { toFun := fun g =>
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (f.coeff i * g.coeff j) • segreBasisClass m n i j
      map_add' := fun g₁ g₂ => by
        simp only [Polynomial.coeff_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm,
          mul_smul, ← Finset.smul_sum] }
  map_add' f₁ f₂ := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Polynomial.coeff_add,
      add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Polynomial.coeff_smul,
      smul_eq_mul, RingHom.id_apply, mul_assoc, mul_smul, ← Finset.smul_sum]

/-- The Segre pushforward `σ_* : K₀(ℙᵐ) →ₗ[ℤ] K₀(ℙⁿ) →ₗ[ℤ] K₀(ℙ^{mn+m+n})`. -/
def segrePushforward (m n : ℕ) :
    K0Proj m →ₗ[ℤ] K0Proj n →ₗ[ℤ] K0Proj (m * n + m + n) :=
  Submodule.liftQ ((koszulIdeal m).restrictScalars ℤ)
    { toFun := fun f =>
        Submodule.liftQ ((koszulIdeal n).restrictScalars ℤ) (segrePushforwardPre m n f)
          (fun g hg => by
            rcases Ideal.mem_span_singleton.mp hg with ⟨q, rfl⟩
            simp only [LinearMap.mem_ker, segrePushforwardPre, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
            rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (Finset.mem_range.mp hj)),
              mul_zero, zero_smul])
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext
        intro y
        induction y using Submodule.Quotient.induction_on with
        | H g => exact LinearMap.congr_fun (map_add (segrePushforwardPre m n) f₁ f₂) g
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro y
        induction y using Submodule.Quotient.induction_on with
        | H g => exact LinearMap.congr_fun (map_smul (segrePushforwardPre m n) c f) g }
    (fun f hf => by
      rcases Ideal.mem_span_singleton.mp hf with ⟨q, rfl⟩
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H g =>
        change segrePushforwardPre m n (Polynomial.X ^ (m + 1) * q) g = 0
        simp only [segrePushforwardPre, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (Finset.mem_range.mp hi)),
          zero_mul, zero_smul])

theorem main :
    -- 1. Ring & Koszul structure of K₀(ℙʳ)
    (∀ r : ℕ,
      (hClass r) ^ (r + 1) = 0 ∧
      O_one r * O_minus_one r = 1 ∧
      (∀ a b : ℤ, lineBundleClass r (a + b) = lineBundleClass r a * lineBundleClass r b) ∧
      (∀ a : ℤ,
        ∑ j ∈ Finset.range (r + 2),
          ((-1 : ℤ) ^ j * (Nat.choose (r + 1) j : ℤ)) • lineBundleClass r (a - j) = 0)) ∧
    -- 2. Hilbert polynomial twisting shift and injectivity
    (∀ r : ℕ,
      (∀ (x : K0Proj r) (a t : ℕ),
        hilbertPoly r (lineBundleClass r a * x) t = hilbertPoly r x (t + a)) ∧
      (∀ (a t : ℕ),
        hilbertPoly r (lineBundleClass r a) t = (Nat.choose (t + a + r) r : ℤ)) ∧
      Function.Injective (hilbertPoly r)) ∧
    -- 3. Exact Künneth Hilbert polynomial identity and uniqueness of the Segre pushforward
    (∀ m n : ℕ,
      (∀ (x : K0Proj m) (y : K0Proj n) (t : ℕ),
        hilbertPoly (m * n + m + n) (segrePushforward m n x y) t =
          hilbertPoly m x t * hilbertPoly n y t) ∧
      (∀ Φ : K0Proj m →ₗ[ℤ] K0Proj n →ₗ[ℤ] K0Proj (m * n + m + n),
        (∀ x y t, hilbertPoly (m * n + m + n) (Φ x y) t =
          hilbertPoly m x t * hilbertPoly n y t) →
        Φ = segrePushforward m n)) ∧
    -- 4. Projection formula for σ*(𝒪(c)) = 𝒪(c) ⊠ 𝒪(c)
    (∀ (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (c : ℤ),
      segrePushforward m n (lineBundleClass m c * x) (lineBundleClass n c * y) =
        lineBundleClass (m * n + m + n) c * segrePushforward m n x y) ∧
    -- 5. Line-bundle basis reduction for arbitrary coherent sheaves & ℙ¹ × ℙ¹ ↪ ℙ³ quadric
    ((∀ (r : ℕ) (x : K0Proj r),
        ∃! (α : Fin (r + 1) → ℤ), x = ∑ a : Fin (r + 1), α a • lineBundleClass r a.1) ∧
     (∀ (m n : ℕ) (x : K0Proj m) (y : K0Proj n)
        (α : Fin (m + 1) → ℤ) (β : Fin (n + 1) → ℤ),
        x = ∑ a : Fin (m + 1), α a • lineBundleClass m a.1 →
        y = ∑ b : Fin (n + 1), β b • lineBundleClass n b.1 →
        segrePushforward m n x y =
          ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
            (α a * β b) • segrePushforward m n (lineBundleClass m a.1) (lineBundleClass n b.1)) ∧
     segrePushforward 1 1 1 1 = 2 • hClass 3 - (hClass 3) ^ 2 ∧
     segrePushforward 1 1 1 1 = 1 - lineBundleClass 3 (-2)) := by
  sorry

end

end OMA.S_mo_445501
