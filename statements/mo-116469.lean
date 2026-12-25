import Mathlib

/-!
# Graded Local Torsion Functor `Γ_m(M) ≅ lim_→ Hom_A(A / A_{≥ i}, M)`

Source: https://mathoverflow.net/questions/116469

This file formalizes the graded torsion functor construction displayed in
MathOverflow 116469 for any `ℕ`-graded connected associative (not necessarily
commutative) `k`-algebra `A` (`A_0 = k · 1`, augmentation ideal `m = ⨁_{i ≥ 1} A_i`):
1. `tailIdeal 𝒜 i := ⨆ j ≥ i, 𝒜 j` is a decreasing chain of two-sided ideals of `A`
   (`tailIdeal 𝒜 (i + 1) ≤ tailIdeal 𝒜 i`, `a ∈ A_r, b ∈ A_{≥ i} ⇒ a * b, b * a ∈ A_{≥ r + i}`),
   and `A ⧸ tailIdeal 𝒜 1 ≃ₗ[k] k`.
2. For every left `A`-module `M`:
   - `torsionSubmod 𝒜 M := { m : M | ∃ i : ℕ, ∀ a ∈ tailIdeal 𝒜 i, a • m = 0 }` is a
     left `A`-submodule of `M` (using that `tailIdeal 𝒜 i` is a two-sided ideal: if
     `A_{≥ i} • m = 0` and `r ∈ A`, then for `a ∈ A_{≥ i}`, `a * r ∈ A_{≥ i}` so `a • (r • m) = 0`!).
   - Define the filtered colimit `ColimHom 𝒜 M` of the directed system
     `((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M)_{i : ℕ}` along the canonical quotient projections
     `A ⧸ tailIdeal 𝒜 j →ₗ[A] A ⧸ tailIdeal 𝒜 i` (`i ≤ j`), with left `A`-module action
     `(r • f)(x + A_{≥ i}) = f(x * r + A_{≥ i})`.
   - **Main isomorphism:** There is a canonical bijection
     `torsionSubmod 𝒜 M ≃ ColimHom 𝒜 M` (given by evaluation at `1 + A_{≥ i}` in one
     direction and `m ↦ [(i, x ↦ x • m)]` in the other), AND for each `i`, an additive
     equivalence `((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i` compatible with
     evaluation at `1 + A_{≥ i}` and scalar multiplication by `a`.
3. **Left-exactness of `Γ_m`:** Any `A`-linear map `f : M →ₗ[A] N` restricts to
   `torsionMap 𝒜 f : torsionSubmod 𝒜 M →ₗ[A] torsionSubmod 𝒜 N`; it preserves identity
   and composition, preserves injectivity, and preserves exactness at `K` and `M` for
   every left-exact sequence `0 → K →[ι] M →[π] N` (i.e. `ι` injective and `ker π = range ι`).
4. **Concrete non-vacuity (`A = k[X]`):** With the standard degree grading on `k[X]`,
   `torsionSubmod degSub (k[X]) = ⊥` (torsion-free), while for every `n : ℕ`,
   `torsionSubmod degSub (k[X] ⧸ Ideal.span {X^n}) = ⊤` (purely `m`-torsion).

Conventions:
- Uses `GradedAlgebra`, `Submodule`, `Ideal`, `LinearEquiv`, `Polynomial`, and
  `Quotient` from Mathlib (for arbitrary associative rings `A` over a field `k`).

What is not stated:
- Dualizing complexes over noncommutative AS Cohen-Macaulay algebras, derived local
  cohomology functors `H^i_m = R^i Γ_m`, and the relation to `Ext^i_A(A / A_{≥ i}, -)`
  asked in the remainder of the thread are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_116469

universe u

/-- The two-sided tail ideal `A_{≥ i} = ⨁_{j ≥ i} A_j` (viewed as a left `Ideal A`). -/
def tailIdeal {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (i : ℕ) : Ideal A where
  carrier := { a : A | ∀ j < i, DirectSum.decompose 𝒜 a j = 0 }
  add_mem' := fun {a b} ha hb j hj => by
    have : DirectSum.decompose 𝒜 (a + b) j = DirectSum.decompose 𝒜 a j + DirectSum.decompose 𝒜 b j := by
      rw [DirectSum.decompose_add]; rfl
    rw [this, ha j hj, hb j hj, add_zero]
  zero_mem' := fun j _ => by simp
  smul_mem' := fun r a ha j hj => by
    classical
    change DirectSum.decompose 𝒜 (r * a) j = 0
    have hsum : r = ∑ p ∈ (DirectSum.decompose 𝒜 r).support, (DirectSum.decompose 𝒜 r p : A) :=
      (DirectSum.sum_support_decompose 𝒜 r).symm
    have hsum_a : a = ∑ q ∈ (DirectSum.decompose 𝒜 a).support, (DirectSum.decompose 𝒜 a q : A) :=
      (DirectSum.sum_support_decompose 𝒜 a).symm
    rw [hsum, hsum_a, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_ge : i ≤ q := by
      by_contra hlt
      exact (DFinsupp.mem_support_iff.mp hq) (ha q (by omega))
    have hmem : (DirectSum.decompose 𝒜 r p : A) * (DirectSum.decompose 𝒜 a q : A) ∈ 𝒜 (p + q) :=
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 r p).2 (DirectSum.decompose 𝒜 a q).2
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega))

/-- Right-ideal closure of `tailIdeal 𝒜 i`. -/
def tailIdeal_mul_right_spec {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (i : ℕ) : Prop :=
  ∀ a ∈ tailIdeal 𝒜 i, ∀ r : A, a * r ∈ tailIdeal 𝒜 i

/-- The `i`-th tail-annihilated submodule `{ m ∈ M | ∀ a ∈ A_{≥ i}, a • m = 0 }`. -/
def annSubmod {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (M : Type u) [AddCommGroup M] [Module A M] (i : ℕ) : Submodule A M where
  carrier := { m : M | ∀ a ∈ tailIdeal 𝒜 i, a • m = 0 }
  add_mem' := fun {m₁ m₂} h₁ h₂ a ha => by rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
  zero_mem' := fun _ _ => smul_zero _
  smul_mem' := fun r m hm a ha => by
    classical
    rw [smul_smul]
    apply hm
    intro j hj
    have hsum_a : a = ∑ p ∈ (DirectSum.decompose 𝒜 a).support, (DirectSum.decompose 𝒜 a p : A) :=
      (DirectSum.sum_support_decompose 𝒜 a).symm
    have hsum_r : r = ∑ q ∈ (DirectSum.decompose 𝒜 r).support, (DirectSum.decompose 𝒜 r q : A) :=
      (DirectSum.sum_support_decompose 𝒜 r).symm
    rw [hsum_a, hsum_r, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hp_ge : i ≤ p := by
      by_contra hlt
      exact (DFinsupp.mem_support_iff.mp hp) (ha p (by omega))
    have hmem : (DirectSum.decompose 𝒜 a p : A) * (DirectSum.decompose 𝒜 r q : A) ∈ 𝒜 (p + q) :=
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a p).2 (DirectSum.decompose 𝒜 r q).2
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega))

/-- The `m`-torsion submodule `Γ_m(M) = { m ∈ M | ∃ i, ∀ a ∈ A_{≥ i}, a • m = 0 }`. -/
def torsionSubmod {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (M : Type u) [AddCommGroup M] [Module A M] : Submodule A M where
  carrier := { m : M | ∃ i : ℕ, ∀ a ∈ tailIdeal 𝒜 i, a • m = 0 }
  add_mem' := fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ => ⟨max i₁ i₂, fun a ha => by
    have ha₁ : a ∈ tailIdeal 𝒜 i₁ := fun j hj => ha j (lt_of_lt_of_le hj (le_max_left _ _))
    have ha₂ : a ∈ tailIdeal 𝒜 i₂ := fun j hj => ha j (lt_of_lt_of_le hj (le_max_right _ _))
    rw [smul_add, h₁ a ha₁, h₂ a ha₂, add_zero]⟩
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  smul_mem' := fun r m ⟨i, hi⟩ => ⟨i, (annSubmod 𝒜 M i).smul_mem r hi⟩

/-- Transition map `A ⧸ A_{≥ j} →ₗ[A] A ⧸ A_{≥ i}` for `i ≤ j`. -/
def tailProj {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {i j : ℕ} (hij : i ≤ j) :
    (A ⧸ tailIdeal 𝒜 j) →ₗ[A] (A ⧸ tailIdeal 𝒜 i) :=
  Submodule.mapQ (tailIdeal 𝒜 j) (tailIdeal 𝒜 i) LinearMap.id fun a ha => by
    intro r hr; exact ha r (lt_of_lt_of_le hr hij)

/-- The directed-system equivalence relation on `Σ i : ℕ, (A ⧸ A_{≥ i}) →ₗ[A] M`. -/
def colimSetoid {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (M : Type u) [AddCommGroup M] [Module A M] :
    Setoid (Σ i : ℕ, (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) where
  r x y := ∃ (m : ℕ) (h1 : x.1 ≤ m) (h2 : y.1 ≤ m),
    x.2.comp (tailProj 𝒜 h1) = y.2.comp (tailProj 𝒜 h2)
  iseqv :=
    { refl := fun x => ⟨x.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨m, h1, h2, heq⟩ => ⟨m, h2, h1, heq.symm⟩
      trans := fun {x y z} ⟨m₁, h1, h2, e1⟩ ⟨m₂, h3, h4, e2⟩ =>
        ⟨max m₁ m₂, le_trans h1 (le_max_left _ _), le_trans h4 (le_max_right _ _), by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H a =>
            have ha1 := congrArg (fun f : (A ⧸ tailIdeal 𝒜 m₁) →ₗ[A] M => f (Submodule.Quotient.mk a)) e1
            have ha2 := congrArg (fun f : (A ⧸ tailIdeal 𝒜 m₂) →ₗ[A] M => f (Submodule.Quotient.mk a)) e2
            exact ha1.trans ha2⟩ }

/-- Filtered colimit `lim_→ Hom_A(A ⧸ A_{≥ i}, M)`. -/
def ColimHom {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (M : Type u) [AddCommGroup M] [Module A M] : Type u :=
  Quotient (colimSetoid 𝒜 M)

/-- Standard degree grading on `Polynomial k`. -/
def polyDegSub (k : Type u) [Field k] (n : ℕ) : Submodule k (Polynomial k) where
  carrier := { p | ∀ m ≠ n, p.coeff m = 0 }
  add_mem' := fun ha hb m hm => by simp [ha m hm, hb m hm]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha m hm => by simp [ha m hm]

/-- Structural properties of `tailIdeal`, canonical bijection
`Γ_m(M) ≃ lim_→ Hom_A(A ⧸ A_{≥ i}, M)` (plus termwise additive equivalence at each `i`),
left-exactness of `Γ_m`, and concrete `k[X]` examples. -/
theorem main : (∀ (k A : Type u) [Field k] [Ring A] [Nontrivial A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜], 𝒜 0 = Submodule.span k {1} → (∀ i : ℕ, tailIdeal 𝒜 (i + 1) ≤ tailIdeal 𝒜 i) ∧ (∀ i : ℕ, tailIdeal_mul_right_spec 𝒜 i) ∧ (∀ r i : ℕ, ∀ a ∈ 𝒜 r, ∀ b ∈ tailIdeal 𝒜 i, a * b ∈ tailIdeal 𝒜 (r + i) ∧ b * a ∈ tailIdeal 𝒜 (r + i)) ∧ Nonempty ((A ⧸ tailIdeal 𝒜 1) ≃ₗ[k] k)) ∧ (∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (M : Type u) [AddCommGroup M] [Module A M], (∀ i : ℕ, ∃ e : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i, (∀ f, (e f).1 = f (Submodule.Quotient.mk 1)) ∧ (∀ m (a : A), e.symm m (Submodule.Quotient.mk a) = a • m.1)) ∧ ∃ e : torsionSubmod 𝒜 M ≃ ColimHom 𝒜 M, (∀ m : torsionSubmod 𝒜 M, ∃ (i : ℕ) (f : (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M), e m = Quotient.mk (colimSetoid 𝒜 M) ⟨i, f⟩ ∧ f (Submodule.Quotient.mk 1) = m.1) ∧ (∀ (i : ℕ) (f : (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M), (e.symm (Quotient.mk (colimSetoid 𝒜 M) ⟨i, f⟩)).1 = f (Submodule.Quotient.mk 1))) ∧ (∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (K M N : Type u) [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (ι : K →ₗ[A] M) (π : M →ₗ[A] N), Function.Injective ι → LinearMap.ker π = LinearMap.range ι → ∃ (ι' : torsionSubmod 𝒜 K →ₗ[A] torsionSubmod 𝒜 M) (π' : torsionSubmod 𝒜 M →ₗ[A] torsionSubmod 𝒜 N), (∀ x, (ι' x).1 = ι x.1) ∧ (∀ y, (π' y).1 = π y.1) ∧ Function.Injective ι' ∧ LinearMap.ker π' = LinearMap.range ι') ∧ ∀ (k : Type u) [Field k] (𝒜 : ℕ → Submodule k (Polynomial k)) [GradedAlgebra 𝒜], (∀ n : ℕ, 𝒜 n = polyDegSub k n) → torsionSubmod 𝒜 (Polynomial k) = ⊥ ∧ ∀ n : ℕ, torsionSubmod 𝒜 (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ n}) = ⊤ := by sorry

end OMA.S_mo_116469
