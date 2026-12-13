import Mathlib

/-!
# The norm of a polynomial f in a skew polynomial ring must be in the center

Source: https://mathoverflow.net/questions/140892 (Tao Feng, 31 August 2013; citing
Proposition 1.7.1 of N. Jacobson, Finite-Dimensional Division Algebras over Fields).
Credit: @Andyi955

Let `K` be a field, `σ` an automorphism of `K` of finite order `m > 0`, and `F` the
fixed subfield of `σ` in `K`. Consider the skew polynomial ring `K[x; σ]` with
multiplication rule `x * a = σ(a) * x` (formalized via Mathlib's `SkewPolynomial K`
with the `Multiplicative ℕ`-action induced by iterating `σ`).

Because `σ^m = id`, `x^m` commutes with all elements of `K`, so `K[x^m]` embeds as a
commutative subring of `K[x; σ]` isomorphic to `K[T]` via `T ↦ x^m`. As a left
`K[x^m]`-module, `K[x; σ]` is free of rank `m` with basis `1, x, ..., x^(m-1)`. For any
`f ∈ K[x; σ]`, right multiplication `u ↦ u * f` is a left `K[x^m]`-linear endomorphism
of `K[x; σ]`. Its norm `n(f) ∈ K[x^m]` is the determinant of its matrix representation
in this basis. The theorem asserts that every coefficient of `n(f)` lies in the fixed
subfield `F` (so `n(f) ∈ F[x^m] ⊆ F(x^m)`), and equivalently its image in `K[x; σ]`
lies in the center of `K[x; σ]`.
-/

namespace OMA.S_mo_140892

/-- The action of `Multiplicative ℕ` on `K` induced by iterating a field automorphism `σ`,
which gives the skew polynomial ring `K[x; σ]` with multiplication `X * C a = C (σ a) * X`. -/
abbrev actionOfAut {K : Type*} [Field K] (σ : K ≃+* K) :
    MulSemiringAction (Multiplicative ℕ) K where
  smul n a := (σ ^ Multiplicative.toAdd n) a
  one_smul a := by
    change (σ ^ 0) a = a
    rfl
  mul_smul m n a := by
    change (σ ^ (Multiplicative.toAdd m + Multiplicative.toAdd n)) a =
      (σ ^ Multiplicative.toAdd m) ((σ ^ Multiplicative.toAdd n) a)
    rw [pow_add]
    rfl
  smul_zero n := map_zero _
  smul_add n a b := map_add _ a b
  smul_one n := map_one _
  smul_mul n a b := map_mul _ a b

/-- The ring homomorphism `K[T] →+* K[x; σ]` sending `T ↦ X^m`, identifying `K[x^m]`
as a commutative subring of `K[x; σ]` when `σ` has order `m`. -/
noncomputable def embedPow {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m) :
    letI := actionOfAut σ
    Polynomial K →+* SkewPolynomial K :=
  letI := actionOfAut σ
  Polynomial.eval₂RingHom' SkewPolynomial.CRingHom (SkewPolynomial.X ^ m) fun a => by
    change SkewPolynomial.C a * SkewPolynomial.X ^ m = SkewPolynomial.X ^ m * SkewPolynomial.C a
    rw [SkewPolynomial.C_mul_X_pow_eq_monomial, ← SkewPolynomial.monomial_zero_left,
      SkewPolynomial.X_pow_mul_monomial, zero_add]
    have hpow : (SkewPolynomial.φ (R := K))^[m] a = a := by
      rw [SkewPolynomial.φ_iterate_apply]
      change (σ ^ m) a = a
      rw [← hord, pow_orderOf_eq_one]
      rfl
    rw [hpow]

/-- The left `K[x^m]`-module structure on `K[x; σ]`, where `K[x^m]` is identified with
`Polynomial K` via `embedPow`. -/
noncomputable abbrev leftModule {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ)
    (hord : orderOf σ = m) :
    Module (Polynomial K) (SkewPolynomial K) :=
  letI := actionOfAut σ
  Module.compHom (SkewPolynomial K) (embedPow σ m hord)

/-- Right multiplication by `f` as a left `K[x^m]`-linear endomorphism of `K[x; σ]`. -/
noncomputable def rightMul {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m)
    (f : SkewPolynomial K) :
    letI := leftModule σ m hord
    SkewPolynomial K →ₗ[Polynomial K] SkewPolynomial K :=
  letI := actionOfAut σ
  letI := leftModule σ m hord
  { toFun := fun u => u * f
    map_add' := fun u v => add_mul u v f
    map_smul' := fun p u => mul_assoc (embedPow σ m hord p) u f }

/-- The `K[x^m]`-basis `1, X, ..., X^(m-1)` of the free left `K[x^m]`-module `K[x; σ]`. -/
noncomputable def powerBasis {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) :
    letI := leftModule σ m hord
    Module.Basis (Fin m) (Polynomial K) (SkewPolynomial K) :=
  letI := actionOfAut σ
  letI := leftModule σ m hord
  let lin : (Fin m → Polynomial K) →ₗ[Polynomial K] SkewPolynomial K :=
    { toFun := fun v => ∑ i : Fin m, embedPow σ m hord (v i) * SkewPolynomial.X ^ (i : ℕ)
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun p v => by
        change (∑ i : Fin m, embedPow σ m hord (p * v i) * SkewPolynomial.X ^ (i : ℕ)) =
          embedPow σ m hord p *
            ∑ i : Fin m, embedPow σ m hord (v i) * SkewPolynomial.X ^ (i : ℕ)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc] }
  have hcoeff_term : ∀ (p : Polynomial K) (i : Fin m) (d : ℕ),
      (embedPow σ m hord p * SkewPolynomial.X ^ (i : ℕ)).coeff d =
        if d % m = i.val then p.coeff (d / m) else 0 := by
    intro p i d
    have heval : embedPow σ m hord p =
        ∑ q ∈ p.support, SkewPolynomial.monomial (q * m) (p.coeff q) := by
      change p.eval₂ SkewPolynomial.CRingHom (SkewPolynomial.X ^ m) = _
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun q _ => ?_
      change SkewPolynomial.C (p.coeff q) * (SkewPolynomial.X ^ m) ^ q = _
      rw [← pow_mul, mul_comm m q, SkewPolynomial.C_mul_X_pow_eq_monomial]
    rw [heval, Finset.sum_mul]
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → SkewPolynomial K),
        (∑ q ∈ s, g q).coeff d = ∑ q ∈ s, (g q).coeff d := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_coeff]
    have hterm : ∀ q ∈ p.support,
        (SkewPolynomial.monomial (q * m) (p.coeff q) * SkewPolynomial.X ^ (i : ℕ)).coeff d =
          if q * m + i.val = d then p.coeff q else 0 := by
      intro q _
      rw [SkewPolynomial.monomial_mul_X_pow, SkewPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmod : d % m = i.val
    · rw [if_pos hmod]
      by_cases hmem : d / m ∈ p.support
      · rw [Finset.sum_eq_single (d / m)]
        · have hdiv : d / m * m + i.val = d := by
            rw [mul_comm, ← hmod, Nat.div_add_mod]
          rw [if_pos hdiv]
        · intro q _ hq
          rw [if_neg]
          intro hEq
          apply hq
          have hi : i.val < m := i.isLt
          have h2 : (q * m + i.val) / m = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, zero_add]
          rw [← h2, hEq]
        · intro hnot
          exact absurd hmem hnot
      · rw [Polynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg]
        intro hEq
        apply hmem
        have hi : i.val < m := i.isLt
        have h2 : (q * m + i.val) / m = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, zero_add]
        have hqd : d / m = q := by rw [← h2, hEq]
        rwa [hqd]
    · rw [if_neg hmod]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg]
      intro hEq
      apply hmod
      have hi : i.val < m := i.isLt
      have h1 : (q * m + i.val) % m = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [← hEq, h1]
  have hcoeff : ∀ (v : Fin m → Polynomial K) (d : ℕ),
      (lin v).coeff d = (v ⟨d % m, Nat.mod_lt d hm⟩).coeff (d / m) := by
    intro v d
    have hsum_coeff : ∀ (s : Finset (Fin m)) (g : Fin m → SkewPolynomial K),
        (∑ i ∈ s, g i).coeff d = ∑ i ∈ s, (g i).coeff d := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    change (∑ i : Fin m, embedPow σ m hord (v i) * SkewPolynomial.X ^ (i : ℕ)).coeff d = _
    rw [hsum_coeff]
    rw [Finset.sum_eq_single (⟨d % m, Nat.mod_lt d hm⟩ : Fin m)]
    · rw [hcoeff_term, if_pos rfl]
    · intro i _ hi
      rw [hcoeff_term, if_neg]
      intro hEq
      apply hi
      exact Fin.ext hEq.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hbij : Function.Bijective lin := by
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ hv
      funext i
      ext q
      have h1 := congr_arg (fun u => SkewPolynomial.coeff u (q * m + i.val)) hv
      rw [hcoeff, hcoeff] at h1
      have hi : i.val < m := i.isLt
      have hmod : (q * m + i.val) % m = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      have hdiv : (q * m + i.val) / m = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, zero_add]
      have hfin : (⟨(q * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hmod
      rw [hfin, hdiv] at h1
      exact h1
    · intro u
      refine ⟨fun i => ∑ d ∈ u.support.filter (fun d => d % m = i.val),
        Polynomial.monomial (d / m) (u.coeff d), ?_⟩
      ext d
      rw [hcoeff]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hmem : d ∈ u.support
      · rw [Finset.sum_eq_single d]
        · rw [if_pos rfl]
        · intro d' hd' hne
          rw [if_neg]
          intro hdiv
          apply hne
          have hmod' : d' % m = d % m := (Finset.mem_filter.mp hd').2
          have hd := Nat.div_add_mod d m
          have hd'eq := Nat.div_add_mod d' m
          rw [← hd, ← hd'eq, hdiv, hmod']
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨hmem, (rfl : d % m = d % m)⟩) hnot
      · rw [SkewPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun d' hd' => ?_
        rw [if_neg]
        intro hdiv
        apply hmem
        have hmod' : d' % m = d % m := (Finset.mem_filter.mp hd').2
        have hd'_mem : d' ∈ u.support := (Finset.mem_filter.mp hd').1
        have hEq : d' = d := by
          have hd := Nat.div_add_mod d m
          have hd'eq := Nat.div_add_mod d' m
          rw [← hd, ← hd'eq, hdiv, hmod']
        rwa [← hEq]
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective lin hbij).symm

/-- The norm `n(f) ∈ K[x^m]` of a skew polynomial `f ∈ K[x; σ]`, defined as the determinant
of the matrix representation of right multiplication by `f` on the free left `K[x^m]`-module
`K[x; σ]` with basis `1, X, ..., X^(m-1)`. -/
noncomputable def norm {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) (f : SkewPolynomial K) : Polynomial K :=
  letI := leftModule σ m hord
  (LinearMap.toMatrix (powerBasis σ m hm hord) (powerBasis σ m hm hord)
    (rightMul σ m hord f)).det

/-- Proposition 1.7.1 of Jacobson (MathOverflow #140892): for any field `K`, automorphism `σ`
of finite order `m > 0`, and skew polynomial `f ∈ K[x; σ]`, every coefficient of the norm
`n(f) ∈ K[x^m]` is fixed by `σ` (so `n(f) ∈ F[x^m] ⊆ F(x^m)`), and its image in `K[x; σ]`
lies in the center of `K[x; σ]`. -/
theorem main :
    ∀ (K : Type*) [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m) (hord : orderOf σ = m),
      letI := actionOfAut σ
      ∀ (f : SkewPolynomial K),
        (∀ k : ℕ, σ ((norm σ m hm hord f).coeff k) = (norm σ m hm hord f).coeff k) ∧
        embedPow σ m hord (norm σ m hm hord f) ∈ Subring.center (SkewPolynomial K) := by
  sorry

end OMA.S_mo_140892
