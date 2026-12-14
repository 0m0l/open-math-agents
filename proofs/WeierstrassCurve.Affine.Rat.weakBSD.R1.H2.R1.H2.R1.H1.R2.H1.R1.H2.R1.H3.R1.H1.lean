import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1
-- Credit: @sonyafarmer54-art
-- H1 := ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime → let I : Ideal ℤ := Ideal.span {(q : ℤ)} let S := IsDedekindDomain.primesOverFinset I (𝓞 K) (NumberField.discr K).natAbs.factorization q = ∑ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) * I.inertiaDeg' P -- standard: local different exponent bound for a finite extension of Q_p

/-- A nonzero prime of the ring of integers lies over exactly one rational prime `p`,
and its absolute norm is a power of `p`. So the `q`-part of its norm is the inertia
degree if it lies over `q`, and trivial otherwise. -/
theorem OMA.discfact_prime (K : Type) [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (P0 : Ideal (NumberField.RingOfIntegers K)) (hP0 : P0.IsPrime) (h0 : P0 ≠ ⊥) :
    (P0 ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K) ∧
      (Ideal.absNorm P0).factorization q = (Ideal.span {(q : ℤ)}).inertiaDeg' P0) ∨
    (P0 ∉ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K) ∧
      (Ideal.absNorm P0).factorization q = 0) := by
  classical
  have hN0 : Ideal.absNorm P0 ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)
  have hNmem : ((Ideal.absNorm P0 : ℕ) : ℤ) ∈ P0.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap]
    simpa using Ideal.absNorm_mem P0
  have hu0 : P0.under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hNmem
    exact hN0 (by exact_mod_cast hNmem)
  have hup : (P0.under ℤ).IsPrime := inferInstance
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal (P0.under ℤ)).principal
  have hn' : P0.under ℤ = Ideal.span {n} := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hu0
    rw [hn']
    exact Ideal.span_singleton_eq_bot.2 rfl
  have hnp : Prime n := (Ideal.span_singleton_prime hn0).1 (hn' ▸ hup)
  have hp : (n.natAbs).Prime := Int.prime_iff_natAbs_prime.1 hnp
  have hlo : P0.LiesOver (Ideal.span {(n.natAbs : ℤ)}) := ⟨by rw [Int.span_natAbs, ← hn']⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg' P0 hp
  by_cases hpq : n.natAbs = q
  · subst hpq
    exact Or.inl ⟨⟨hP0, hlo⟩, by rw [hN, hp.factorization_pow, Finsupp.single_eq_same]⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨-, hlo'⟩
      have h1 : Ideal.span {(q : ℤ)} = Ideal.span {(n.natAbs : ℤ)} := by
        rw [hlo'.over, ← hlo.over]
      have h2 : (q : ℤ) ∈ Ideal.span {(n.natAbs : ℤ)} := by
        rw [← h1]
        exact Ideal.mem_span_singleton_self _
      rw [Ideal.mem_span_singleton] at h2
      have h3 : n.natAbs ∣ q := by exact_mod_cast h2
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h3)
    · rw [hN]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)).symm

/-- The `q`-adic valuation of the absolute norm of a nonzero ideal `J` is the sum,
over the primes `P` above `q`, of `multiplicity P J` times the inertia degree. -/
theorem OMA.discfact_ideal (K : Type) [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (S : Finset (Ideal (NumberField.RingOfIntegers K)))
    (hS : ∀ P, P ∈ S ↔
      P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K))
    (hSp : ∀ P ∈ S, Prime P)
    (J : Ideal (NumberField.RingOfIntegers K)) (hJ : J ≠ 0) :
    (Ideal.absNorm J).factorization q =
      ∑ P ∈ S, multiplicity P J * (Ideal.span {(q : ℤ)}).inertiaDeg' P := by
  classical
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun J : Ideal (NumberField.RingOfIntegers K) => J ≠ 0 →
      (Ideal.absNorm J).factorization q =
        ∑ P ∈ S, multiplicity P J * (Ideal.span {(q : ℤ)}).inertiaDeg' P) J ?_ ?_ ?_ hJ
  · intro h
    exact absurd rfl h
  · intro x hx _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    rw [Ideal.absNorm_top, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro P hP
    have hPu : ¬ IsUnit P := (hSp P hP).not_isUnit
    rw [multiplicity_of_isUnit_right hPu (Ideal.isUnit_iff.2 rfl), zero_mul]
  · intro a p ha hp ih _
    have ih' := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hNp : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.1 h)
    have hNa : Ideal.absNorm a ≠ 0 := fun h => ha (Ideal.absNorm_eq_zero_iff.1 h)
    rw [map_mul, Nat.factorization_mul hNp hNa, Finsupp.add_apply, ih']
    have hsplit : ∑ P ∈ S, multiplicity P (p * a) * (Ideal.span {(q : ℤ)}).inertiaDeg' P =
        ∑ P ∈ S, multiplicity P p * (Ideal.span {(q : ℤ)}).inertiaDeg' P +
        ∑ P ∈ S, multiplicity P a * (Ideal.span {(q : ℤ)}).inertiaDeg' P := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro P hP
      rw [multiplicity_mul (hSp P hP)
        (FiniteMultiplicity.of_prime_left (hSp P hP) (mul_ne_zero hp.ne_zero ha)), add_mul]
    rw [hsplit]
    congr 1
    have hother : ∀ P ∈ S, P ≠ p → multiplicity P p = 0 := by
      intro P hP hne
      rw [multiplicity_eq_zero]
      intro hd
      exact hne (associated_iff_eq.1 (((hSp P hP).dvd_prime_iff_associated hp).1 hd))
    rcases OMA.discfact_prime K q hq p hpP hp0 with ⟨hmem, hfac⟩ | ⟨hnot, hfac⟩
    · have hpS : p ∈ S := (hS p).2 hmem
      rw [hfac, Finset.sum_eq_single_of_mem p hpS
        (fun P hP hne => by rw [hother P hP hne, zero_mul]), multiplicity_self, one_mul]
    · rw [hfac]
      symm
      apply Finset.sum_eq_zero
      intro P hP
      have hne : P ≠ p := by
        rintro rfl
        exact hnot ((hS P).1 hP)
      rw [hother P hP hne, zero_mul]

/-- `|disc K|` is the absolute norm of the different, so its `q`-adic valuation is the
sum over the primes above `q` of the different exponent times the inertia degree. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro K _ _ q hq
  classical
  have hfact : Fact q.Prime := ⟨hq⟩
  have hI0 : (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  dsimp only
  rw [← NumberField.absNorm_differentIdeal K (NumberField.RingOfIntegers K)]
  exact OMA.discfact_ideal K q hq _
    (fun P => IsDedekindDomain.mem_primesOverFinset_iff hI0 _)
    (fun P hP => UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.1 hP))
    _ (differentIdeal_ne_bot)
