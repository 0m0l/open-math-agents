import Mathlib

/-!
Source: https://mathoverflow.net/questions/370169
Credit: @kent234535
-/

namespace OMA.S_mo_370169

/-- Defining relations of the arc algebra (Hasse-Schmidt jet algebra) of a `ℂ`-algebra `A`. -/
noncomputable def arcRel (A : Type) [CommRing A] [Algebra ℂ A] : Ideal (MvPolynomial (A × ℕ) ℂ) :=
  Ideal.span <|
    {MvPolynomial.X (algebraMap ℂ A c, 0) - MvPolynomial.C c | c : ℂ} ∪
    {MvPolynomial.X (algebraMap ℂ A c, n + 1) | (c : ℂ) (n : ℕ)} ∪
    {MvPolynomial.X (a + b, n) - (MvPolynomial.X (a, n) + MvPolynomial.X (b, n)) |
      (a : A) (b : A) (n : ℕ)} ∪
    {MvPolynomial.X (a * b, n) -
        ∑ i ∈ Finset.range (n + 1), MvPolynomial.X (a, i) * MvPolynomial.X (b, n - i) |
      (a : A) (b : A) (n : ℕ)}

/-- Coordinate ring `ℂ[X_∞]` of the arc scheme `X_∞` of an affine `ℂ`-scheme `X = Spec A`. -/
abbrev ArcRing (A : Type) [CommRing A] [Algebra ℂ A] : Type :=
  MvPolynomial (A × ℕ) ℂ ⧸ arcRel A

/-- The `n`-th Taylor coordinate of `a ∈ A` in `ArcRing A` (representing `D^n(a) / n!`). -/
noncomputable def arcCoord {A : Type} [CommRing A] [Algebra ℂ A] (a : A) (n : ℕ) : ArcRing A :=
  Ideal.Quotient.mk (arcRel A) (MvPolynomial.X (a, n))

/-- The canonical `ℂ`-algebra homomorphism `A →ₐ[ℂ] ArcRing A` (`a ↦ a^(0)`). -/
noncomputable def arcIncl (A : Type) [CommRing A] [Algebra ℂ A] : A →ₐ[ℂ] ArcRing A where
  toFun a := arcCoord a 0
  map_one' := by
    have h : MvPolynomial.X (algebraMap ℂ A 1, 0) - MvPolynomial.C (1 : ℂ) ∈ arcRel A :=
      Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨1, rfl⟩)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_one, sub_eq_zero] at h
    exact h
  map_mul' a b := by
    have h : MvPolynomial.X (a * b, 0) -
        ∑ i ∈ Finset.range 1, MvPolynomial.X (a, i) * MvPolynomial.X (b, 0 - i) ∈ arcRel A :=
      Ideal.subset_span (Or.inr ⟨a, b, 0, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum] at h
    simpa [arcCoord, sub_eq_zero] using h
  map_zero' := by
    have h : MvPolynomial.X (algebraMap ℂ A 0, 0) - MvPolynomial.C (0 : ℂ) ∈ arcRel A :=
      Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_zero, map_zero, sub_eq_zero] at h
    exact h
  map_add' a b := by
    have h : MvPolynomial.X (a + b, 0) - (MvPolynomial.X (a, 0) + MvPolynomial.X (b, 0)) ∈
        arcRel A :=
      Ideal.subset_span (Or.inl (Or.inr ⟨a, b, 0, rfl⟩))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, sub_eq_zero] at h
    exact h
  commutes' c := by
    have h : MvPolynomial.X (algebraMap ℂ A c, 0) - MvPolynomial.C c ∈ arcRel A :=
      Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h
    exact h

/-- The natural derivation `D` on `ArcRing B`, sending `arcCoord b n ↦ (n + 1) • arcCoord b (n + 1)`. -/
noncomputable def arcDeriv (B : Type) [CommRing B] [Algebra ℂ B] :
    Derivation ℂ (ArcRing B) (ArcRing B) :=
  let arcCoord_algebraMap_succ (c : ℂ) (n : ℕ) :
      arcCoord (algebraMap ℂ B c) (n + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr <|
      Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨c, n, rfl⟩)))
  let arcCoord_add (a b : B) (n : ℕ) :
      arcCoord (a + b) n = arcCoord a n + arcCoord b n := by
    have h : MvPolynomial.X (a + b, n) - (MvPolynomial.X (a, n) + MvPolynomial.X (b, n)) ∈
        arcRel B :=
      Ideal.subset_span (Or.inl (Or.inr ⟨a, b, n, rfl⟩))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add] at h
    exact sub_eq_zero.mp h
  let arcCoord_mul (a b : B) (n : ℕ) :
      arcCoord (a * b) n =
        ∑ i ∈ Finset.range (n + 1), arcCoord a i * arcCoord b (n - i) := by
    have h : MvPolynomial.X (a * b, n) -
        ∑ i ∈ Finset.range (n + 1), MvPolynomial.X (a, i) * MvPolynomial.X (b, n - i) ∈
        arcRel B :=
      Ideal.subset_span (Or.inr ⟨a, b, n, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum] at h
    simpa [arcCoord, sub_eq_zero] using h
  let D₀ : Derivation ℂ (MvPolynomial (B × ℕ) ℂ) (MvPolynomial (B × ℕ) ℂ) :=
    MvPolynomial.mkDerivation ℂ
      (fun p => ((p.2 + 1 : ℕ) : MvPolynomial (B × ℕ) ℂ) * MvPolynomial.X (p.1, p.2 + 1))
  let q : MvPolynomial (B × ℕ) ℂ →ₐ[ℂ] ArcRing B := Ideal.Quotient.mkₐ ℂ (arcRel B)
  have hq : ∀ (b : B) (k : ℕ), q (MvPolynomial.X (b, k)) = arcCoord b k := fun _ _ => rfl
  have hrel : ∀ x ∈ arcRel B, q (D₀ x) = 0 := by
    intro x hx
    change x ∈ Submodule.span (MvPolynomial (B × ℕ) ℂ) _ at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y hy
      rcases hy with ((⟨c, rfl⟩ | ⟨c, n, rfl⟩) | ⟨a, b, n, rfl⟩) | ⟨a, b, n, rfl⟩
      · simp only [D₀, map_sub, MvPolynomial.mkDerivation_X, ← MvPolynomial.algebraMap_eq,
          Derivation.map_algebraMap, sub_zero, zero_add, Nat.cast_one, one_mul]
        exact arcCoord_algebraMap_succ c 0
      · simp only [D₀, MvPolynomial.mkDerivation_X, map_mul]
        rw [hq, arcCoord_algebraMap_succ, mul_zero]
      · simp only [D₀, map_sub, map_add, MvPolynomial.mkDerivation_X, map_mul, ← mul_add,
          ← mul_sub, hq, arcCoord_add, sub_self, mul_zero]
      · simp only [D₀, map_sub, map_sum, map_add, Derivation.leibniz, MvPolynomial.mkDerivation_X,
          smul_eq_mul, map_mul, map_natCast, hq]
        rw [arcCoord_mul a b (n + 1), Finset.mul_sum, sub_eq_zero]
        have h1 :
            ∑ i ∈ Finset.range (n + 1),
              arcCoord a i * (((n - i + 1 : ℕ) : ArcRing B) * arcCoord b (n - i + 1)) =
            ∑ i ∈ Finset.range (n + 2),
              ((n + 1 - i : ℕ) : ArcRing B) * (arcCoord a i * arcCoord b (n + 1 - i)) := by
          symm
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show n + 1 - i = n - i + 1 by omega]
          ring
        have h2 :
            ∑ i ∈ Finset.range (n + 1),
              arcCoord b (n - i) * (((i + 1 : ℕ) : ArcRing B) * arcCoord a (i + 1)) =
            ∑ i ∈ Finset.range (n + 2),
              ((i : ℕ) : ArcRing B) * (arcCoord a i * arcCoord b (n + 1 - i)) := by
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show n + 1 - (i + 1) = n - i by omega]
          ring
        rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hi']
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy, add_zero]
    · intro r x hx hdx
      have hx0 : q x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        hdx, hx0, mul_zero, zero_mul, add_zero]
  let fLin : ArcRing B →ₗ[ℂ] ArcRing B :=
    (Submodule.restrictScalars ℂ (arcRel B)).liftQ (q.toLinearMap.comp D₀.toLinearMap)
      (fun x hx => LinearMap.mem_ker.mpr (hrel x hx))
  { toLinearMap := fLin
    map_one_eq_zero' := by
      change fLin (Ideal.Quotient.mk (arcRel B) 1) = 0
      change (Submodule.restrictScalars ℂ (arcRel B)).liftQ _ _ (Submodule.Quotient.mk 1) = 0
      rw [Submodule.liftQ_apply]
      simp [D₀.map_one_eq_zero]
    leibniz' := fun x y => by
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨s, rfl⟩
      change fLin (Ideal.Quotient.mk (arcRel B) (p * s)) =
        Ideal.Quotient.mk (arcRel B) p • fLin (Ideal.Quotient.mk (arcRel B) s) +
        Ideal.Quotient.mk (arcRel B) s • fLin (Ideal.Quotient.mk (arcRel B) p)
      have hsub : ∀ z, fLin (Ideal.Quotient.mk (arcRel B) z) = q (D₀ z) := fun z =>
        Submodule.liftQ_apply _ _ z
      rw [hsub (p * s), hsub s, hsub p, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]
      rfl }

/-- Coordinate ring `ℂ[X_{x,∞}]` of arcs on `X = Spec A` based at the closed point `x = m_x`. -/
abbrev ArcRingBased (A : Type) [CommRing A] [Algebra ℂ A] (m : Ideal A) : Type :=
  ArcRing A ⧸ Ideal.span {arcIncl A a | a ∈ m}

/-- Ring homomorphism `ℂ[Y_∞] →ₐ[ℂ] ℂ[X_{x,∞}]` corresponding to `f_{∞,x} : X_{x,∞} → Y_∞`. -/
noncomputable def arcMap {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) : ArcRing B →ₐ[ℂ] ArcRing A :=
  Ideal.Quotient.liftₐ (arcRel B)
    (MvPolynomial.aeval (fun p : B × ℕ => arcCoord (f p.1) p.2))
    (fun x hx => by
      change x ∈ Submodule.span (MvPolynomial (B × ℕ) ℂ) _ at hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y hy
        rcases hy with ((⟨c, rfl⟩ | ⟨c, n, rfl⟩) | ⟨a, b, n, rfl⟩) | ⟨a, b, n, rfl⟩
        · simp only [map_sub, MvPolynomial.aeval_X, AlgHom.commutes, MvPolynomial.aeval_C]
          have h : MvPolynomial.X (algebraMap ℂ A c, 0) - MvPolynomial.C c ∈ arcRel A :=
            Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub] at h
          exact h
        · simp only [MvPolynomial.aeval_X, AlgHom.commutes]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
            Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨c, n, rfl⟩)))
        · simp only [map_sub, map_add, MvPolynomial.aeval_X]
          have h : MvPolynomial.X (f a + f b, n) -
              (MvPolynomial.X (f a, n) + MvPolynomial.X (f b, n)) ∈ arcRel A :=
            Ideal.subset_span (Or.inl (Or.inr ⟨f a, f b, n, rfl⟩))
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add] at h
          exact h
        · simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X]
          have h : MvPolynomial.X (f a * f b, n) -
              ∑ i ∈ Finset.range (n + 1), MvPolynomial.X (f a, i) * MvPolynomial.X (f b, n - i) ∈
              arcRel A :=
            Ideal.subset_span (Or.inr ⟨f a, f b, n, rfl⟩)
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum] at h
          simpa [arcCoord] using h
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero])

/-- `f_{∞,x}^# : ℂ[Y_∞] →ₐ[ℂ] ℂ[X_{x,∞}]`. -/
noncomputable def arcMapBased {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) (m : Ideal A) : ArcRing B →ₐ[ℂ] ArcRingBased A m :=
  (Ideal.Quotient.mkₐ ℂ (Ideal.span {arcIncl A a | a ∈ m})).comp (arcMap f)

/-- The ideal `I_{x,∞} ⊆ ℂ[Y_∞]` generated by `{ D^i(P) | P ∈ ℂ[Y], f^#(P) ∈ m^(i+1) }`. -/
noncomputable def arcOrderIdeal {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) (m : Ideal A) : Ideal (ArcRing B) :=
  Ideal.span {((arcDeriv B)^[i]) (arcIncl B P) | (i : ℕ) (P : B) (_ : f P ∈ m ^ (i + 1))}

/-- Is the scheme-theoretic image of `f_{∞,x} : X_{x,∞} → Y_∞` always `V(I_{x,∞})`? -/
theorem main :
    ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
      (f : B →ₐ[ℂ] A) (m : Ideal A) [m.IsMaximal],
      RingHom.ker (arcMapBased f m).toRingHom = arcOrderIdeal f m := by
  sorry

end OMA.S_mo_370169
