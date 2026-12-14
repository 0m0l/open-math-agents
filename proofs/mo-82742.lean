import OMAStatements.S_mo_82742
import Mathlib

/-!
Disproof of the statement for MathOverflow question 82742.

Counterexample: `A = ℚ[[X_0, X_1, ...]]` (formal power series in countably many variables), a
local domain that is not noetherian, and `M = k = A / m`. `M` is cyclic and killed by the
non-zero-divisor `X_0`. If `Tor_1^A(k, k)` were finitely generated, then `m / m^2` would be
finitely generated (first part, valid for every local ring: from a projective resolution `P` of
`k` one gets a surjection from `H_1(k ⊗ P)` onto `m / m^2`), but the linear parts of the
variables `X_0, ..., X_n` show that `m / m^2` needs more than `n` generators for every `n`.
-/

namespace OMA.P_mo_82742

open CategoryTheory IsLocalRing TensorProduct

variable {A : Type} [CommRing A] [IsLocalRing A]

/-- The bilinear map `(r, c) ↦ r • c` from `k × m/m^2` to `m/m^2`. -/
noncomputable def smulB : ResidueField A →ₗ[A] CotangentSpace A →ₗ[A] CotangentSpace A :=
  LinearMap.mk₂ A (fun (r : ResidueField A) (c : CotangentSpace A) => r • c)
    (fun r r' c => add_smul r r' c) (fun a r c => smul_assoc a r c)
    (fun r c c' => smul_add r c c')
    (fun a r c => smul_comm r a c)

theorem key_linear {P2 P1 P0 : Type} [AddCommGroup P2] [AddCommGroup P1] [AddCommGroup P0]
    [Module A P2] [Module A P1] [Module A P0]
    (d2 : P2 →ₗ[A] P1) (d1 : P1 →ₗ[A] P0) (ε : P0 →ₗ[A] ResidueField A) (φ : P0 →ₗ[A] A)
    (hφ : ∀ x, residue A (φ x) = ε x) (h21 : ∀ x, d1 (d2 x) = 0) (hε : ∀ x, ε (d1 x) = 0)
    (hex : ∀ x, ε x = 0 → ∃ y, d1 y = x) (hsurj : Function.Surjective ε)
    {Q1 Q0 : Type} [AddCommGroup Q1] [AddCommGroup Q0] [Module A Q1] [Module A Q0]
    (j : Q1 ≃ₗ[A] ResidueField A ⊗[A] P1) (g : Q1 →ₗ[A] Q0)
    (hg : ∀ z, d1.lTensor (ResidueField A) z = 0 → g (j.symm z) = 0)
    (N : Submodule A (LinearMap.ker g))
    (hN : ∀ n ∈ N, ∃ y, j (n : Q1) = d2.lTensor (ResidueField A) y)
    (hfin : Module.Finite A (LinearMap.ker g ⧸ N)) :
    Module.Finite A (CotangentSpace A) := by
  have hmem : ∀ x, φ (d1 x) ∈ maximalIdeal A := fun x => by
    rw [← residue_eq_zero_iff, hφ, hε]
  let θ : P1 →ₗ[A] maximalIdeal A := (φ ∘ₗ d1).codRestrict (maximalIdeal A) hmem
  let c : maximalIdeal A →ₗ[A] CotangentSpace A := (maximalIdeal A).toCotangent
  let T : ResidueField A ⊗[A] P1 →ₗ[A] CotangentSpace A :=
    TensorProduct.lift smulB ∘ₗ (LinearMap.lTensor (ResidueField A) (c ∘ₗ θ))
  have hT : ∀ p : P1, T ((1 : ResidueField A) ⊗ₜ[A] p) = c (θ p) := fun p => by
    simp [T, smulB]
  have hT0 : ∀ y, T (d2.lTensor (ResidueField A) y) = 0 := fun y => by
    have h0 : (c ∘ₗ θ) ∘ₗ d2 = 0 := by
      ext x
      have : θ (d2 x) = 0 := by
        apply Subtype.ext
        simp [θ, h21]
      simp [this]
    have : T ∘ₗ d2.lTensor (ResidueField A) = 0 := by
      simp only [T, LinearMap.comp_assoc, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
        LinearMap.comp_zero]
    exact LinearMap.congr_fun this y
  let ψ : (LinearMap.ker g ⧸ N) →ₗ[A] CotangentSpace A :=
    Submodule.liftQ N (T ∘ₗ j.toLinearMap ∘ₗ (LinearMap.ker g).subtype) (fun n hn => by
      obtain ⟨y, hy⟩ := hN n hn
      simp [hy, hT0])
  have hψ : Function.Surjective ψ := by
    intro t
    obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective t
    obtain ⟨e, he⟩ := hsurj 1
    have hae : ε ((a : A) • e) = 0 := by
      rw [map_smul, he, Algebra.smul_def, mul_one]
      exact (residue_eq_zero_iff _).2 a.2
    obtain ⟨p, hp⟩ := hex _ hae
    have hz : j.symm ((1 : ResidueField A) ⊗ₜ[A] p) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker]
      apply hg
      rw [LinearMap.lTensor_tmul, hp, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
      have : algebraMap A (ResidueField A) (a : A) = 0 := (residue_eq_zero_iff _).2 a.2
      rw [this, TensorProduct.zero_tmul]
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
    have h1 : ψ (Submodule.Quotient.mk ⟨_, hz⟩) = c (θ p) := by
      simp [ψ, hT]
    rw [h1]
    change (maximalIdeal A).toCotangent (θ p) = (maximalIdeal A).toCotangent a
    rw [Ideal.toCotangent_eq]
    have h2 : ((θ p : maximalIdeal A) : A) = (a : A) * φ e := by
      simp [θ, hp]
    have h3 : φ e - 1 ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, hφ, he, map_one, sub_self]
    have h4 : ((θ p : maximalIdeal A) : A) - (a : A) = (a : A) * (φ e - 1) := by
      rw [h2]; ring
    rw [h4, pow_two]
    exact Ideal.mul_mem_mul a.2 h3
  exact Module.Finite.of_surjective ψ hψ


theorem tor_finite_imp
    (h : Module.Finite A
      (((Tor (ModuleCat.{0} A) 1).obj (ModuleCat.of A (ResidueField A))).obj
        (ModuleCat.of A (ResidueField A)))) :
    Module.Finite A (CotangentSpace A) := by
  let Y : ModuleCat.{0} A := ModuleCat.of A (ResidueField A)
  let P : ProjectiveResolution Y := ProjectiveResolution.of Y
  let F : ModuleCat.{0} A ⥤ ModuleCat.{0} A := (MonoidalCategory.tensoringLeft (ModuleCat A)).obj Y
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let i1 := P.isoLeftDerivedObj F 1
  let i2 := K.homologyIsoSc' 2 1 0 (by simp) (by simp)
  let i3 := (K.sc' 2 1 0).moduleCatHomologyIso
  have hfin : Module.Finite A (LinearMap.ker (K.sc' 2 1 0).g.hom ⧸
      LinearMap.range (K.sc' 2 1 0).moduleCatToCycles) :=
    @Module.Finite.equiv _ _ _ _ _ _ _ _ h (i1 ≪≫ i2 ≪≫ i3).toLinearEquiv
  let q : ModuleCat.of A A ⟶ Y := ModuleCat.ofHom (Algebra.linearMap A (ResidueField A))
  have hq : Epi q := by
    rw [ModuleCat.epi_iff_surjective]
    exact residue_surjective
  let ε : P.complex.X 0 ⟶ Y := P.π.f 0
  have hεepi : Epi ε := inferInstanceAs (Epi (P.π.f 0))
  let φ : P.complex.X 0 ⟶ ModuleCat.of A A := Projective.factorThru ε q
  have hφ : φ ≫ q = ε := Projective.factorThru_comp ε q
  have hex : (ShortComplex.mk (P.complex.d 1 0) ε P.complex_d_comp_π_f_zero).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork
  rw [ShortComplex.moduleCat_exact_iff] at hex
  refine key_linear (P.complex.d 2 1).hom (P.complex.d 1 0).hom ε.hom φ.hom ?_ ?_ ?_ hex ?_
    (LinearEquiv.refl A _) (K.sc' 2 1 0).g.hom ?_
    (LinearMap.range (K.sc' 2 1 0).moduleCatToCycles) ?_ hfin
  · intro x
    exact ConcreteCategory.congr_hom hφ x
  · intro x
    exact ConcreteCategory.congr_hom (P.complex.d_comp_d 2 1 0) x
  · intro x
    exact ConcreteCategory.congr_hom P.complex_d_comp_π_f_zero x
  · exact (ModuleCat.epi_iff_surjective ε).1 hεepi
  · intro z hz
    exact hz
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, rfl⟩


/-- The counterexample ring: formal power series over `ℚ` in countably many variables. -/
abbrev R : Type := MvPowerSeries ℕ ℚ

theorem mem_max_iff (a : R) : a ∈ maximalIdeal R ↔ MvPowerSeries.constantCoeff a = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

theorem coeff_single_mul (i : ℕ) (b a : R) :
    MvPowerSeries.coeff (Finsupp.single i 1) (b * a) =
      MvPowerSeries.constantCoeff b * MvPowerSeries.coeff (Finsupp.single i 1) a +
        MvPowerSeries.coeff (Finsupp.single i 1) b * MvPowerSeries.constantCoeff a := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem residue_C (b : R) :
    residue R (MvPowerSeries.C (MvPowerSeries.constantCoeff b)) = residue R b := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_max_iff]
  simp

/-- The linear parts of the elements of the maximal ideal, read in the residue field. -/
noncomputable def L (N : ℕ) : maximalIdeal R →ₗ[R] (Fin N → ResidueField R) where
  toFun a i := residue R (MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single (i : ℕ) 1) (a : R)))
  map_add' a b := by
    funext i
    simp
  map_smul' b a := by
    funext i
    have ha : MvPowerSeries.constantCoeff (a : R) = 0 := (mem_max_iff _).1 a.2
    simp only [Submodule.coe_smul, smul_eq_mul, coeff_single_mul, ha, mul_zero, add_zero,
      map_mul, RingHom.id_apply, Pi.smul_apply, residue_C]
    rw [Algebra.smul_def]
    rfl

theorem L_X (N : ℕ) (j : Fin N) (hj : (MvPowerSeries.X (j : ℕ) : R) ∈ maximalIdeal R) :
    L N ⟨MvPowerSeries.X (j : ℕ), hj⟩ = Pi.single j 1 := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [L, MvPowerSeries.coeff_X]
  · have h1 : (Finsupp.single (i : ℕ) 1 : ℕ →₀ ℕ) ≠ Finsupp.single (j : ℕ) 1 := by
      intro h
      exact hij (Fin.ext ((Finsupp.single_left_inj one_ne_zero).1 h))
    simp [L, MvPowerSeries.coeff_X, h1, hij]

theorem L_smul_le (N : ℕ) :
    (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R)) ≤ LinearMap.ker (L N) := by
  rw [Submodule.smul_le]
  intro a ha x _
  rw [LinearMap.mem_ker, map_smul]
  funext i
  rw [Pi.smul_apply, Algebra.smul_def]
  have : algebraMap R (ResidueField R) a = 0 := (residue_eq_zero_iff _).2 ha
  rw [this, zero_mul]
  rfl

theorem not_finite_cotangent : ¬ Module.Finite R (CotangentSpace R) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := h.fg_top
  let N := s.card + 1
  let gN : CotangentSpace R →ₗ[R] (Fin N → ResidueField R) :=
    Submodule.liftQ _ (L N) (L_smul_le N)
  let V : Submodule (ResidueField R) (Fin N → ResidueField R) :=
    Submodule.span (ResidueField R) ((s.image gN : Finset _) : Set (Fin N → ResidueField R))
  have hV : ∀ j : Fin N, (Pi.single j 1 : Fin N → ResidueField R) ∈ V := by
    intro j
    have hj : (MvPowerSeries.X (j : ℕ) : R) ∈ maximalIdeal R := by
      rw [mem_max_iff]; simp
    have h1 : gN ((maximalIdeal R).toCotangent ⟨_, hj⟩) = Pi.single j 1 := L_X N j hj
    rw [← h1]
    have h2 : (maximalIdeal R).toCotangent ⟨_, hj⟩ ∈ Submodule.span R (s : Set (CotangentSpace R)) := by
      rw [hs]; trivial
    have h3 := Submodule.mem_map_of_mem (f := gN) h2
    rw [Submodule.map_span] at h3
    have h4 := Submodule.span_le_restrictScalars R (ResidueField R) (gN '' (s : Set (CotangentSpace R))) h3
    simpa [V] using h4
  have hVtop : V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ResidueField R) (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using hV j
  have h5 : Module.finrank (ResidueField R) V ≤ (s.image gN).card :=
    finrank_span_finset_le_card _
  rw [hVtop, finrank_top, Module.finrank_fin_fun] at h5
  have h6 := Finset.card_image_le (s := s) (f := gN)
  omega


theorem torsion_residue : Module.IsTorsion R (ResidueField R) := by
  intro x
  have hX : (MvPowerSeries.X 0 : R) ≠ 0 := by
    intro h
    have h' := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
    simp [MvPowerSeries.coeff_X] at h'
  refine ⟨⟨MvPowerSeries.X 0, mem_nonZeroDivisors_of_ne_zero hX⟩, ?_⟩
  change (MvPowerSeries.X 0 : R) • x = 0
  have h0 : algebraMap R (ResidueField R) (MvPowerSeries.X 0) = 0 := by
    apply (residue_eq_zero_iff _).2
    rw [mem_max_iff]; simp
  rw [Algebra.smul_def, h0, zero_mul]

end OMA.P_mo_82742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82742.main) := by
  intro h
  have h1 := h OMA.P_mo_82742.R (IsLocalRing.ResidueField OMA.P_mo_82742.R)
    (Module.Finite.of_surjective (Algebra.linearMap OMA.P_mo_82742.R _)
      IsLocalRing.residue_surjective)
    OMA.P_mo_82742.torsion_residue
  exact OMA.P_mo_82742.not_finite_cotangent (OMA.P_mo_82742.tor_finite_imp h1)
