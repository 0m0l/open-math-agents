import OMAStatements.S_mo_277690

open OMA.S_mo_277690
open scoped DirectSum
open Filter

namespace OMA.P_mo_277690

lemma criterion (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallySmooth R A] :
    Module.Finite A Ω[A⁄R] ↔ ∀ p : PrimeSpectrum A, ∃ b : A, b ∉ p.asIdeal ∧
        Module.Free (Localization.Away b) Ω[Localization.Away b⁄R] ∧
        Module.Finite (Localization.Away b) Ω[Localization.Away b⁄R] := by
  constructor
  · intro h p
    have : Module.FinitePresentation A Ω[A⁄R] := Module.finitePresentation_of_projective _ _
    have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl Ω[A⁄R]) :=
      Module.free_of_flat_of_isLocalRing
    obtain ⟨b, hb, hf, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Ω[A⁄R])
      (Localization.AtPrime p.asIdeal)
    let e := (IsLocalizedModule.linearEquiv (Submonoid.powers b)
      (LocalizedModule.mkLinearMap (Submonoid.powers b) Ω[A⁄R])
      (KaehlerDifferential.map R R A (Localization.Away b))).extendScalarsOfIsLocalization
        (Submonoid.powers b) (Localization.Away b)
    exact ⟨b, hb, Module.Free.of_equiv e, Module.Finite.of_isLocalizedModule
      (Submonoid.powers b) (KaehlerDifferential.map R R A (Localization.Away b))⟩
  · intro h
    let s : Set A := {b | Module.Finite (Localization.Away b) Ω[Localization.Away b⁄R]}
    have hs : Ideal.span s = ⊤ := by
      by_contra hn
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
      obtain ⟨b, hb, _, hf⟩ := h ⟨m, hm.isPrime⟩
      exact hb (hle (Ideal.subset_span (show b ∈ s from hf)))
    exact Module.Finite.of_localizationSpan' s hs
      (fun b ↦ KaehlerDifferential.map R R A (Localization.Away b.1)) (fun b ↦ b.2)

lemma coordinate_sq (i : ℕ) : coordinate i * coordinate i = coordinate i := by
  apply Subtype.ext
  funext p
  change (if p = some i then (1 : ℚ) else 0) * (if p = some i then 1 else 0) = _
  split <;> simp_all [coordinate]

lemma coordinate_smul (i : ℕ) (x : Component i) : coordinate i • x = x := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp x.property
  apply Subtype.ext
  change coordinate i * x.val = x.val
  rw [← ha, ← mul_assoc, mul_comm (coordinate i) a, mul_assoc, coordinate_sq]

instance component_projective (i : ℕ) : Module.Projective Base (Component i) := by
  let l : Base →ₗ[Base] Component i :=
    (LinearMap.mulLeft Base (coordinate i)).codRestrict _ (fun x ↦
      Ideal.mem_span_singleton'.mpr ⟨x, mul_comm _ _⟩)
  apply Module.Projective.of_split (Ideal.span {coordinate i}).subtype l
  apply LinearMap.ext
  intro x
  exact coordinate_smul i x

lemma smooth : Algebra.FormallySmooth Base Total := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I _ f
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Ideal.Quotient.mkₐ Base I).toLinearMap
    (f.toLinearMap.comp (SymmetricAlgebra.ι Base Data)) Ideal.Quotient.mk_surjective
  refine ⟨SymmetricAlgebra.lift g, ?_⟩
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  simpa using LinearMap.congr_fun hg x

noncomputable def aug : Total →ₐ[Base] Base := SymmetricAlgebra.algebraMapInv

noncomputable def jet : Total →ₐ[Base] TrivSqZeroExt Base Data :=
  SymmetricAlgebra.lift (TrivSqZeroExt.inrHom (R := Base) (M := Data))

lemma jet_fst (z : Total) : (jet z).fst = aug z := by
  have h : (TrivSqZeroExt.fstHom Base Base Data).comp jet = aug := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    simp [jet, aug, SymmetricAlgebra.algebraMapInv_ι]
  exact AlgHom.congr_fun h z

lemma nonzero_chart (b : Total) (hb : point none b ≠ 0) :
    ¬ Subsingleton Ω[Chart b⁄Base] := by
  intro hs
  have he : ∀ᶠ i in atTop, point (some i) b = point none b := (aug b).property
  obtain ⟨i, hi⟩ := eventually_atTop.mp he
  have hni : point (some i) b ≠ 0 := (hi i le_rfl).symm ▸ hb
  let x : Component i := ⟨coordinate i, Ideal.mem_span_singleton_self _⟩
  let y : Data := DirectSum.lof Base ℕ Component i x
  letI : Module Total Data := Module.compHom Data aug.toRingHom
  letI : IsScalarTower Base Total Data := IsScalarTower.of_algebraMap_smul (fun r m ↦ by
    change aug (algebraMap Base Total r) • m = r • m
    simp [aug.commutes])
  let d : @Derivation Base Total Data (inferInstance : CommRing Base).toCommSemiring
      (inferInstance : CommRing Total).toCommSemiring (inferInstance : AddCommGroup Data).toAddCommMonoid
      inferInstance inferInstance inferInstance :=
    { (TrivSqZeroExt.sndHom (R := Base) (M := Data)).comp jet.toLinearMap with
      map_one_eq_zero' := by simp [jet]
      leibniz' := fun a c ↦ by
        change (jet (a * c)).snd = aug a • (jet c).snd + aug c • (jet a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]
        simp }
  let D := KaehlerDifferential.D Base Total
  let f := KaehlerDifferential.map Base Base Total (Chart b)
  have hz : f (D (SymmetricAlgebra.ι Base Data y)) = 0 := Subsingleton.elim _ _
  obtain ⟨s, hs'⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers b) f).mp hz
  obtain ⟨n, hn⟩ := s.property
  let l := Derivation.liftKaehlerDifferential (R := Base) (S := Total) (M := Data) d
  have hc := congrArg (fun z : Ω[Total⁄Base] ↦ l z) hs'
  change l (s.val • D (SymmetricAlgebra.ι Base Data y)) = l 0 at hc
  dsimp only [l] at hc
  rw [map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D] at hc
  change aug s.val • (jet (SymmetricAlgebra.ι Base Data y)).snd = 0 at hc
  rw [show jet (SymmetricAlgebra.ι Base Data y) = TrivSqZeroExt.inr y by simp [jet],
    TrivSqZeroExt.snd_inr, ← hn, map_pow] at hc
  have hd := congrArg (DirectSum.component Base ℕ Component i) hc
  rw [map_smul, map_zero, DirectSum.component.lof_self] at hd
  have hh := congrArg (fun z : Component i ↦ eval (some i) z.val) hd
  change eval (some i) ((aug b ^ n) * coordinate i) = 0 at hh
  rw [map_mul, map_pow] at hh
  simp [eval, coordinate] at hh
  exact hni (by simpa [point, aug, eval] using hh.1)

lemma not_free (b : Total) (hb : limitPoint ∈ PrimeSpectrum.basicOpen b) :
    ¬ Module.Free (Chart b) Ω[Chart b⁄Base] := by
  have hbn : point none b ≠ 0 := hb
  let q : Chart b →+* ℚ := IsLocalization.Away.lift b (g := point none) (isUnit_iff_ne_zero.mpr hbn)
  intro hf
  let B := Module.Free.chooseBasis (Chart b) Ω[Chart b⁄Base]
  have hi : Nonempty (Module.Free.ChooseBasisIndex (Chart b) Ω[Chart b⁄Base]) := by
    by_contra! h
    exact nonzero_chart b hbn (B.repr.injective.subsingleton)
  obtain ⟨i⟩ := hi
  let g := B.coord i
  let K : Submodule (Chart b) Ω[Chart b⁄Base] := Submodule.comap g (RingHom.ker q)
  let f := KaehlerDifferential.map Base Base Total (Chart b)
  let D := KaehlerDifferential.D Base Total
  have H (z : Total) : f (D z) ∈ K := by
    induction z using SymmetricAlgebra.induction with
    | algebraMap r => simp [D, K]
    | ι x =>
      induction x using DirectSum.induction_on with
      | zero => simp [K, D, f]
      | add a c ha hc => simpa only [map_add] using K.add_mem ha hc
      | of j x =>
        have hx : coordinate j • (DirectSum.lof Base ℕ Component j x) =
            DirectSum.lof Base ℕ Component j x := by rw [← map_smul, coordinate_smul]
        have hh := congrArg (fun y : Data ↦ f (D (SymmetricAlgebra.ι Base Data y))) hx
        simp only [map_smul, Derivation.map_smul] at hh
        rw [DirectSum.lof_eq_of] at hh
        change q (g (f (D (SymmetricAlgebra.ι Base Data (DirectSum.of Component j x))))) = 0
        rw [← hh, ← IsScalarTower.algebraMap_smul (R := Base) (A := Total) (coordinate j),
          f.map_smul, ← IsScalarTower.algebraMap_smul (R := Total) (A := Chart b)
            (algebraMap Base Total (coordinate j)), g.map_smul, smul_eq_mul, map_mul,
          ← IsScalarTower.algebraMap_apply Base Total (Chart b)]
        have hq : q (algebraMap Base (Chart b) (coordinate j)) = 0 := by
          rw [IsScalarTower.algebraMap_apply Base Total (Chart b), IsLocalization.Away.lift_eq]
          simp [point, eval, coordinate]
        rw [hq, zero_mul]
    | mul a c ha hc =>
      rw [D.leibniz, map_add, map_smul, map_smul]
      rw [← IsScalarTower.algebraMap_smul (R := Total) (A := Chart b) a,
        ← IsScalarTower.algebraMap_smul (R := Total) (A := Chart b) c]
      exact K.add_mem (K.smul_mem (algebraMap Total (Chart b) a) hc)
        (K.smul_mem (algebraMap Total (Chart b) c) ha)
    | add a c ha hc => simpa only [map_add] using K.add_mem ha hc
  have htop : K = ⊤ := by
    rw [← top_le_iff, ← KaehlerDifferential.span_range_map_derivation_of_isLocalization
      (R := Base) (S := Total) (T := Chart b) (Submonoid.powers b), Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact H z
  have hh : B i ∈ K := by rw [htop]; trivial
  change q (B.coord i (B i)) = 0 at hh
  simp at hh

end OMA.P_mo_277690

theorem OMA.solution : type_of% @OMA.S_mo_277690.main := by
  exact ⟨OMA.P_mo_277690.criterion, OMA.P_mo_277690.smooth,
    fun b ↦ inferInstance, OMA.P_mo_277690.not_free⟩
