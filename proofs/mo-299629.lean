import OMAStatements.S_mo_299629
import Mathlib

/-!
Proof for MathOverflow 299629 (the answer is no), with the counterexample over `R = ZMod 4`.

* `M` is the ideal `{x | 2 x = 0} = {0, 2}` of `R`, an `R`-module with `2 M = 0`.
* `F` is the cochain complex with `F^n = R` for every `n`, whose differential `F^n → F^(n+1)` is
  multiplication by `c n`: `2` for `n ≥ 0`, `0` for odd negative `n`, `1` for even negative `n`.
  Every term is free, and `F` is exact away from degree `0`.
* The inclusion `M → R = F^0` gives a quasi-isomorphism `g : M[0] → F`, so `F ≅ M[0]` in the
  derived category.
* For every chain map `f : F → M[0]`, the composite `g ≫ f` is zero, because every linear map
  `R → M` kills `{0, 2}`. If `f` were a quasi-isomorphism then so would be the zero map of
  `M[0]`, forcing `M = 0`, which is false.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P299629

abbrev R := ZMod 4

def c (n : ℤ) : R := if 0 ≤ n then 2 else if Odd n then 0 else 1

lemma c_nn {n : ℤ} (h : 0 ≤ n) : c n = 2 := by simp [c, h]
lemma c_odd {n : ℤ} (h : n < 0) (ho : Odd n) : c n = 0 := by
  simp [c, ho, not_le.mpr h]
lemma c_even {n : ℤ} (h : n < 0) (he : Even n) : c n = 1 := by
  simp [c, Int.not_odd_iff_even.mpr he, not_le.mpr h]

lemma c_mul (n : ℤ) : c (n + 1) * c n = 0 := by
  rcases lt_trichotomy n (-1) with h | h | h
  · rcases Int.even_or_odd n with hn | hn
    · rw [c_odd (by omega) hn.add_one]; simp
    · rw [c_odd (by omega) hn]; simp
  · subst h; decide
  · rw [c_nn (by omega), c_nn (by omega)]; decide

noncomputable def dd (n : ℤ) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.mulLeft R (c n))

noncomputable def F : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of R R) dd (fun n => by
    ext
    simp [dd, c_mul])

lemma F_d (n : ℤ) (x : R) : (F.d n (n + 1)).hom x = c n * x := by
  simp [F, CochainComplex.of_d, dd]; rfl


lemma F_exact (j : ℤ) (hj : j + 1 ≠ 0) : F.ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' F j (j + 1) (j + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change ∀ x : R, (F.d (j + 1) (j + 1 + 1)).hom x = 0 → ∃ y : R, (F.d j (j + 1)).hom y = x
  intro x hx
  rw [F_d] at hx
  simp only [F_d]
  rcases lt_or_ge j 0 with h | h
  · have h' : j + 1 < 0 := by omega
    rcases Int.even_or_odd j with he | ho
    · rw [c_even h he]; exact ⟨x, by rw [one_mul]⟩
    · rw [c_even h' (Int.even_add_one.mpr (Int.not_even_iff_odd.mpr ho))] at hx
      have hx' : (1 : R) * x = 0 := hx
      rw [one_mul] at hx'
      exact ⟨0, by rw [mul_zero]; exact hx'.symm⟩
  · rw [c_nn (by omega)] at hx
    rw [c_nn h]
    have key : ∀ z : R, 2 * z = 0 → ∃ y : R, 2 * y = z := by decide
    exact key x hx

abbrev K2 : Submodule R R := LinearMap.ker (LinearMap.mulLeft R (2 : R))

abbrev M : ModuleCat.{0} R := ModuleCat.of R K2

noncomputable def φ : M ⟶ F.X 0 := ModuleCat.ofHom K2.subtype

lemma φ_apply (m : M) : (φ.hom m : R) = (m : R) := rfl

lemma hφ : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k → φ ≫ F.d 0 k = 0 := by
  intro k hk
  obtain rfl : k = 1 := by simp at hk; omega
  ext m
  change (F.d 0 (0 + 1)).hom (φ.hom m) = 0
  refine (F_d 0 (φ.hom m)).trans ?_
  rw [c_nn le_rfl]
  exact m.2

noncomputable def g : (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M ⟶ F :=
  HomologicalComplex.mkHomFromSingle φ hφ

instance g_qis : QuasiIso g := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' g (-1) 0 1 (by simp) (by simp)]
    rw [ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        change ∀ x : R, (F.d 0 1).hom x = 0 → ∃ y, (g.f 0).hom y = x
        intro x hx
        have hx' : (2 : R) * x = 0 := by
          have := F_d 0 x
          rw [c_nn le_rfl] at this
          exact this.symm.trans hx
        refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom ⟨x, hx'⟩, ?_⟩
        rw [g, HomologicalComplex.mkHomFromSingle_f]
        simp
        rfl
      · change Mono (g.f 0)
        rw [g, HomologicalComplex.mkHomFromSingle_f]
        have : Mono φ := by
          rw [ModuleCat.mono_iff_injective]
          exact Subtype.val_injective
        exact mono_comp _ _
    · simp; rfl
    · simp; rfl
    · ext
      exact (F_d (-1) 1).trans (by rw [c_odd (by norm_num) ⟨-1, by norm_num⟩]; simp; rfl)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rw [quasiIsoAt_iff_exactAt g _ (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)]
    exact F_exact j hi

noncomputable abbrev SM := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M

lemma gf_zero (f : F ⟶ SM) : g ≫ f = 0 := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    rw [HomologicalComplex.comp_f, g, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.zero_f]
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
    rw [← cancel_mono e.hom]
    simp only [Category.assoc, zero_comp]
    have : φ ≫ f.f 0 ≫ e.hom = 0 := by
      ext m
      let ψ : R →ₗ[R] K2 := (f.f 0 ≫ e.hom).hom
      change ((ψ (m : R)) : R) = 0
      have h1 : ψ (m : R) = (m : R) • ψ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1]
      have h2 := (ψ 1).2
      have hm := m.2
      change (2 : R) * (m : R) = 0 at hm
      change (2 : R) * ((ψ 1 : K2) : R) = 0 at h2
      change (m : R) * ((ψ 1 : K2) : R) = 0
      generalize ((ψ 1 : K2) : R) = w at h2 ⊢
      generalize (m : R) = u at hm ⊢
      revert u w
      decide
    rw [this, Limits.comp_zero]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ i hi).eq_of_src _ _

lemma M_ne : ¬ IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton]
  intro hs
  have : (⟨2, by simp; decide⟩ : K2) = 0 := Subsingleton.elim _ _
  have := congrArg Subtype.val this
  simp at this
  revert this; decide

lemma no_qis (f : F ⟶ SM) : ¬ QuasiIso f := by
  intro hf
  have h := (inferInstance : QuasiIso (g ≫ f))
  rw [gf_zero] at h
  have h0 : QuasiIsoAt (0 : SM ⟶ SM) 0 := inferInstance
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_zero,
    isIsoZero_iff_source_target_isZero] at h0
  exact M_ne (h0.1.of_iso (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm)

theorem sol : ¬ ∀ (R : Type) [Ring R],
    letI := HasDerivedCategory.standard (ModuleCat.{0} R);
    ∀ (M : ModuleCat.{0} R) (F : CochainComplex (ModuleCat.{0} R) ℤ),
      (∀ n : ℤ, Module.Free R (F.X n)) →
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M)) →
      ∃ f : F ⟶ (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M,
        QuasiIso f := by
  intro h
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  have hQ : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := g)).2 inferInstance
  obtain ⟨f, hf⟩ := h R M F (fun n => (inferInstance : Module.Free R R))
    ⟨(asIso (DerivedCategory.Q.map g)).symm⟩
  exact no_qis f hf

end OMA.P299629

theorem OMA.solution : type_of% @OMA.S_mo_299629.main := OMA.P299629.sol
