import OMAStatements.S_mo_378776
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_378776.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ A BA
    have i : (CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA ≅ (HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A :=
      (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).counitIso.app _
    have hz : ∀ n : ℕ, n ≠ 1 → IsZero (((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X n) := by
      intro n hn
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 A n hn).of_iso
        ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso i)
    refine ⟨⟨i⟩, ⟨(HomologicalComplex.eval C (ComplexShape.down ℕ) 1).mapIso i ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 A⟩, hz, ?_⟩
    have h0 := hz 0 (by omega)
    exact h0.of_iso (asIso (⊤ : Subobject (BA.obj (op (SimplexCategory.mk 0)))).arrow).symm
  · intro R _ G A P0 P1 P2 _ _ _ _ _ _ _ _ _ _ ε d0 d1 hε he0 he1
    have h10 : d0 ∘ₗ d1 = 0 := by
      ext x
      have : d1 x ∈ d0.ker := he1 ▸ LinearMap.mem_range_self d1 x
      simpa using this
    have hε0 : ε ∘ₗ d0 = 0 := by
      ext x
      have : d0 x ∈ ε.ker := he0 ▸ LinearMap.mem_range_self d0 x
      simpa using this
    refine ⟨LinearMap.lcomp R A d0, LinearMap.lcomp R A d1, Submodule.mkQ _, fun _ => rfl, fun _ => rfl, ?_, ?_,
      Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
    · ext f x
      have := LinearMap.congr_fun h10 x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp [LinearMap.lcomp_apply, this]
    · have hm : ∀ g : G →ₗ[R] A, LinearMap.lcomp R A ε g ∈ LinearMap.ker (LinearMap.lcomp R A d0) := by
        intro g
        rw [LinearMap.mem_ker]
        ext x
        have := LinearMap.congr_fun hε0 x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
        simp [LinearMap.lcomp_apply, this]
      refine ⟨(LinearEquiv.ofBijective ((LinearMap.lcomp R A ε).codRestrict _ hm) ⟨?_, ?_⟩).symm⟩
      · intro a b h
        ext y
        obtain ⟨x, rfl⟩ := hε y
        exact LinearMap.congr_fun (congrArg Subtype.val h) x
      · rintro ⟨f, hf⟩
        have hk : ε.ker ≤ f.ker := by
          rw [← he0]
          rintro _ ⟨x, rfl⟩
          exact LinearMap.congr_fun (LinearMap.mem_ker.1 hf) x
        let e := ε.quotKerEquivOfSurjective hε
        refine ⟨(ε.ker.liftQ f hk) ∘ₗ e.symm.toLinearMap, Subtype.ext ?_⟩
        ext x
        have : e.symm (ε x) = Submodule.Quotient.mk x := by
          rw [LinearEquiv.symm_apply_eq]; rfl
        simp [LinearMap.lcomp_apply, this]
  · let ε : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
    let d0 : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    let d1 : (Fin 0 → ℤ) →ₗ[ℤ] ℤ := 0
    have hεs : Function.Surjective ε := ZMod.intCast_surjective
    have hker : ∀ x : ℤ, ε x = 0 ↔ ∃ y : ℤ, 2 * y = x := by
      intro x
      show (x : ZMod 2) = 0 ↔ _
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, by omega⟩, fun ⟨c, hc⟩ => ⟨c, by omega⟩⟩
    have h1 : LinearMap.ker (LinearMap.lcomp ℤ ℤ d1) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [LinearMap.mem_ker]
      ext x
      simp [LinearMap.lcomp_apply, d1]
    let e : LinearMap.ker (LinearMap.lcomp ℤ ℤ d1) ≃ₗ[ℤ] ℤ :=
      (LinearEquiv.ofTop _ h1).trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)
    have he : ∀ f, e f = f.1 1 := fun _ => rfl
    let φ := ε ∘ₗ e.toLinearMap
    have hφs : Function.Surjective φ := hεs.comp e.surjective
    have hφk : Submodule.comap (LinearMap.ker (LinearMap.lcomp ℤ ℤ d1)).subtype (LinearMap.lcomp ℤ ℤ d0).range = φ.ker := by
      ext f
      rw [LinearMap.mem_ker]
      show _ ↔ ε (e f) = 0
      rw [hker, he, Submodule.mem_comap, LinearMap.mem_range]
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨g 1, ?_⟩
        have := LinearMap.congr_fun hg 1
        simp only [LinearMap.lcomp_apply, d0, LinearMap.smul_apply, LinearMap.id_apply, Submodule.subtype_apply] at this
        rw [← this, map_smul, smul_eq_mul]
      · rintro ⟨y, hy⟩
        refine ⟨y • LinearMap.id, ?_⟩
        apply LinearMap.ext_ring
        simp only [LinearMap.lcomp_apply, d0, LinearMap.smul_apply, LinearMap.id_apply, Submodule.subtype_apply, smul_eq_mul, ← hy]
        ring
    let E := (Submodule.quotEquivOfEq _ _ hφk).trans (φ.quotKerEquivOfSurjective hφs)
    have hnt : Nontrivial (LinearMap.ker (LinearMap.lcomp ℤ ℤ d1) ⧸ Submodule.comap (LinearMap.ker (LinearMap.lcomp ℤ ℤ d1)).subtype (LinearMap.lcomp ℤ ℤ d0).range) :=
      E.toEquiv.nontrivial
    refine ⟨ε, d0, d1, LinearMap.lcomp ℤ ℤ d0, LinearMap.lcomp ℤ ℤ d1, hεs, ?_, ?_, fun _ => rfl, fun _ => rfl,
      ⟨e⟩, ⟨E⟩, hnt, ?_⟩
    · ext x
      rw [LinearMap.mem_ker, hker, LinearMap.mem_range]
      simp [d0]
    · have : LinearMap.ker d0 = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro x hx
        simp [d0] at hx
        exact hx
      rw [this]
      simp [d1]
    · rintro ⟨ι, hι⟩
      obtain ⟨a, b, hab⟩ := hnt
      have key : ∀ x, x = (0 : LinearMap.ker (LinearMap.lcomp ℤ ℤ d1) ⧸ Submodule.comap (LinearMap.ker (LinearMap.lcomp ℤ ℤ d1)).subtype (LinearMap.lcomp ℤ ℤ d0).range) := by
        intro x
        apply hι
        rw [map_zero]
        apply e.injective
        rw [map_zero]
        have h2 : (2 : ℤ) • x = 0 := by
          apply E.injective
          rw [map_smul, map_zero]
          have : ∀ z : ZMod 2, (2 : ℤ) • z = 0 := by decide
          exact this _
        have := congrArg (fun y => e (ι y)) h2
        simp only [map_smul, map_zero, smul_eq_mul] at this
        omega
      exact hab ((key a).trans (key b).symm)
