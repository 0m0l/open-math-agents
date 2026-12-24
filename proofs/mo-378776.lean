import OMAStatements.S_mo_378776
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_378776.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Dold-Kan delooping B A ↔ A[1]
    intro C _ _ A
    let S1 := (HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A
    let BA := (CategoryTheory.Abelian.DoldKan.Γ (A := C)).obj S1
    let e : (CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA ≅ S1 :=
      (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).counitIso.app S1
    have he1 : ((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X 1 ≅ A :=
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) 1).mapIso e) ≪≫
        HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 A
    have hzero_n : ∀ n : ℕ, n ≠ 1 → IsZero (((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X n) := by
      intro n hn
      have hz : IsZero (S1.X n) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 A n hn
      exact hz.of_iso ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso e)
    have hzero0 : IsZero (BA.obj (op (SimplexCategory.mk 0))) := by
      have hzN0 : IsZero (((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X 0) :=
        hzero_n 0 (by omega)
      have e0 : ((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X 0 ≅
          BA.obj (op (SimplexCategory.mk 0)) :=
        @asIso _ _ _ _ (⊤ : Subobject (BA.obj (op (SimplexCategory.mk 0)))).arrow
          (Subobject.isIso_top_arrow)
      exact hzN0.of_iso e0.symm
    exact ⟨⟨e⟩, ⟨he1⟩, hzero_n, hzero0⟩
  · -- Part 2: General Ext^1 as a quotient of Z^1
    intro R _ G A P0 P1 P2 _ _ _ _ _ _ _ _ _ _ ε d0 d1 hε he0 he1
    let δ0 : (P0 →ₗ[R] A) →ₗ[R] (P1 →ₗ[R] A) :=
      { toFun := fun f => f ∘ₗ d0
        map_add' := fun f g => LinearMap.add_comp _ _ _
        map_smul' := fun r f => by ext; rfl }
    let δ1 : (P1 →ₗ[R] A) →ₗ[R] (P2 →ₗ[R] A) :=
      { toFun := fun f => f ∘ₗ d1
        map_add' := fun f g => LinearMap.add_comp _ _ _
        map_smul' := fun r f => by ext; rfl }
    let q := (Submodule.comap (LinearMap.ker δ1).subtype δ0.range).mkQ
    have hδ2 : δ1 ∘ₗ δ0 = 0 := by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
      change f (d0 (d1 x)) = 0
      have hx : d1 x ∈ d0.ker := by rw [← he1]; exact ⟨x, rfl⟩
      rw [LinearMap.mem_ker.1 hx, map_zero]
    have hker0 : Nonempty (LinearMap.ker δ0 ≃ₗ[R] (G →ₗ[R] A)) := by
      let toG : LinearMap.ker δ0 →ₗ[R] (G →ₗ[R] A) :=
        { toFun := fun f =>
            let eQ := LinearMap.quotKerEquivOfSurjective ε hε
            (Submodule.liftQ ε.ker f.1 (by
              intro x hx
              rw [← he0] at hx
              obtain ⟨y, rfl⟩ := hx
              exact LinearMap.congr_fun f.2 y)) ∘ₗ eQ.symm.toLinearMap
          map_add' := fun f g => by
            apply LinearMap.ext; intro z
            obtain ⟨x, rfl⟩ := hε z
            have hsym : (LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x) =
                Submodule.Quotient.mk x := by
              apply (LinearMap.quotKerEquivOfSurjective ε hε).injective
              simp
            simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_toLinearMap, hsym]
            rfl
          map_smul' := fun r f => by
            apply LinearMap.ext; intro z
            obtain ⟨x, rfl⟩ := hε z
            have hsym : (LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x) =
                Submodule.Quotient.mk x := by
              apply (LinearMap.quotKerEquivOfSurjective ε hε).injective
              simp
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
              RingHom.id_apply, hsym]
            rfl }
      let invG : (G →ₗ[R] A) →ₗ[R] LinearMap.ker δ0 :=
        { toFun := fun h => ⟨h ∘ₗ ε, by
            apply LinearMap.ext; intro y
            change h (ε (d0 y)) = 0
            have hy : d0 y ∈ ε.ker := by rw [← he0]; exact ⟨y, rfl⟩
            rw [LinearMap.mem_ker.1 hy, map_zero]⟩
          map_add' := fun h1 h2 => Subtype.ext (by ext x; rfl)
          map_smul' := fun r h => Subtype.ext (by ext x; rfl) }
      refine ⟨LinearEquiv.ofLinearMap toG invG ?_ ?_⟩
      · apply LinearMap.ext; intro h; apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := hε z
        have hsym : (LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x) =
            Submodule.Quotient.mk x := by
          apply (LinearMap.quotKerEquivOfSurjective ε hε).injective
          simp
        change (Submodule.liftQ ε.ker (h ∘ₗ ε)
            (fun y hy => by simp [LinearMap.mem_ker.1 hy]))
            ((LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x)) = h (ε x)
        rw [hsym]; rfl
      · apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro x
        have hsym : (LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x) =
            Submodule.Quotient.mk x := by
          apply (LinearMap.quotKerEquivOfSurjective ε hε).injective
          simp
        change (Submodule.liftQ ε.ker f.1 (by
            intro y hy; rw [← he0] at hy; obtain ⟨z, rfl⟩ := hy
            exact LinearMap.congr_fun f.2 z))
            ((LinearMap.quotKerEquivOfSurjective ε hε).symm (ε x)) = f.1 x
        rw [hsym]; rfl
    exact ⟨δ0, δ1, q, fun _ => rfl, fun _ => rfl, hδ2, hker0,
      Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
  · -- Part 3: Concrete non-embedding Ext^1_Z(Z/2, Z) = Z/2 into Z
    let ε : ℤ →ₗ[ℤ] ZMod 2 :=
      { toFun := fun n => (n : ZMod 2)
        map_add' := fun a b => Int.cast_add a b
        map_smul' := fun r a => by simp [zsmul_eq_mul] }
    let d0 : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (2 : ℤ)
    let d1 : (Fin 0 → ℤ) →ₗ[ℤ] ℤ := 0
    let δ0 : (ℤ →ₗ[ℤ] ℤ) →ₗ[ℤ] (ℤ →ₗ[ℤ] ℤ) :=
      { toFun := fun f => f ∘ₗ d0
        map_add' := fun f g => LinearMap.add_comp _ _ _
        map_smul' := fun r f => by ext; rfl }
    let δ1 : (ℤ →ₗ[ℤ] ℤ) →ₗ[ℤ] ((Fin 0 → ℤ) →ₗ[ℤ] ℤ) :=
      { toFun := fun f => f ∘ₗ d1
        map_add' := fun f g => LinearMap.add_comp _ _ _
        map_smul' := fun r f => by ext; rfl }
    have hε : Function.Surjective ε := by
      intro y; fin_cases y
      · exact ⟨0, by change ((0 : ℤ) : ZMod 2) = 0; decide⟩
      · exact ⟨1, by change ((1 : ℤ) : ZMod 2) = 1; decide⟩
    have he0 : d0.range = ε.ker := by
      ext n
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ m : ℤ, 2 * m = n) ↔ (n : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
    have he1 : d1.range = d0.ker := by
      ext n
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨_, rfl⟩; change (2 : ℤ) * 0 = 0; omega
      · intro hn; change (2 : ℤ) * n = 0 at hn
        exact ⟨0, by change 0 = n; omega⟩
    have hδ1_zero : δ1 = 0 := by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
      change f 0 = 0; exact map_zero f
    let hker1 : LinearMap.ker δ1 ≃ₗ[ℤ] ℤ :=
      { toFun := fun f => f.1 1
        invFun := fun n => ⟨LinearMap.lsmul ℤ ℤ n, by rw [hδ1_zero]; rfl⟩
        left_inv := fun ⟨f, _⟩ => Subtype.ext (by
          apply LinearMap.ext; intro x
          dsimp only
          change f 1 * x = f x
          simpa [smul_eq_mul, mul_comm] using (map_smul f x (1 : ℤ)).symm)
        right_inv := fun n => by change n * 1 = n; omega
        map_add' := fun f g => rfl
        map_smul' := fun r f => rfl }
    have hrange0 : ∀ f : LinearMap.ker δ1,
        f ∈ Submodule.comap (LinearMap.ker δ1).subtype δ0.range ↔ (2 : ℤ) ∣ hker1 f := by
      intro f
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      constructor
      · rintro ⟨g, hg⟩
        have h1 : g (2 * 1) = f.1 1 := LinearMap.congr_fun hg 1
        refine ⟨g 1, ?_⟩
        dsimp [hker1]
        rw [← h1, show (2 : ℤ) * 1 = (2 : ℤ) • (1 : ℤ) by norm_num, map_zsmul, zsmul_eq_mul]
        norm_num
      · rintro ⟨m, hm⟩
        refine ⟨LinearMap.lsmul ℤ ℤ m, ?_⟩
        apply LinearMap.ext; intro x
        change m * (2 * x) = f.1 x
        have hx : f.1 x = x * f.1 1 := by
          simpa [smul_eq_mul, mul_comm] using map_smul f.1 x (1 : ℤ)
        rw [hx, show f.1 1 = 2 * m from by dsimp [hker1] at hm; exact hm]; ring
    let toZ2 : LinearMap.ker δ1 →ₗ[ℤ] ZMod 2 :=
      { toFun := fun f => (hker1 f : ZMod 2)
        map_add' := fun f g => by rw [map_add, Int.cast_add]
        map_smul' := fun r f => by rw [map_smul]; simp [zsmul_eq_mul] }
    have htoZ2_ker : toZ2.ker = Submodule.comap (LinearMap.ker δ1).subtype δ0.range := by
      ext f
      rw [LinearMap.mem_ker, hrange0]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd (hker1 f) 2
    have htoZ2_surj : Function.Surjective toZ2 := by
      intro y; obtain ⟨n, hn⟩ := hε y
      exact ⟨hker1.symm n, by change (hker1 (hker1.symm n) : ZMod 2) = y; rw [hker1.apply_symm_apply]; exact hn⟩
    let eExt : (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) ≃ₗ[ℤ] ZMod 2 :=
      (Submodule.quotEquivOfEq _ _ htoZ2_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective toZ2 htoZ2_surj)
    have hnt : Nontrivial (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) :=
      eExt.toEquiv.nontrivial
    have hno_inj : ¬ ∃ ι : (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) →ₗ[ℤ]
        LinearMap.ker δ1, Function.Injective ι := by
      rintro ⟨ι, hι⟩
      let x := eExt.symm (1 : ZMod 2)
      have hx_ne : x ≠ 0 := by
        intro h; have := congrArg eExt h; simp [x] at this
      have h2x : (2 : ℤ) • x = 0 := by
        apply eExt.injective; rw [map_zsmul, map_zero, show eExt x = 1 from eExt.apply_symm_apply 1]
        change (2 : ℤ) • (1 : ZMod 2) = 0; decide
      have h2ι : (2 : ℤ) * hker1 (ι x) = 0 := by
        have := congrArg (fun q => hker1 (ι q)) h2x
        simpa [map_zsmul, map_zero, zsmul_eq_mul] using this
      have h0 : hker1 (ι x) = 0 := (mul_eq_zero.1 h2ι).resolve_left (by omega)
      have hι0 : ι x = 0 := hker1.injective (by rw [h0, map_zero])
      exact hx_ne (hι (by rw [hι0, map_zero]))
    exact ⟨ε, d0, d1, δ0, δ1, hε, he0, he1, fun _ => rfl, fun _ => rfl,
      ⟨hker1⟩, ⟨eExt⟩, hnt, hno_inj⟩
