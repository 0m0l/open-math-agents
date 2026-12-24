import OMAStatements.S_mo_36450

open OMA.S_mo_36450
open CategoryTheory MonoidalCategory TensorProduct Representation Finsupp
open scoped MonoidAlgebra

namespace OMA.P_mo_36450

variable {k G H : Type} [CommRing k] [Group G] [Group H]
variable (φ : G →* H) (U : Rep k H) (W : Rep k G)

lemma mk_shift (g : G) (h : H) (w : W) :
    IndV.mk φ W.ρ (φ g * h) (W.ρ g w) = IndV.mk φ W.ρ h w := by
  simpa [IndV.mk] using Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k H).comp φ) W.ρ) g
    (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] w)

noncomputable def liftInd {B : Type} [AddCommGroup B] [Module k B]
    (f : H → W →ₗ[k] B) (hf : ∀ g h w, f (φ g * h) (W.ρ g w) = f h w) :
    Rep.ind φ W →ₗ[k] B :=
  Coinvariants.lift _ (TensorProduct.lift <| (Finsupp.lift _ _ _ f) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
      ext h w
      simpa using hf g h w

@[simp] lemma liftInd_mk {B : Type} [AddCommGroup B] [Module k B]
    (f : H → W →ₗ[k] B) (hf : ∀ g h w, f (φ g * h) (W.ρ g w) = f h w)
    (h : H) (w : W) : liftInd φ W f hf (IndV.mk φ W.ρ h w) = f h w := by
  simp [liftInd]

lemma ext_ind {B : Type} [AddCommGroup B] [Module k B]
    {f f' : Rep.ind φ W →ₗ[k] B}
    (h : ∀ g w, f (IndV.mk φ W.ρ g w) = f' (IndV.mk φ W.ρ g w)) : f = f' :=
  IndV.hom_ext φ W.ρ fun g => LinearMap.ext (h g)

lemma ext_tensor_ind {B : Type} [AddCommGroup B] [Module k B]
    {f f' : U.V ⊗[k] (Rep.ind φ W).V →ₗ[k] B}
    (h : ∀ u g w, f (u ⊗ₜ[k] IndV.mk φ W.ρ g w) =
      f' (u ⊗ₜ[k] IndV.mk φ W.ρ g w)) : f = f' :=
  TensorProduct.ext' fun u b =>
    LinearMap.congr_fun (ext_ind φ W (f := f ∘ₗ TensorProduct.mk k _ _ u)
      (f' := f' ∘ₗ TensorProduct.mk k _ _ u) (h u)) b

noncomputable def forwardLinear :
    U.V ⊗[k] (Rep.ind φ W).V →ₗ[k] Rep.ind φ (Rep.res φ U ⊗ W) :=
  TensorProduct.lift <| (liftInd φ W
    (fun h => ((TensorProduct.mk k (Rep.res φ U).V W.V).flip.compl₂ (U.ρ h)).compr₂
      (IndV.mk φ ((Rep.res φ U ⊗ W) : Rep k G).ρ h)) fun g h w => by
        ext u
        simpa [← Module.End.mul_apply, ← map_mul] using
          mk_shift φ (Rep.res φ U ⊗ W) g h (U.ρ h u ⊗ₜ[k] w)).flip

@[simp] lemma forwardLinear_mk (u : U) (h : H) (w : W) :
    forwardLinear φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w) =
      IndV.mk φ ((Rep.res φ U ⊗ W) : Rep k G).ρ h (U.ρ h u ⊗ₜ[k] w) := by
  rw [forwardLinear, TensorProduct.lift.tmul, LinearMap.flip_apply, liftInd_mk]
  rfl

noncomputable def inverseLinear :
    Rep.ind φ (Rep.res φ U ⊗ W) →ₗ[k] U.V ⊗[k] (Rep.ind φ W).V :=
  liftInd φ (Rep.res φ U ⊗ W)
    (fun h => TensorProduct.map (U.ρ h⁻¹) (IndV.mk φ W.ρ h)) fun g h x => by
      suffices (TensorProduct.map (U.ρ (φ g * h)⁻¹) (IndV.mk φ W.ρ (φ g * h))) ∘ₗ
          ((Rep.res φ U ⊗ W) : Rep k G).ρ g =
          TensorProduct.map (U.ρ h⁻¹) (IndV.mk φ W.ρ h) from LinearMap.congr_fun this x
      apply TensorProduct.ext'
      intro u w
      simp [mk_shift, mul_inv_rev]

@[simp] lemma inverseLinear_mk (h : H) (u : U) (w : W) :
    inverseLinear φ U W (IndV.mk φ ((Rep.res φ U ⊗ W) : Rep k G).ρ h (u ⊗ₜ[k] w)) =
      U.ρ h⁻¹ u ⊗ₜ[k] IndV.mk φ W.ρ h w := by
  rw [inverseLinear, liftInd_mk, TensorProduct.map_tmul]

noncomputable def projection :
    (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W) where
  hom := Rep.ofHom ⟨forwardLinear φ U W, fun g => by
    apply ext_tensor_ind φ U W
    intro u h w
    change forwardLinear φ U W
      (TensorProduct.map (U.ρ g) (ind φ W.ρ g) (u ⊗ₜ[k] IndV.mk φ W.ρ h w)) =
      ind φ ((Rep.res φ U ⊗ W) : Rep k G).ρ g
        (forwardLinear φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w))
    rw [TensorProduct.map_tmul, ind_mk, forwardLinear_mk, forwardLinear_mk, ind_mk]
    simp [← Module.End.mul_apply, ← map_mul]⟩
  inv := Rep.ofHom ⟨inverseLinear φ U W, fun g => by
    apply ext_ind φ (Rep.res φ U ⊗ W)
    intro h x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u w =>
      change inverseLinear φ U W (ind φ ((Rep.res φ U ⊗ W) : Rep k G).ρ g
        (IndV.mk φ _ h (u ⊗ₜ[k] w))) =
        TensorProduct.map (U.ρ g) (ind φ W.ρ g)
          (inverseLinear φ U W (IndV.mk φ _ h (u ⊗ₜ[k] w)))
      rw [ind_mk, inverseLinear_mk, inverseLinear_mk, TensorProduct.map_tmul, ind_mk]
      simp [mul_inv_rev, ← Module.End.mul_apply, ← map_mul]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply ext_tensor_ind φ U W
    intro u h w
    change inverseLinear φ U W (forwardLinear φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w)) =
      u ⊗ₜ[k] IndV.mk φ W.ρ h w
    rw [forwardLinear_mk, inverseLinear_mk, inv_self_apply]
  inv_hom_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply ext_ind φ (Rep.res φ U ⊗ W)
    intro h x
    change forwardLinear φ U W (inverseLinear φ U W (IndV.mk _ _ h x)) = IndV.mk _ _ h x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => rw [inverseLinear_mk, forwardLinear_mk, self_inv_apply]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

lemma trace_mk (S : Subgroup H) [S.FiniteIndex] [DecidableRel (QuotientGroup.rightRel S)]
    (M : Rep k H) (h : H) (x : M) :
    ((Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
      (Rep.coindResAdjunction k S).counit.app M).hom
        (IndV.mk S.subtype (Rep.res S.subtype M).ρ h x) = M.ρ h⁻¹ x := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv, Adjunction.mkOfHomEquiv_counit_app]

end OMA.P_mo_36450

open OMA.P_mo_36450

theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact ⟨projection φ U W, forwardLinear_mk φ U W⟩
  · intro k H _ _ S _ _ U W
    let tr (M : Rep k H) : Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M :=
      (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
        (Rep.coindResAdjunction k S).counit.app M
    let e := projection S.subtype U (Rep.res S.subtype W)
    have he : U ◁ tr W = e.hom ≫ tr (U ⊗ W) := by
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply ext_tensor_ind S.subtype U (Rep.res S.subtype W)
      intro u h w
      change u ⊗ₜ[k] (tr W).hom (IndV.mk _ _ h w) =
        (tr (U ⊗ W)).hom (forwardLinear S.subtype U (Rep.res S.subtype W)
          (u ⊗ₜ[k] IndV.mk _ _ h w))
      rw [forwardLinear_mk]
      change u ⊗ₜ[k] (tr W).hom (IndV.mk _ _ h w) =
        (tr (U ⊗ W)).hom (IndV.mk _ _ h (U.ρ h u ⊗ₜ[k] w))
      dsimp only [tr]
      rw [trace_mk, trace_mk]
      simp
    exact ⟨e, he, fun n => by rw [← Functor.map_comp, he] <;> rfl⟩
  · intro k H _ _ S _ s hs U W u hu v hv
    classical
    rw [mem_invariants] at hu hv ⊢
    have act (h : H) (x : W) :
        ((W ⊗ U) : Rep k H).ρ h (x ⊗ₜ[k] v) = W.ρ h x ⊗ₜ[k] v := by
      change TensorProduct.map (W.ρ h) (U.ρ h) (x ⊗ₜ[k] v) = _
      rw [TensorProduct.map_tmul, hv]
    simp only [act]
    refine ⟨by simp [TensorProduct.sum_tmul], ?_⟩
    intro g
    simp only [map_sum, act, ← Module.End.mul_apply, ← map_mul]
    apply Fintype.sum_equiv (MulAction.toPerm g : (H ⧸ S) ≃ (H ⧸ S))
    intro q
    have he : QuotientGroup.mk (s (g • q)) = (QuotientGroup.mk (g * s q) : H ⧸ S) := by
      rw [hs]
      change g • q = g • QuotientGroup.mk (s q)
      rw [hs]
    let a : S := ⟨(s (g • q))⁻¹ * (g * s q), QuotientGroup.eq.mp he⟩
    have ha := hu a
    change W.ρ (a : H) u = u at ha
    change W.ρ (g * s q) u ⊗ₜ[k] v = W.ρ (s (g • q)) u ⊗ₜ[k] v
    have hm : s (g • q) * (a : H) = g * s q := by simp [a]
    rw [← hm, map_mul, Module.End.mul_apply, ha]
