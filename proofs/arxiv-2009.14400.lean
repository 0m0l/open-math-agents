import OMAStatements.S_arxiv_2009_14400

namespace OMA

open S_arxiv_2009_14400

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {H : Subgroup G} {ρ : Representation R G V} {σ : Representation R G W}

private def transport (ρ : Representation R G V) (σ : Representation R G W)
    (f : V →ₗ[R] W) (t : G) : V →ₗ[R] W :=
  (σ t).comp (f.comp (ρ t⁻¹))

private lemma transport_mul (f : V →ₗ[R] W) (g t : G) (x : V) :
    transport ρ σ f (g * t) (ρ g x) = σ g (transport ρ σ f t x) := by
  simp only [transport, LinearMap.comp_apply, mul_inv_rev, map_mul, Module.End.mul_apply,
    ρ.inv_self_apply]

private def extend (f : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) :
    CosetMaps H ρ σ := by
  let family : G ⧸ H → (V →ₗ[R] W) := Quotient.lift (transport ρ σ f.toLinearMap) (by
    intro a b hab
    let h : H := ⟨a⁻¹ * b, (QuotientGroup.leftRel_apply (s := H)).mp hab⟩
    have hb : b = a * (h : G) := by simp [h]
    apply LinearMap.ext
    intro x
    have hfixed (y : V) : transport ρ σ f.toLinearMap (h : G) y = f y := by
      have he := f.isIntertwining _ _ h (ρ (h : G)⁻¹ y)
      change f (ρ (h : G) (ρ (h : G)⁻¹ y)) = σ (h : G) (f (ρ (h : G)⁻¹ y)) at he
      simpa [transport] using he.symm
    calc
      transport ρ σ f.toLinearMap a x = σ a (f (ρ a⁻¹ x)) := rfl
      _ = σ a (transport ρ σ f.toLinearMap (h : G) (ρ a⁻¹ x)) := by rw [hfixed]
      _ = transport ρ σ f.toLinearMap b x := by rw [hb, ← transport_mul, ρ.self_inv_apply])
  exact ⟨family, fun g t x => transport_mul f.toLinearMap g t x⟩

private def evaluate (F : CosetMaps H ρ σ) :
    Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) :=
  (F.1 (QuotientGroup.mk (1 : G))).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro h x
    have hc : (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (h : G) :=
      QuotientGroup.eq.mpr (by simp)
    simpa only [mul_one, ← hc, MonoidHom.comp_apply, Subgroup.subtype_apply] using
      F.2 (h : G) 1 x)

end OMA

open OMA.S_arxiv_2009_14400 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_14400.main := by
  intro R G V W _ _ _ _ _ _ H ρ σ
  let e : CosetMaps H ρ σ ≃ₗ[R]
      Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) :=
    { toFun := evaluate
      invFun := extend
      left_inv := by
        intro F
        apply Subtype.ext
        funext c
        obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective c
        apply LinearMap.ext
        intro x
        change σ t (F.1 (QuotientGroup.mk (1 : G)) (ρ t⁻¹ x)) = F.1 (QuotientGroup.mk t) x
        simpa only [mul_one, ρ.self_inv_apply] using (F.2 t 1 (ρ t⁻¹ x)).symm
      right_inv := by
        intro f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        change transport ρ σ f.toLinearMap 1 x = f x
        simp [transport]
      map_add' := fun _ _ => Representation.IntertwiningMap.ext rfl
      map_smul' := fun _ _ => Representation.IntertwiningMap.ext rfl }
  exact ⟨e.symm, fun f x => DFunLike.congr_fun (e.apply_symm_apply f) x⟩
