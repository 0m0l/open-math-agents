import OMAStatements.S_mo_120901
import Mathlib

namespace R120901

open Bundle
open scoped Manifold ContDiff

variable {G M V F : Type*} [Group G] [MulAction G M]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace V M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ⊤ F E (𝓘(ℂ, V))]

def tr {y x : M} (h : y = x) : E y →ₗ[ℂ] E x := by
  subst h
  exact LinearMap.id

lemma tr_mk {y x : M} (h : y = x) (v : E y) :
    (TotalSpace.mk x (tr h v) : TotalSpace F E) = TotalSpace.mk y v := by
  subst h
  rfl

noncomputable def sec (L : ∀ (g : G) (x : M), E x →ₗ[ℂ] E (g • x))
    (lift_hol : ∀ g : G, ContMDiff ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤
      (fun p : TotalSpace F E => TotalSpace.mk (g • p.proj) (L g p.proj p.snd) :
        TotalSpace F E → TotalSpace F E))
    (base_hol : ∀ g : G, ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ⊤ (fun x : M => g • x))
    (g : G) (s : ContMDiffSection (𝓘(ℂ, V)) F ⊤ E) : ContMDiffSection (𝓘(ℂ, V)) F ⊤ E where
  toFun x := tr (smul_inv_smul g x) (L g (g⁻¹ • x) (s (g⁻¹ • x)))
  contMDiff_toFun := by
    convert (lift_hol g).comp (s.contMDiff.comp (base_hol g⁻¹)) using 1
    funext x
    exact tr_mk (F := F) _ _

lemma sec_apply (L : ∀ (g : G) (x : M), E x →ₗ[ℂ] E (g • x))
    (lift_hol : ∀ g : G, ContMDiff ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤
      (fun p : TotalSpace F E => TotalSpace.mk (g • p.proj) (L g p.proj p.snd) :
        TotalSpace F E → TotalSpace F E))
    (base_hol : ∀ g : G, ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ⊤ (fun x : M => g • x))
    (g : G) (s : ContMDiffSection (𝓘(ℂ, V)) F ⊤ E) (x : M) :
    sec L lift_hol base_hol g s x = tr (smul_inv_smul g x) (L g (g⁻¹ • x) (s (g⁻¹ • x))) := rfl

noncomputable def rho (L : ∀ (g : G) (x : M), E x →ₗ[ℂ] E (g • x))
    (lift_hol : ∀ g : G, ContMDiff ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤
      (fun p : TotalSpace F E => TotalSpace.mk (g • p.proj) (L g p.proj p.snd) :
        TotalSpace F E → TotalSpace F E))
    (base_hol : ∀ g : G, ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ⊤ (fun x : M => g • x))
    (lift_one : ∀ p : TotalSpace F E,
      (TotalSpace.mk ((1 : G) • p.proj) (L 1 p.proj p.snd) : TotalSpace F E) = p)
    (lift_mul : ∀ (g h : G) (p : TotalSpace F E),
      (TotalSpace.mk ((g * h) • p.proj) (L (g * h) p.proj p.snd) : TotalSpace F E) =
        TotalSpace.mk (g • (h • p.proj)) (L g (h • p.proj) (L h p.proj p.snd))) :
    Representation ℂ G (ContMDiffSection (𝓘(ℂ, V)) F ⊤ E) where
  toFun g :=
    { toFun := sec L lift_hol base_hol g
      map_add' := fun s t => by
        apply ContMDiffSection.ext
        intro x
        rw [ContMDiffSection.coe_add, Pi.add_apply, sec_apply, sec_apply, sec_apply,
          ContMDiffSection.coe_add, Pi.add_apply, map_add, map_add]
      map_smul' := fun r s => by
        apply ContMDiffSection.ext
        intro x
        rw [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply, sec_apply, sec_apply,
          ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, map_smul] }
  map_one' := by
    apply LinearMap.ext
    intro s
    apply ContMDiffSection.ext
    intro x
    show sec L lift_hol base_hol 1 s x = s x
    have h1 : (TotalSpace.mk ((1 : G) • ((1 : G)⁻¹ • x)) (L 1 ((1 : G)⁻¹ • x) (s ((1 : G)⁻¹ • x))) :
        TotalSpace F E) = TotalSpace.mk ((1 : G)⁻¹ • x) (s ((1 : G)⁻¹ • x)) :=
      lift_one (TotalSpace.mk ((1 : G)⁻¹ • x) (s ((1 : G)⁻¹ • x)))
    have e1 : (TotalSpace.mk x (sec L lift_hol base_hol 1 s x) : TotalSpace F E) =
        TotalSpace.mk x (s x) := by
      rw [sec_apply, tr_mk, h1]
      rw [inv_one, one_smul]
    exact eq_of_heq (TotalSpace.mk.inj e1).2
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro s
    apply ContMDiffSection.ext
    intro x
    show sec L lift_hol base_hol (g * h) s x =
      sec L lift_hol base_hol g (sec L lift_hol base_hol h s) x
    have e2 : (TotalSpace.mk ((g * h) • ((g * h)⁻¹ • x))
        (L (g * h) ((g * h)⁻¹ • x) (s ((g * h)⁻¹ • x))) : TotalSpace F E) =
        TotalSpace.mk (g • (h • ((g * h)⁻¹ • x)))
          (L g (h • ((g * h)⁻¹ • x)) (L h ((g * h)⁻¹ • x) (s ((g * h)⁻¹ • x)))) :=
      lift_mul g h (TotalSpace.mk ((g * h)⁻¹ • x) (s ((g * h)⁻¹ • x)))
    have e3 : (TotalSpace.mk (g⁻¹ • x) (sec L lift_hol base_hol h s (g⁻¹ • x)) :
        TotalSpace F E) = TotalSpace.mk (h • (h⁻¹ • (g⁻¹ • x)))
          (L h (h⁻¹ • (g⁻¹ • x)) (s (h⁻¹ • (g⁻¹ • x)))) := by
      rw [sec_apply, tr_mk]
    have e4 : (TotalSpace.mk (g • (g⁻¹ • x))
        (L g (g⁻¹ • x) (sec L lift_hol base_hol h s (g⁻¹ • x))) : TotalSpace F E) =
        TotalSpace.mk (g • (h • (h⁻¹ • (g⁻¹ • x))))
          (L g (h • (h⁻¹ • (g⁻¹ • x))) (L h (h⁻¹ • (g⁻¹ • x)) (s (h⁻¹ • (g⁻¹ • x))))) :=
      congrArg (fun p : TotalSpace F E =>
        (TotalSpace.mk (g • p.proj) (L g p.proj p.snd) : TotalSpace F E)) e3
    have e1 : (TotalSpace.mk x (sec L lift_hol base_hol (g * h) s x) : TotalSpace F E) =
        TotalSpace.mk x (sec L lift_hol base_hol g (sec L lift_hol base_hol h s) x) := by
      rw [sec_apply, tr_mk, e2, sec_apply L lift_hol base_hol g, tr_mk, e4, mul_inv_rev, mul_smul]
    exact eq_of_heq (TotalSpace.mk.inj e1).2

end R120901

open Bundle in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_120901.main := by
  intro G M V F _ _ _ _ _ _ _ _ E _ _ _ _ _ _ _ base_hol L lift_hol lift_one lift_mul
  refine ⟨R120901.rho L lift_hol base_hol lift_one lift_mul, ?_⟩
  intro g s x
  exact R120901.tr_mk _ _
